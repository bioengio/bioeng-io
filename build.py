#!/usr/bin/env python3
"""
bioeng.io aggregator build.

Standard library only. Fetches every source in feeds.json, normalises items
(RSS 2.0, Atom 1.0, RSS 1.0/RDF), de-duplicates by canonical URL and by
normalised title, merges the result into data/items.json (persistent state),
ranks with a Hacker-News-style gravity formula, and writes a static site to
public/.

Usage:
    python3 build.py                 # fetch live feeds, build site
    python3 build.py --offline DIR   # read *.xml fixtures from DIR instead
    python3 build.py --dry-run       # fetch + rank, print top 20, write nothing
"""

from __future__ import annotations

import argparse
import datetime as dt
import email.utils
import hashlib
import html
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FEEDS_FILE = ROOT / "feeds.json"
TOPICS_FILE = ROOT / "topics.json"
PROGRAMS_FILE = ROOT / "programs.json"
STATIC = ROOT / "static"
STATE_FILE = ROOT / "data" / "items.json"
JOBS_FILE = ROOT / "data" / "jobs.json"
ANNOUNCE_FILE = ROOT / "data" / "announcements.json"
PUBLIC = ROOT / "public"
SITE_URL = "https://bioeng.io"
SITE_NAME = "bioeng.io"
TAGLINE = "Bioengineering news, research and community"
HOME_LABEL = "Latest"       # the home tab's name. Change this one string to rename it.
CONTACT = "hello@bioeng.io"
# Where the four forms (join, job-post, announcement, submit-link) post to. GitHub Pages
# cannot receive form posts, so a Supabase Edge Function stores each one and emails an
# alert, then sends the visitor to /thanks.html. See supabase/ and SETUP.md.
FORMS_ENDPOINT = "https://eceoolxghzqnoohyvgkr.supabase.co/functions/v1/bioeng-io-forms"
ORG_NAME = "bioeng.io"
# Events are off until there is something on the calendar. An empty embedded calendar
# says "nothing happens here" louder than having no calendar at all. Flip to True once a
# date is set; the Luma constants below are already wired up.
SHOW_EVENTS = False
# sameAs tells search engines and agents that these profiles are the same entity. Add or
# remove as the accounts change; wrong entries are worse than none.
ORG_SAMEAS = [
    "https://x.com/svbioeng",
    "https://svbioeng.com",
    "https://luma.com/bioeng",
]
LUMA_EMBED = "https://luma.com/embed/calendar/cal-xqbqdE5RWZH4h9z/events"
LUMA_PAGE = "https://luma.com/bioeng"

USER_AGENT = "bioeng.io aggregator/0.1 (+https://bioeng.io; hello@bioeng.io)"
FETCH_TIMEOUT = 40
POLITE_DELAY = 0.7      # seconds between requests, so one run is not a burst
RETENTION_DAYS = 45          # drop items older than this from state
FRONT_PAGE_N = 45          # the front page now carries the news role too, so it runs longer
SECTION_PAGE_N = 60
TOPIC_PAGE_N = 120
MIN_TOPIC_ITEMS = 3         # below this a topic page is too thin to publish
GRAVITY = 1.05              # flatter than HN's ~1.8: this field has far less vote signal,
                            # so time must not be allowed to drown everything else
UNTAGGED_PENALTY = 0.45     # matched none of the topics, so probably not bioengineering
MAX_PER_SOURCE_FRONT = 6    # no single source may own the front page

NS = {
    "atom": "http://www.w3.org/2005/Atom",
    "dc": "http://purl.org/dc/elements/1.1/",
    "rss1": "http://purl.org/rss/1.0/",
    "rdf": "http://www.w3.org/1999/02/22-rdf-syntax-ns#",
    "content": "http://purl.org/rss/1.0/modules/content/",
    "prism": "http://prismstandard.org/namespaces/basic/2.0/",
}

TRACKING_PARAMS = {
    "utm_source", "utm_medium", "utm_campaign", "utm_term", "utm_content",
    "rss", "ref", "source", "feed", "mc_cid", "mc_eid", "fbclid", "gclid",
}


# --------------------------------------------------------------------------
# Fetch
# --------------------------------------------------------------------------

def fetch(url: str, attempts: int = 3) -> bytes:
    """Fetch a feed, retrying only on conditions that retrying can fix.

    429 and 503 mean "slow down", so they get an honest backoff and the Retry-After
    header is respected when the server sends one. Timeouts get one more try. 403 and
    404 are answers, not accidents: a site that returns 403 to an identified feed reader
    is declining, and hammering it or disguising the request as a browser would be
    working around a decision rather than fixing an error. Those fail immediately and
    the source should be removed.
    """
    req = urllib.request.Request(url, headers={
        "User-Agent": USER_AGENT,
        "Accept": "application/rss+xml, application/atom+xml, application/xml, "
                  "application/json;q=0.9, text/xml;q=0.8, */*;q=0.5",
        "Accept-Encoding": "identity",
    })
    last = None
    for i in range(attempts):
        try:
            with urllib.request.urlopen(req, timeout=FETCH_TIMEOUT) as resp:
                return resp.read()
        except urllib.error.HTTPError as e:
            last = e
            if e.code not in (429, 503):
                raise
            wait = 5.0 * (i + 1)
            try:
                wait = max(wait, float(e.headers.get("Retry-After") or 0))
            except (TypeError, ValueError):
                pass
            if i == attempts - 1 or wait > 60:
                raise
            time.sleep(wait)
        except (TimeoutError, urllib.error.URLError, OSError) as e:
            last = e
            if i == attempts - 1:
                raise
            time.sleep(3.0 * (i + 1))
    raise last if last else RuntimeError("fetch failed")


# --------------------------------------------------------------------------
# Parse
# --------------------------------------------------------------------------

def _text(el, *paths):
    """First non-empty text among candidate child paths (namespaced or not)."""
    if el is None:
        return ""
    for p in paths:
        found = el.find(p, NS)
        if found is not None:
            t = (found.text or "").strip()
            if t:
                return t
    return ""


def _localname(tag: str) -> str:
    return tag.rsplit("}", 1)[-1] if "}" in tag else tag


def parse_date(s: str) -> dt.datetime | None:
    if not s:
        return None
    s = s.strip()
    # RFC 822 (RSS 2.0)
    try:
        d = email.utils.parsedate_to_datetime(s)
        if d is not None:
            return d if d.tzinfo else d.replace(tzinfo=dt.timezone.utc)
    except (TypeError, ValueError, IndexError):
        pass
    # ISO 8601 (Atom, dc:date, prism)
    try:
        s2 = s.replace("Z", "+00:00")
        d = dt.datetime.fromisoformat(s2)
        return d if d.tzinfo else d.replace(tzinfo=dt.timezone.utc)
    except ValueError:
        pass
    # bare date YYYY-MM-DD
    m = re.match(r"^(\d{4})-(\d{2})-(\d{2})", s)
    if m:
        return dt.datetime(int(m[1]), int(m[2]), int(m[3]), tzinfo=dt.timezone.utc)
    return None


def parse_europepmc(raw: bytes) -> list[dict]:
    """Europe PMC RESTful search, format=json&resultType=core.

    Not a feed: a search service. Used because it is the one route to recent
    open-access abstracts on an arbitrary query, and OPEN_ACCESS:Y in the query keeps
    the result set to material whose abstract may be reproduced.
    """
    data = json.loads(raw.decode("utf-8", "replace"))
    out = []
    for r in (data.get("resultList") or {}).get("result", []):
        doi, pmcid = r.get("doi"), r.get("pmcid")
        src, ext = r.get("source"), r.get("id")
        if doi:
            link = f"https://doi.org/{doi}"
        elif pmcid:
            link = f"https://europepmc.org/article/PMC/{pmcid}"
        elif src and ext:
            link = f"https://europepmc.org/article/{src}/{ext}"
        else:
            continue
        out.append({
            "title": r.get("title") or "",
            "link": link,
            "published": r.get("firstPublicationDate") or r.get("pubYear") or "",
            "summary": r.get("abstractText") or "",
            "comments": "",
        })
    return out


def parse_bluesky(raw: bytes) -> list[dict]:
    """AT Protocol getAuthorFeed / getFeed, unauthenticated public host.

    A post carrying an external link card becomes an item pointing at that link: the
    post is the signal, the article is the destination. A post with no link becomes an
    item pointing at the post itself. Profile RSS cannot do this: it drops the link.
    """
    data = json.loads(raw.decode("utf-8", "replace"))
    out = []
    for entry in data.get("feed", []):
        post = entry.get("post") or {}
        if entry.get("reason"):            # a repost, not this account's own post
            continue
        rec = post.get("record") or {}
        text = (rec.get("text") or "").strip()
        handle = ((post.get("author") or {}).get("handle")) or "bsky"
        embed = post.get("embed") or {}
        ext = embed.get("external") or {}
        link, title = ext.get("uri"), (ext.get("title") or "").strip()
        if link:
            out.append({
                "title": title or text[:120] or link,
                "link": link,
                "published": rec.get("createdAt") or "",
                # The post text is the poster's own words about someone else's article;
                # it is not an abstract, so it never becomes stored body text.
                "summary": "",
                "comments": "",
            })
        elif text:
            m = re.search(r"https?://\S+", text)
            if m:
                target = m.group(0).rstrip(".,);]")
                cleaned = (text[:m.start()] + text[m.end():]).strip(" \n\t-–—|")
                out.append({
                    "title": cleaned[:200] or target,
                    "link": target,
                    "published": rec.get("createdAt") or "",
                    "summary": "",
                    "comments": "",
                })
                continue
            uri = post.get("uri") or ""
            m = re.match(r"at://([^/]+)/app\.bsky\.feed\.post/(.+)", uri)
            if not m:
                continue
            out.append({
                "title": text[:160],
                "link": f"https://bsky.app/profile/{handle}/post/{m[2]}",
                "published": rec.get("createdAt") or "",
                "summary": "",
                "comments": "",
            })
    return out


def parse_feed(raw: bytes) -> list[dict]:
    """Return list of {title, link, published, summary, comments} from any feed flavour."""
    try:
        root = ET.fromstring(raw)
    except ET.ParseError as e:
        raise ValueError(f"XML parse error: {e}")

    tag = _localname(root.tag)
    items: list[dict] = []

    if tag == "feed":  # Atom
        for e in root.findall("atom:entry", NS):
            link = ""
            for l in e.findall("atom:link", NS):
                rel = l.get("rel", "alternate")
                if rel == "alternate" and l.get("href"):
                    link = l.get("href")
                    break
            if not link:
                link = _text(e, "atom:id")
            items.append({
                "title": _text(e, "atom:title"),
                "link": link.strip(),
                "published": _text(e, "atom:published", "atom:updated", "dc:date"),
                "summary": _text(e, "atom:summary", "atom:content"),
                "comments": "",
            })

    elif tag == "RDF":  # RSS 1.0 (bioRxiv)
        for it in root.findall("rss1:item", NS):
            link = _text(it, "rss1:link") or it.get(f"{{{NS['rdf']}}}about", "")
            items.append({
                "title": _text(it, "rss1:title", "dc:title"),
                "link": link.strip().rstrip('"'),
                "published": _text(it, "dc:date", "prism:publicationDate"),
                "summary": _text(it, "rss1:description"),
                "comments": "",
            })

    else:  # RSS 2.0 / 0.9x
        channel = root.find("channel")
        if channel is None:
            channel = root
        for it in channel.findall("item"):
            link = _text(it, "link")
            if not link:
                guid = it.find("guid")
                if guid is not None and guid.get("isPermaLink", "true") != "false":
                    link = (guid.text or "").strip()
            items.append({
                "title": _text(it, "title"),
                "link": link.strip(),
                "published": _text(it, "pubDate", "dc:date"),
                "summary": _text(it, "description", "content:encoded"),
                "comments": _text(it, "comments"),
            })

    return [i for i in items if i["title"] and i["link"]]


# --------------------------------------------------------------------------
# Normalise / dedupe
# --------------------------------------------------------------------------

def canonical_url(url: str) -> str:
    try:
        p = urllib.parse.urlsplit(url.strip())
    except ValueError:
        return url
    scheme = "https" if p.scheme in ("http", "https") else p.scheme
    host = p.netloc.lower()
    if host.startswith("www."):
        host = host[4:]
    q = [(k, v) for k, v in urllib.parse.parse_qsl(p.query, keep_blank_values=True)
         if k.lower() not in TRACKING_PARAMS and not k.lower().startswith("utm_")]
    path = re.sub(r"/+$", "", p.path) or "/"
    # bioRxiv/medRxiv publish the same paper under several URL shapes:
    #   /content/10.1101/2026.11.10.699999v2   /cgi/content/short/2026.11.10.699999v1
    #   /cgi/content/short/003608v1 (legacy 6-digit ids)
    # Collapse all of them to the DOI so the versions and shapes dedupe to one item.
    if "biorxiv.org" in host or "medrxiv.org" in host:
        prefix = "10.1101"
        m = re.search(r"(10\.\d{4,5})/([^/?#]+?)(v\d+)?/?$", path)
        if m:
            return f"https://{host}/doi/{m[1]}/{m[2]}"
        m = re.search(r"/(\d{4}\.\d{2}\.\d{2}\.\d+|\d{6,})(v\d+)?/?$", path)
        if m:
            return f"https://{host}/doi/{prefix}/{m[1]}"

    # arXiv: /abs/2611.00001v2 and /abs/2611.00001 are the same paper
    if host == "arxiv.org":
        path = re.sub(r"^/pdf/", "/abs/", path)
        path = re.sub(r"(/abs/[^/]+?)v\d+$", r"\1", path)
    return urllib.parse.urlunsplit((scheme, host, path, urllib.parse.urlencode(q), ""))


def norm_title(title: str) -> str:
    t = html.unescape(title).lower()
    t = re.sub(r"^(stat\+?:|exclusive:|opinion:|breaking:)\s*", "", t)
    t = re.sub(r"[^a-z0-9 ]+", " ", t)
    return re.sub(r"\s+", " ", t).strip()


def domain_of(url: str) -> str:
    host = urllib.parse.urlsplit(url).netloc.lower()
    return host[4:] if host.startswith("www.") else host


def item_id(canon: str) -> str:
    return hashlib.sha1(canon.encode("utf-8")).hexdigest()[:12]


def strip_html(s: str, limit: int = 280) -> str:
    s = re.sub(r"<[^>]+>", " ", html.unescape(s or ""))
    s = re.sub(r"\s+", " ", s).strip()
    return (s[: limit - 1] + "…") if len(s) > limit else s


HN_POINTS_RE = re.compile(r"Points:\s*(\d+)", re.I)
HN_COMMENTS_RE = re.compile(r"#\s*Comments:\s*(\d+)", re.I)


# --------------------------------------------------------------------------
# State
# --------------------------------------------------------------------------

def load_json(path: Path, default):
    if path.exists():
        with path.open(encoding="utf-8") as f:
            return json.load(f)
    return default


def save_json(path: Path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, indent=1, sort_keys=True)
    tmp.replace(path)


def iso(d: dt.datetime) -> str:
    return d.astimezone(dt.timezone.utc).replace(microsecond=0).isoformat()


# --------------------------------------------------------------------------
# Build
# --------------------------------------------------------------------------

def collect(sources: list[dict], offline_dir: Path | None, now: dt.datetime, log) -> tuple[dict, list[dict]]:
    """Fetch all sources; return (new_items_by_id, source_report)."""
    fresh: dict[str, dict] = {}
    report = []
    for src in sources:
        name = src["name"]
        try:
            if offline_dir:
                fixture = offline_dir / (re.sub(r"[^a-z0-9]+", "_", src["short"].lower()).strip("_") + ".xml")
                if not fixture.exists():
                    report.append({"source": name, "ok": False, "error": f"no fixture {fixture.name}", "n": 0})
                    continue
                raw = fixture.read_bytes()
            else:
                time.sleep(POLITE_DELAY)
                raw = fetch(src["url"])
            fmt = src.get("format", "rss")
            if fmt == "europepmc":
                entries = parse_europepmc(raw)
            elif fmt == "bluesky":
                entries = parse_bluesky(raw)
            else:
                entries = parse_feed(raw)
            entries = [e for e in entries if e.get("title") and e.get("link")]
        except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError, ValueError,
                OSError, json.JSONDecodeError, KeyError, TypeError) as e:
            log(f"  ! {name}: {e}")
            report.append({"source": name, "ok": False, "error": str(e)[:200], "n": 0})
            continue

        n = 0
        for e in entries:
            canon = canonical_url(e["link"])
            iid = item_id(canon)
            pub = parse_date(e["published"])
            hn_points = None
            comments = e.get("comments") or ""
            if "hnrss.org" in src["url"] or "news.ycombinator.com" in comments:
                m = HN_POINTS_RE.search(e.get("summary", ""))
                if m:
                    hn_points = int(m[1])
            rec = fresh.get(iid)
            if rec is None:
                rec = {
                    "id": iid,
                    "title": html.unescape(e["title"]).strip(),
                    "url": canon,
                    "domain": domain_of(canon),
                    "section": src["section"],
                    "sources": [src["short"]],
                    "source_names": [name],
                    "published": iso(pub) if pub else None,
                    # Only open-access sources' abstracts are kept and shown. A trade-press
                    # feed's description is that publisher's copy; we hold the headline and
                    # the link, nothing more.
                    "open": bool(src.get("open")),
                    "summary": strip_html(e.get("summary", ""), 700) if src.get("open") else "",
                    "hn_points": hn_points,
                    "comments_url": comments if "news.ycombinator.com" in comments else None,
                }
                fresh[iid] = rec
                n += 1
            else:
                if src["short"] not in rec["sources"]:
                    rec["sources"].append(src["short"])
                    rec["source_names"].append(name)
                if hn_points and not rec.get("hn_points"):
                    rec["hn_points"] = hn_points
                    rec["comments_url"] = comments
        log(f"  ✓ {name}: {n} items")
        report.append({"source": name, "ok": True, "n": n, "error": None})
    return fresh, report


def merge_by_title(items: dict[str, dict]) -> dict[str, dict]:
    """Collapse different URLs with the same normalised title (cross-source stories)."""
    by_title: dict[str, str] = {}
    out: dict[str, dict] = {}
    for iid, rec in items.items():
        key = norm_title(rec["title"])
        if len(key) < 25:          # too short to trust as a match
            out[iid] = rec
            continue
        if key in by_title:
            keep = out[by_title[key]]
            for s, sn in zip(rec["sources"], rec["source_names"]):
                if s not in keep["sources"]:
                    keep["sources"].append(s)
                    keep["source_names"].append(sn)
            # Keep each outlet's own URL alongside its name: the item page's reason to
            # exist is "this story, as N outlets filed it", which needs the pairing.
            alt = {"url": rec["url"], "domain": rec["domain"],
                   "source": rec["sources"][0], "title": rec["title"]}
            if alt["url"] not in [a["url"] for a in keep.setdefault("also", [])]:
                keep["also"].append(alt)
            if rec.get("hn_points") and not keep.get("hn_points"):
                keep["hn_points"] = rec["hn_points"]
                keep["comments_url"] = rec.get("comments_url")
            if not keep.get("published") and rec.get("published"):
                keep["published"] = rec["published"]
            if rec.get("open") and rec.get("summary") and not keep.get("summary"):
                keep["open"], keep["summary"] = True, rec["summary"]
        else:
            by_title[key] = iid
            out[iid] = rec
    return out


def drop_removed_sources(state: dict[str, dict], live_shorts: set[str]) -> int:
    """Evict items contributed only by sources no longer in feeds.json.

    Without this, deleting a bad source does nothing visible for 45 days: it stops new
    items arriving but every item it already pushed stays in state and keeps ranking.
    """
    gone = [i for i, r in state.items()
            if not (set(r.get("sources") or []) & live_shorts)]
    for i in gone:
        del state[i]
    return len(gone)


def merge_state(state: dict[str, dict], fresh: dict[str, dict], now: dt.datetime) -> dict[str, dict]:
    now_s = iso(now)
    for iid, rec in fresh.items():
        old = state.get(iid)
        if old is None:
            rec["first_seen"] = now_s
            state[iid] = rec
        else:
            for s, sn in zip(rec["sources"], rec["source_names"]):
                if s not in old["sources"]:
                    old["sources"].append(s)
                    old["source_names"].append(sn)
            if rec.get("hn_points"):
                old["hn_points"] = max(rec["hn_points"], old.get("hn_points") or 0)
                old["comments_url"] = rec.get("comments_url") or old.get("comments_url")
            if not old.get("published") and rec.get("published"):
                old["published"] = rec["published"]
            if rec.get("summary") and not old.get("summary"):
                old["open"], old["summary"] = bool(rec.get("open")), rec["summary"]
            for alt in rec.get("also", []):
                if alt["url"] not in [a["url"] for a in old.setdefault("also", [])]:
                    old["also"].append(alt)
            old["last_seen"] = now_s
    # retention
    cutoff = now - dt.timedelta(days=RETENTION_DAYS)
    for iid in list(state):
        fs = parse_date(state[iid].get("first_seen") or "") or now
        if fs < cutoff:
            del state[iid]
    return state


BIO_TERMS = re.compile(
    r"\b(bio\w*|genom\w*|genet\w*|protein\w*|enzyme\w*|crispr|cas9|dna|rna|mrna|"
    r"cell\w*|molecul\w*|microb\w*|bacteri\w*|viral|virus\w*|vaccine\w*|clinical|"
    r"patient\w*|therap\w*|drug\w*|fda|pharma\w*|lab|tissue|organoid|neuro\w*|"
    r"sequenc\w*|antibod\w*|peptide\w*|immun\w*|cancer|disease|medicine|medical|"
    r"synthetic biology|life science\w*)\b", re.I)


NOISE_TITLE = re.compile(r"^(correction|erratum|corrigendum|author correction|"
                         r"expression of concern)\b[:.]?", re.I)


def keep_item(rec: dict, sources: list[dict]) -> bool:
    """Drop feed noise, then gate general-interest sources on actually mentioning biology."""
    title = rec["title"].strip()
    if NOISE_TITLE.match(title):
        return False               # corrections are housekeeping, not reading
    if len(title) < 18 or len(title.split()) < 3:
        return False               # stubs like "GB-algebraic class"
    general = {s["short"] for s in sources if s.get("general")}
    if not (set(rec.get("sources") or []) & general):
        return True
    hay = rec["title"] + " " + (rec.get("summary") or "")
    return bool(BIO_TERMS.search(hay))


def tag_items(state: dict[str, dict], topics: list[dict]) -> None:
    """Attach topic slugs to each item. Title always; abstract only for open sources,
    since that is the only body text we hold."""
    compiled = [(t["slug"], [re.compile(p, re.I) for p in t["match"]]) for t in topics]
    for rec in state.values():
        hay = rec["title"]
        if rec.get("open") and rec.get("summary"):
            hay += " " + rec["summary"]
        rec["topics"] = [slug for slug, pats in compiled if any(p.search(hay) for p in pats)]


def has_substance(rec: dict) -> bool:
    """Whether this item earns a page of its own.

    A page holding one headline and one outbound link is a doorway page: it adds nothing a
    search engine wants and nothing a reader wants. An item qualifies only when the page
    would carry something the destination does not: several outlets' filings of the same
    story, an abstract we are allowed to reproduce, or a discussion thread. Everything else
    stays a row on a list that links straight out.
    """
    return bool(len(rec.get("also") or []) >= 1
                or (rec.get("open") and len(rec.get("summary") or "") > 180)
                or rec.get("comments_url"))


def item_path(rec: dict) -> str:
    return f"/i/{rec['id']}.html"


STOPWORDS = {
    "a","an","the","of","in","on","for","to","and","with","by","from","as","at","is","are",
    "was","were","that","this","these","those","its","it","be","been","has","have","had",
    "new","study","studies","research","researchers","say","says","said","could","can",
    "may","might","how","why","what","who","after","over","into","out","up","more","than",
    "first","two","three","their","they","we","our","using","use","used","via","about",
    "report","reports","reveals","shows","show","finds","found","based","toward","towards",
}
CLUSTER_WINDOW_H = 96        # outlets cover the same story within about four days
CLUSTER_MIN_SHARED = 4       # fewer shared content words than this is coincidence
CLUSTER_MIN_OVERLAP = 0.55   # shared / smaller set: tolerates differing headline lengths
CLUSTER_MIN_SPECIFIC = 2     # shared words that are actually distinctive, not filler


def content_words(title: str) -> set[str]:
    ws = re.findall(r"[a-z0-9]+", norm_title(title))
    return {w for w in ws if len(w) > 2 and w not in STOPWORDS}


def cluster_similar(items: list[dict], now: dt.datetime) -> list[dict]:
    """Merge different outlets' coverage of one story.

    Exact title matching never fires in practice: STAT, GEN and BioPharma Dive all write
    their own headline for the same announcement, so the cross-source signal was dead and
    the ranking collapsed to pure recency. This compares content words instead, which is
    what actually identifies two reports of one event.

    Only news and community items are clustered. Two preprints with similar titles are
    usually two different papers, and the same paper across servers already merges on DOI.
    """
    pool = [r for r in items if r["section"] in ("news", "community")]
    rest = [r for r in items if r["section"] not in ("news", "community")]
    pool.sort(key=lambda r: age_hours(r, now))

    merged: list[dict] = []
    taken: set[str] = set()
    for i, a in enumerate(pool):
        if a["id"] in taken:
            continue
        wa = content_words(a["title"])
        if len(wa) < CLUSTER_MIN_SHARED:
            merged.append(a)
            taken.add(a["id"])
            continue
        head = dict(a)
        head["sources"] = list(a["sources"])
        head["also"] = list(a.get("also") or [])
        for b in pool[i + 1:]:
            if b["id"] in taken:
                continue
            if abs(age_hours(b, now) - age_hours(a, now)) > CLUSTER_WINDOW_H:
                continue
            if set(b["sources"]) & set(head["sources"]):
                continue                      # same outlet, so not corroboration
            wb = content_words(b["title"])
            shared = wa & wb
            if len(shared) < CLUSTER_MIN_SHARED:
                continue
            if len(shared) / min(len(wa), len(wb)) < CLUSTER_MIN_OVERLAP:
                continue
            # Generic vocabulary overlaps by chance. Require shared words that actually
            # pin the story down: long words, names and figures.
            specific = [w for w in shared if len(w) >= 6 or any(c.isdigit() for c in w)]
            if len(specific) < CLUSTER_MIN_SPECIFIC:
                continue
            head["sources"] += [x for x in b["sources"] if x not in head["sources"]]
            head["also"].append({"url": b["url"], "domain": b["domain"],
                                 "source": b["sources"][0], "title": b["title"]})
            if b.get("hn_points") and not head.get("hn_points"):
                head["hn_points"] = b["hn_points"]
                head["comments_url"] = b.get("comments_url")
            taken.add(b["id"])
        merged.append(head)
        taken.add(a["id"])
    return merged + rest


def age_hours(rec: dict, now: dt.datetime) -> float:
    first_seen = parse_date(rec.get("first_seen") or "") or now
    pub = parse_date(rec.get("published") or "")
    # Trust the publisher's date when it is recent; otherwise fall back to when we
    # first saw it (feeds sometimes resurface old items, and some give no date).
    if pub and pub <= now + dt.timedelta(hours=6):
        # Publisher date wins when we have one: a feed resurfacing a 2024 paper
        # must not land on the front page as if it broke today.
        ref = pub
    else:
        ref = first_seen
    return max(0.0, (now - ref).total_seconds() / 3600.0)


def score(rec: dict, weights: dict[str, float], now: dt.datetime) -> float:
    """HN-style: points / (age+2)^gravity. 'Points' here are synthetic until there is voting:
    source weight + cross-source bonus + HN points when a story also hit HN."""
    base = max(weights.get(s, 1.0) for s in rec["sources"]) * 30.0
    cross = (len(set(rec["sources"])) - 1) * 45.0   # several outlets agreeing is the strongest
    hn = (rec.get("hn_points") or 0) * 1.2          # signal available without votes
    topical = 1.0 if rec.get("topics") else UNTAGGED_PENALTY
    return (base + cross + hn) * topical / ((age_hours(rec, now) + 2.0) ** GRAVITY)


# --------------------------------------------------------------------------
# Render
# --------------------------------------------------------------------------

def esc(s) -> str:
    return html.escape(str(s or ""), quote=True)


def rel_age(rec: dict, now: dt.datetime) -> str:
    """Compact age. Time is available but deliberately not a focal point: the sort order
    already carries recency, so the row needs a glance-value, not a sentence."""
    h = age_hours(rec, now)
    if h < 1:
        return f"{max(1, int(h * 60))}m"
    if h < 48:
        return f"{int(h)}h"
    d = int(h // 24)
    return f"{d}d" if d < 14 else f"{d // 7}w"


CSS = """
:root{
  --paper:#f7f8f7; --ink:#16181a; --muted:#6e7472; --rule:#e2e5e2;
  --stain:#2f3ba2;            /* methylene-blue indigo: links and the cross-source mark */
  --serif:Charter,"Bitstream Charter","Sitka Text",Cambria,Georgia,serif;
  --sans:ui-sans-serif,system-ui,-apple-system,"Segoe UI",Roboto,Helvetica,Arial,sans-serif;
}
@media(prefers-color-scheme:dark){
  :root{--paper:#15171a;--ink:#e8eae8;--muted:#8d9391;--rule:#272b2d;--stain:#8f9bf0}
}
*{box-sizing:border-box}
html{font-size:16px;-webkit-text-size-adjust:100%}
body{margin:0;background:var(--paper);color:var(--ink);font-family:var(--sans);font-size:14px;line-height:1.5}
a{color:inherit;text-decoration:none}
a:hover{text-decoration:underline;text-underline-offset:2px;text-decoration-thickness:1px}
:focus-visible{outline:2px solid var(--stain);outline-offset:2px;border-radius:2px}
.wrap{max-width:720px;margin:0 auto;padding:0 20px}

/* masthead */
header{padding:26px 0 0}
.brand{font-family:var(--serif);font-size:25px;letter-spacing:-.015em;
  display:inline-flex;align-items:center;gap:9px;color:var(--ink)}
.brand svg{width:23px;height:23px;color:var(--stain);flex:0 0 auto}
.brand i{font-style:normal;color:var(--stain)}
.sub{color:var(--muted);font-size:13px;margin:3px 0 16px}
nav{display:flex;gap:16px;flex-wrap:wrap;border-bottom:1px solid var(--rule);padding-bottom:7px}
nav a{color:var(--muted);font-size:13px;padding-bottom:6px;margin-bottom:-8px}
nav a.on{color:var(--ink);box-shadow:inset 0 -2px 0 var(--stain)}

/* item rows: one link each. Title leads, support recedes, counts in a fixed column. */
h1{font-family:var(--serif);font-size:19px;font-weight:600;margin:26px 0 2px}
h1+.note{color:var(--muted);font-size:13px;margin:0 0 16px}
h2{font-family:var(--serif);font-size:17px;font-weight:600;margin:30px 0 10px}
ul.items{list-style:none;margin:0;padding:0;border-top:1px solid var(--rule)}
ul.items li{display:flex;align-items:flex-start;gap:12px;border-bottom:1px solid var(--rule);
  padding:11px 0}
.rbody{flex:1;min-width:0}
a.rtitle{display:block;font-family:var(--serif);font-size:16.5px;line-height:1.3;font-weight:600}
a.rtitle:hover{color:var(--stain)}
.rmeta{display:block;margin-top:3px;color:var(--muted);font-size:12.5px}
.rmeta>*{margin-right:10px}
.rmeta .multi{font-weight:600;color:var(--stain)}
.rmeta .age{font-variant-numeric:tabular-nums}
.rmeta .tp{border:1px solid var(--rule);border-radius:9px;padding:1px 7px}
a.more{color:var(--muted);border-bottom:1px solid var(--rule)}
a.more:hover{color:var(--stain);border-bottom-color:var(--stain);text-decoration:none}
.ct{align-self:center;flex:0 0 auto;min-width:30px;text-align:center;color:var(--muted);
  font-size:12px;border:1px solid var(--rule);border-radius:9px;padding:1px 6px;
  font-variant-numeric:tabular-nums}

/* narrow screens: the meta line wraps rather than truncating, count stays pinned right */
@media(max-width:560px){
  a.rtitle{font-size:16px}
  .rmeta>*{margin-right:8px}
  .rmeta .tp{display:none}
}

/* search */
.sbox{margin:16px 0 0}
.sbox input{width:100%;max-width:420px;margin:0;padding:7px 10px;font-size:13.5px}
#shits{margin-top:6px;color:var(--muted);font-size:12.5px}

/* prose + forms */
p{max-width:64ch}
.note,.c{color:var(--muted);font-size:13px}
.empty{color:var(--muted);padding:18px 0;max-width:64ch}
.job{padding:12px 0}.job+.job{border-top:1px solid var(--rule)}
.job strong{font-family:var(--serif);font-size:16px;font-weight:600}
.src{font-size:13px;color:var(--muted);padding-left:18px}.src li{margin:4px 0}
form{max-width:380px;margin-top:12px}
label{display:block;font-size:12px;color:var(--muted);margin-bottom:3px}
input,textarea,select{width:100%;padding:7px 9px;border:1px solid var(--rule);border-radius:3px;
  background:var(--paper);color:var(--ink);font:inherit;margin-bottom:11px}
input:focus,textarea:focus,select:focus{border-color:var(--stain);outline:none}
button{background:var(--ink);color:var(--paper);border:0;border-radius:3px;padding:8px 16px;
  font:inherit;font-size:13px;cursor:pointer}
button:hover{background:var(--stain)}

/* signup strip */
.strip{border-top:1px solid var(--rule);margin-top:34px;padding-top:20px}
.strip h3{font-family:var(--serif);font-size:16px;font-weight:600;margin:0 0 4px}
.strip form{display:flex;gap:8px;max-width:440px;flex-wrap:wrap}
.strip input{flex:1 1 150px;margin-bottom:0}
footer{color:var(--muted);font-size:12px;padding:22px 0 40px;margin-top:30px;border-top:1px solid var(--rule)}
footer p{max-width:64ch;margin:0 0 4px}
.flinks{display:flex;gap:16px;flex-wrap:wrap;margin-bottom:10px}
.flinks a{color:var(--ink)}

/* item and topic pages */
.itemhead{font-size:24px;line-height:1.22;margin:24px 0 4px;max-width:28ch}
@media(min-width:620px){.itemhead{max-width:34ch}}
.golink{margin:14px 0 4px}
.golink a{font-family:var(--serif);font-size:16px;color:var(--stain);border-bottom:1px solid currentColor}
.abs{font-family:var(--serif);font-size:15.5px;line-height:1.55;max-width:66ch}
.tlist a{display:inline-block;color:var(--stain);margin-right:14px}
.cal{width:100%;height:440px;border:1px solid var(--rule);border-radius:4px;margin:10px 0}
.blurb{font-family:var(--serif);font-size:16px;line-height:1.5;max-width:66ch;margin:4px 0 2px}
"""


SIGNUP_STRIP = """
<div class="strip"><h3>One email a week</h3>
<p class="note">The week's best papers and news, nothing else.</p>
<form name="join" method="POST" action="FORMS_ENDPOINT_URL">
<input type="hidden" name="form-name" value="join">
<p style="display:none"><label>Leave this empty <input name="bot-field"></label></p>
<input name="email" type="email" placeholder="you@lab.edu" aria-label="Email address" required>
<button type="submit">Subscribe</button></form></div>"""


SIGNUP_STRIP = SIGNUP_STRIP.replace("FORMS_ENDPOINT_URL", FORMS_ENDPOINT)


def _load_mark() -> str:
    f = STATIC / "mark.svg"
    return f.read_text(encoding="utf-8") if f.exists() else ""


MARK_SVG = _load_mark()


def jsonld(*objs) -> str:
    """Schema.org blocks. This is the machine-readable layer: it is what lets a crawler or
    an agent work out that bioeng.io is a curated collection of bioengineering sources
    rather than an undifferentiated page of links, and what each listed thing points at."""
    out = []
    for o in objs:
        if not o:
            continue
        out.append('<script type="application/ld+json">'
                   + json.dumps(o, ensure_ascii=False, separators=(",", ":"))
                   + "</script>")
    return "".join(out)


def ld_site() -> dict:
    return {
        "@context": "https://schema.org", "@type": "WebSite",
        "@id": f"{SITE_URL}/#website", "url": f"{SITE_URL}/",
        "name": SITE_NAME, "description": TAGLINE,
        "inLanguage": "en",
        "publisher": {"@id": f"{SITE_URL}/#org"},
        "potentialAction": {
            "@type": "SearchAction",
            "target": {"@type": "EntryPoint",
                       "urlTemplate": f"{SITE_URL}/search.html?q={{search_term_string}}"},
            "query-input": "required name=search_term_string",
        },
    }


def ld_org() -> dict:
    return {
        "@context": "https://schema.org", "@type": "Organization",
        "@id": f"{SITE_URL}/#org", "name": ORG_NAME,
        "url": f"{SITE_URL}/", "email": CONTACT, "sameAs": ORG_SAMEAS,
        "logo": f"{SITE_URL}/icon-512.png",
        "description": ("bioeng.io is a curated board of bioengineering news, preprints, "
                        "papers and jobs, rebuilt daily."),
    }


def ld_itemlist(items: list[dict], name: str, page_path: str) -> dict:
    """The list itself, as data. Each entry points at the destination a reader would reach,
    so a machine reading this gets the same links a person does."""
    return {
        "@context": "https://schema.org", "@type": "ItemList",
        "name": name, "url": SITE_URL + page_path,
        "numberOfItems": len(items),
        "itemListOrder": "https://schema.org/ItemListOrderDescending",
        "itemListElement": [
            {"@type": "ListItem", "position": i + 1, "name": r["title"], "url": r["url"]}
            for i, r in enumerate(items[:50])
        ],
    }


def ld_breadcrumb(trail: list[tuple[str, str]]) -> dict:
    return {
        "@context": "https://schema.org", "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": i + 1, "name": n,
             **({"item": SITE_URL + u} if u else {})}
            for i, (n, u) in enumerate(trail)
        ],
    }


def layout(title: str, active: str, body: str, now: dt.datetime, desc: str = TAGLINE,
           canonical: str = "", noindex: bool = False, ld: str = "") -> str:
    nav = [("index.html", HOME_LABEL, "front"), ("research.html", "Research", "research"),
           ("topics.html", "Topics", "topics"), ("jobs.html", "Jobs", "jobs"),
           ("submit.html", "Submit", "submit"), ("search.html", "Search", "search")]
    nav_html = "".join(f'<a href="/{h}"{" class=on" if k == active else ""}>{esc(t)}</a>' for h, t, k in nav)
    # %-d is a glibc extension: it does not exist in the Windows C runtime, where it
    # raises ValueError. Build the day number directly instead.
    u = now.astimezone(dt.timezone.utc)
    stamp = str(u.day) + u.strftime(" %B %Y, %H:%M") + " UTC"
    canon = f'<link rel="canonical" href="{esc(SITE_URL + canonical)}">' if canonical else ""
    robots = '<meta name="robots" content="noindex,follow">' if noindex else ""
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(title)}</title>
<meta name="description" content="{esc(desc)}">
{canon}{robots}
<meta property="og:site_name" content="{SITE_NAME}">
<meta property="og:title" content="{esc(title)}">
<meta property="og:description" content="{esc(desc)}">
<meta property="og:type" content="website">
<meta name="twitter:card" content="summary_large_image">
<meta property="og:image" content="{SITE_URL}/og.png">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<link rel="icon" href="/favicon.svg" type="image/svg+xml">
<link rel="icon" href="/favicon.ico" sizes="32x32">
<link rel="apple-touch-icon" href="/icon-180.png">
<meta property="og:url" content="{esc(SITE_URL + (canonical or '/'))}">
<link rel="alternate" type="application/rss+xml" title="{SITE_NAME} latest" href="/feed.xml">
<link rel="alternate" type="application/json" title="{SITE_NAME} index (JSON)" href="/data/items.json">
<link rel="search" type="application/opensearchdescription+xml" title="{SITE_NAME}" href="/opensearch.xml">
{ld}
<style>{CSS}</style></head>
<body>
<div class="wrap">
<header>
<a class="brand" href="/">{MARK_SVG}<span>bioeng<i>.</i>io</span></a>
<p class="sub">{esc(TAGLINE)}</p>
<nav>{nav_html}</nav>
</header>
<main>{body}</main>
<footer>
<p class="flinks"><a href="/programs.html">Departments</a> <a href="/announcements.html">Announcements</a> <a href="/about.html">About</a>
<a href="/feed.xml">RSS</a> <a href="/data/items.json">JSON</a>
<a href="mailto:hello@bioeng.io">hello@bioeng.io</a></p>
<p>Meet in person: <a href="https://svbioeng.com/">Silicon Valley Bioengineering</a>, talks and team forming in the South Bay.</p>
<p>Headlines link straight to their publishers: only the title and the source appear here.</p>
<p>Last gathered {esc(stamp)}.</p>
</footer>
</div></body></html>"""


def ref_time(rec: dict, now: dt.datetime) -> dt.datetime:
    return now - dt.timedelta(hours=age_hours(rec, now))


def day_label(d: dt.datetime, now: dt.datetime) -> str:
    today = now.astimezone(dt.timezone.utc).date()
    day = d.astimezone(dt.timezone.utc).date()
    delta = (today - day).days
    if delta <= 0:
        return "Today"
    if delta == 1:
        return "Yesterday"
    if delta < 7:
        return d.strftime("%A")
    return str(d.day) + d.strftime(" %B")


def redundant_domain(source: str, domain: str) -> bool:
    """True when the domain just restates the source name (GEN / genengnews.com), so the
    row can drop it. Europe PMC / doi.org is not redundant and stays."""
    a = re.sub(r"[^a-z0-9]", "", source.lower())
    b = re.sub(r"[^a-z0-9]", "", domain.lower())
    return bool(a) and a in b


def secondary_link(r: dict) -> str:
    """The small second target: see more about it, as opposed to read it.

    Separate from the headline because they are different jobs. The label says what is
    actually there rather than a generic 'more', so the click is predictable.
    """
    if not has_substance(r):
        return ""
    n = len(set(r["sources"]))
    if n > 1:
        label = f"{n} outlets"
    elif r.get("hn_points"):
        label = "discussion"
    else:
        label = "abstract"
    return f'<a class="more" href="{esc(item_path(r))}">{label}</a>'


def render_row(r: dict, now: dt.datetime, with_when: bool = True) -> str:
    """Title links to the publisher. Supporting detail sits recessed beneath it, carrying
    the one secondary link. Comparable counts go in a fixed right-hand column."""
    srcs = list(dict.fromkeys(r["sources"]))
    joined = " / ".join(esc(s) for s in srcs)
    meta = [f'<b class="multi">{joined}</b>' if len(srcs) > 1 else joined]
    if with_when:
        meta.append(f'<span class="age">{esc(rel_age(r, now))}</span>')
    if len(srcs) > 1 or not redundant_domain(srcs[0], r["domain"]):
        meta.append(esc(r["domain"]))
    if r.get("topics"):
        meta.append(f'<span class="tp">{esc(topic_name(TOPIC_CACHE, r["topics"][0]))}</span>')
    sec = secondary_link(r)
    if sec:
        meta.append(sec)

    counts = ""
    if r.get("hn_points"):
        counts = f'<span class="ct" title="points on Hacker News">{r["hn_points"]}</span>'

    return (f'<li><span class="rbody">'
            f'<a class="rtitle" href="{esc(r["url"])}" rel="noopener">{esc(r["title"])}</a>'
            f'<span class="rmeta">{" ".join(meta)}</span></span>{counts}</li>')


def render_items(items: list[dict], now: dt.datetime, grouped: bool = False) -> str:
    """grouped no longer inserts day headings: the age sits on each row and in the sort,
    which is as much weight as a date needs."""
    if not items:
        return ('<p class="empty">Nothing here yet. The board fills itself every day '
                'from the sources listed on the <a href="/about.html">about page</a>.</p>')
    seq = sorted(items, key=lambda x: ref_time(x, now), reverse=True) if grouped else items
    return '<ul class="items">' + "".join(render_row(r, now) for r in seq) + "</ul>"


TOPIC_CACHE: list[dict] = []     # set once in main(); lets a row name its topic cheaply


def topic_name(topics: list[dict], slug: str) -> str:
    for t in topics:
        if t["slug"] == slug:
            return t["name"]
    return slug


def topic_links(rec: dict, topics: list[dict]) -> str:
    if not rec.get("topics"):
        return ""
    return " ".join(f'<a href="/t/{esc(s)}.html">{esc(topic_name(topics, s))}</a>'
                    for s in rec["topics"])


def render_item_page(rec: dict, topics: list[dict], related: list[dict], now: dt.datetime) -> str:
    srcs = ", ".join(dict.fromkeys(rec["sources"]))
    out = [f'<h1 class="itemhead">{esc(rec["title"])}</h1>',
           f'<p class="note">{esc(srcs)} · {esc(rel_age(rec, now))}</p>',
           f'<p class="golink"><a href="{esc(rec["url"])}" rel="noopener">Read it at '
           f'{esc(rec["domain"])}</a></p>']

    if rec.get("also"):
        rows = "".join(
            f'<li><a class="row" href="{esc(a["url"])}" rel="noopener">'
            f'<span class="rtitle">{esc(a["title"])}</span>'
            f'<span class="rmeta">{esc(a["source"])} {esc(a["domain"])}</span></a></li>'
            for a in rec["also"])
        out.append(f'<h2>Also filed by</h2><ul class="items">{rows}</ul>')

    # Abstracts are reproduced only for open-access preprint servers.
    if rec.get("open") and rec.get("summary"):
        # Credit the publisher, not the link resolver: a DOI link's domain is doi.org.
        credit = rec["sources"][0] if rec.get("sources") else rec["domain"]
        out.append(f'<h2>Abstract</h2><p class="abs">{esc(rec["summary"])}</p>'
                   f'<p class="note">Open-access abstract, as published via {esc(credit)}.</p>')

    if rec.get("comments_url"):
        out.append(f'<p><a href="{esc(rec["comments_url"])}" rel="noopener">'
                   f'Discussion on Hacker News</a>'
                   + (f' · {rec["hn_points"]} points' if rec.get("hn_points") else "") + "</p>")

    tl = topic_links(rec, topics)
    if tl:
        out.append(f'<h2>Topics</h2><p class="tlist">{tl}</p>')

    if related:
        rows = "".join(render_row(r, now, True) for r in related)
        out.append(f'<h2>Related</h2><ul class="items">{rows}</ul>')

    return "".join(out)


def render_topic_page(topic: dict, items: list[dict], now: dt.datetime) -> str:
    return (f'<h1>{esc(topic["name"])}</h1>'
            f'<p class="blurb">{esc(topic["blurb"])}</p>'
            f'<p class="note">{len(items)} item{"" if len(items) == 1 else "s"} '
            f'in the last {RETENTION_DAYS} days.</p>'
            + render_items(items, now, grouped=True))


def render_topic_index(topics: list[dict], counts: dict[str, int]) -> str:
    live = [t for t in topics if counts.get(t["slug"], 0) >= MIN_TOPIC_ITEMS]
    if not live:
        return ('<h1>Topics</h1><p class="empty">Topic pages appear once each has a few '
                'items behind it.</p>')
    rows = "".join(
        f'<div class="job"><a href="/t/{esc(t["slug"])}.html"><strong>{esc(t["name"])}</strong></a>'
        f'<div class="c">{counts[t["slug"]]} recent</div>'
        f'<p class="note">{esc(t["blurb"])}</p></div>'
        for t in sorted(live, key=lambda x: -counts[x["slug"]]))
    return f"<h1>Topics</h1>{rows}"


SEARCH_JS = """
<script>
(function(){
 var q=document.getElementById('sq'), out=document.getElementById('sout'),
     hits=document.getElementById('shits'), data=null, loading=false;
 function esc(s){var d=document.createElement('span');d.textContent=s;return d.innerHTML;}
 function row(i){
   var m=[i.sources.filter(function(v,x,a){return a.indexOf(v)===x}).join(' / '),i.domain];
   return '<li><a class="row" href="'+esc(i.page||i.url)+'">'
     +'<span class="rtitle">'+esc(i.title)+'</span>'
     +'<span class="rmeta">'+esc(m.join('  '))+'</span></a></li>';
 }
 function run(){
   var t=q.value.trim().toLowerCase();
   if(!data){out.innerHTML='';hits.textContent=loading?'Loading the index...':'';return;}
   if(t.length<2){out.innerHTML='';hits.textContent='Type at least two characters.';return;}
   var words=t.split(/\\s+/);
   var r=data.filter(function(i){
     var h=(i.title+' '+i.domain+' '+i.sources.join(' ')+' '+(i.summary||'')).toLowerCase();
     return words.every(function(w){return h.indexOf(w)>-1;});
   }).slice(0,80);
   hits.textContent=r.length?(r.length+(r.length===80?'+ matches':' matches')):'No matches.';
   out.innerHTML=r.map(row).join('');
 }
 function load(){
   if(data||loading)return; loading=true; hits.textContent='Loading the index...';
   fetch('/data/items.json').then(function(r){return r.json();}).then(function(j){
     data=j.items; loading=false; run();
   }).catch(function(){loading=false;hits.textContent='Could not load the index.';});
 }
 q.addEventListener('input',function(){load();run();});
 q.addEventListener('focus',load);
 var p=new URLSearchParams(location.search).get('q');
 if(p){q.value=p;load();}
 q.focus();
})();
</script>"""


def render_search() -> str:
    return ('<h1>Search</h1>'
            '<p class="note">Everything gathered in the last '
            f'{RETENTION_DAYS} days: titles, sources and open-access abstracts. '
            'Runs in your browser, nothing is logged.</p>'
            '<div class="sbox"><input id="sq" type="search" autocomplete="off" '
            'placeholder="crispr delivery, protein design, Bay Area" aria-label="Search"></div>'
            '<p id="shits"></p><ul class="items" id="sout"></ul>' + SEARCH_JS)


def render_opensearch() -> str:
    """Lets a browser or an agent add bioeng.io as a searchable source and query it
    directly, rather than having to scrape the page to find the search box."""
    return (f'<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<OpenSearchDescription xmlns="http://a9.com/-/spec/opensearch/1.1/">'
            f'<ShortName>{esc(SITE_NAME)}</ShortName>'
            f'<Description>{esc(TAGLINE)}</Description>'
            f'<InputEncoding>UTF-8</InputEncoding>'
            f'<Url type="text/html" method="get" template="{SITE_URL}/search.html?q={{searchTerms}}"/>'
            f'<Url type="application/json" method="get" template="{SITE_URL}/data/items.json"/>'
            f'<Url type="application/rss+xml" method="get" template="{SITE_URL}/feed.xml"/>'
            f'</OpenSearchDescription>')


def render_llms_txt(topics: list[dict], counts: dict[str, int], sources: list[dict],
                    now: dt.datetime) -> str:
    """llms.txt: a plain-language map of the site for language models and agents.

    The emerging convention is a markdown file at the root that says what the site is and
    where its machine-readable parts live. Cheap to produce and it is the one file an
    agent looking for 'a bioengineering news aggregator' can read and act on.
    """
    live = [t for t in topics if counts.get(t["slug"], 0) >= MIN_TOPIC_ITEMS]
    topic_lines = "\n".join(
        f"- [{t['name']}]({SITE_URL}/t/{t['slug']}.html): {t['blurb']}" for t in live)
    open_src = [s for s in sources if s.get("open")]
    return f"""# {SITE_NAME}

> {TAGLINE}. A continuously updated, curated board of bioengineering news, preprints,
> papers and jobs, published by {ORG_NAME}. Rebuilt daily from
> {len(sources)} sources.

bioeng.io aggregates headlines and links. It does not republish other people's articles:
for the {len(open_src)} open-access sources it also stores the abstract, and for everything
else it holds the title and the link only. Every item links to its publisher.

## Machine-readable

- [Full index, JSON]({SITE_URL}/data/items.json): every item from the last {RETENTION_DAYS} days
  with title, canonical URL, publisher domain, source list, topics and rank score. CORS is open.
- [Source health, JSON]({SITE_URL}/data/sources.json): per-source result of the last fetch.
- [Latest, RSS]({SITE_URL}/feed.xml)
- [Sitemap]({SITE_URL}/sitemap.xml)
- [OpenSearch]({SITE_URL}/opensearch.xml): query with {SITE_URL}/search.html?q=TERM

## Pages

- [{HOME_LABEL}]({SITE_URL}/): ranked by recency, how many independent outlets carried a
  story, and discussion elsewhere.
- [Research]({SITE_URL}/research.html): preprints and journal papers, newest first.
- [Topics]({SITE_URL}/topics.html): standing pages per subject, each with its own RSS feed.
- [Jobs]({SITE_URL}/jobs.html): openings in bioengineering, human-reviewed.
- [Search]({SITE_URL}/search.html): runs in the browser over the JSON index.
- [About]({SITE_URL}/about.html): sources, ranking formula, contact.

## Topics

{topic_lines}

## Related

- [Silicon Valley Bioengineering](https://svbioeng.com/): the in-person community behind
  bioeng.io. Talks and team forming in the South Bay. Events at https://svbioeng.com/events/.

## Contact

{CONTACT}

Last built {iso(now)}.
"""


def render_robots() -> str:
    """Explicitly welcoming the AI crawlers, because being cited by an assistant is a
    distribution channel and this site's content is links, not original journalism to
    protect. Flip any of these to Disallow if that view changes."""
    agents = ["GPTBot", "OAI-SearchBot", "ChatGPT-User", "ClaudeBot", "Claude-Web",
              "PerplexityBot", "Google-Extended", "Applebot-Extended", "CCBot", "Bytespider"]
    blocks = "\n\n".join(f"User-agent: {a}\nAllow: /" for a in agents)
    return (f"User-agent: *\nAllow: /\n\n{blocks}\n\n"
            f"Sitemap: {SITE_URL}/sitemap.xml\n")


def render_programs(programs: list[dict]) -> str:
    """A directory of bioengineering departments.

    It exists because departments are a content and hiring source the board follows, not
    as an attempt to outrank them. It is short and sourced rather than padded: a list of
    two hundred unverified links is a link farm, which is worth less than nothing.
    """
    rows = []
    for g in programs:
        feed = (' <span class="tp">followed</span>' if g.get("feed") else "")
        note = f'<div class="c">{esc(g["note"])}</div>' if g.get("note") else ""
        rows.append(
            f'<div class="job"><a href="{esc(g["url"])}" rel="noopener">'
            f'<strong>{esc(g["name"])}</strong></a>{feed}'
            f'<div class="c">{esc(g["place"])}</div>{note}</div>')
    return ('<h1>Departments</h1>'
            '<p class="note">University bioengineering departments, with the ones whose news '
            'feeds the board follows marked. Every entry here was checked by hand; the list '
            'is short because of that, and it grows as entries are confirmed. '
            'Know one that belongs? <a href="/submit.html">Send it</a>.</p>'
            + "".join(rows))


def render_sitemap(paths: list[str], now: dt.datetime) -> str:
    today = now.astimezone(dt.timezone.utc).date().isoformat()
    urls = "".join(f"<url><loc>{esc(SITE_URL + p)}</loc><lastmod>{today}</lastmod></url>"
                   for p in paths)
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'
            f"{urls}</urlset>")


def render_front(items: list[dict], now: dt.datetime) -> str:
    return (f"<h1>{esc(HOME_LABEL)}</h1>"
            '<p class="note">What is worth reading right now in bioengineering, ordered by how '
            'recent it is, how many independent outlets carried it, and how much it is being '
            'discussed elsewhere.</p>'
            + render_items(items, now, grouped=True) + SIGNUP_STRIP)


def render_jobs(jobs: list[dict]) -> str:
    if not jobs:
        body = ('<p class="empty">No openings posted yet. Post the first one: it is free '
                'while the board is getting started.</p>')
    else:
        body = "".join(
            f'<div class="job"><a href="{esc(j["url"])}" rel="noopener"><strong>{esc(j["title"])}</strong></a>'
            f'<div class="c">{esc(j["company"])}{": " + esc(j["location"]) if j.get("location") else ""}'
            f'{" · " + esc(j["posted"]) if j.get("posted") else ""}</div></div>'
            for j in jobs
        )
    form = """
<h2>Post an opening</h2>
<p class="note">Bioengineering, synthetic biology, computational biology, lab tooling. A person reads
every submission before it appears, usually within a day.</p>
<form name="job-post" method="POST" action="FORMS_ENDPOINT_URL">
<input type="hidden" name="form-name" value="job-post">
<p style="display:none"><label>Leave this empty <input name="bot-field"></label></p>
<label for="j1">Company</label><input id="j1" name="company" required>
<label for="j2">Role</label><input id="j2" name="title" required>
<label for="j3">Location</label><input id="j3" name="location" placeholder="South San Francisco, or Remote" required>
<label for="j4">Link to the posting</label><input id="j4" name="url" type="url" required>
<label for="j5">Your email, not published</label><input id="j5" name="email" type="email" required>
<button type="submit">Post opening</button></form>"""
    form = form.replace("FORMS_ENDPOINT_URL", FORMS_ENDPOINT)
    return f"<h1>Jobs</h1>{body}{form}"


def render_announcements(items: list[dict]) -> str:
    if not items:
        body = ('<p class="empty">Nothing posted yet. If your lab or company has something to '
                'share, this is the place.</p>')
    else:
        body = "".join(
            f'<div class="job"><a href="{esc(a["url"])}" rel="noopener"><strong>{esc(a["title"])}</strong></a>'
            f'<div class="c">{esc(a.get("org", ""))}{" · " + esc(a["posted"]) if a.get("posted") else ""}</div>'
            f'{"<p>" + esc(a["text"]) + "</p>" if a.get("text") else ""}</div>'
            for a in items
        )
    form = """
<h2>Post an announcement</h2>
<p class="note">A launch, a raise, a paper out, a call for collaborators. A person reads every
submission before it appears.</p>
<form name="announcement" method="POST" action="FORMS_ENDPOINT_URL">
<input type="hidden" name="form-name" value="announcement">
<p style="display:none"><label>Leave this empty <input name="bot-field"></label></p>
<label for="a1">Company or lab</label><input id="a1" name="org" required>
<label for="a2">Headline</label><input id="a2" name="title" required>
<label for="a3">Link</label><input id="a3" name="url" type="url" required>
<label for="a4">A sentence or two, optional</label><textarea id="a4" name="text" rows="3"></textarea>
<label for="a5">Your email, not published</label><input id="a5" name="email" type="email" required>
<button type="submit">Post announcement</button></form>"""
    form = form.replace("FORMS_ENDPOINT_URL", FORMS_ENDPOINT)
    return f"<h1>Announcements</h1>{body}{form}"


def render_submit() -> str:
    return """<h1>Submit</h1>
<p class="note">A paper, a preprint, a tool, a blog post, a company announcement: anything someone
working in bioengineering would want to read. You can also suggest a whole feed to pull in
permanently, which is the more useful contribution.</p>
<form name="submit-link" method="POST" action="FORMS_ENDPOINT_URL">
<input type="hidden" name="form-name" value="submit-link">
<p style="display:none"><label>Leave this empty <input name="bot-field"></label></p>
<label for="s1">Link</label><input id="s1" name="url" type="url" required>
<label for="s2">Title, if the page does not make it obvious</label><input id="s2" name="title">
<label for="s3">What is it</label>
<select id="s3" name="kind">
<option value="link">A single link</option>
<option value="source">A feed to follow from now on</option></select>
<label for="s4">Your email, if you want a reply</label><input id="s4" name="email" type="email">
<button type="submit">Send it in</button></form>""".replace("FORMS_ENDPOINT_URL", FORMS_ENDPOINT)


def render_about(sources: list[dict]) -> str:
    def group(sec):
        rows = "".join(f'<li><a href="{esc(s["url"])}" rel="noopener">{esc(s["name"])}</a></li>'
                       for s in sources if s["section"] == sec)
        return rows
    events = (f"""<h2>Events</h2>
<p>Upcoming events are on <a href="{LUMA_PAGE}">Luma</a>; subscribe there to get them in
your own calendar.</p>
<iframe class="cal" src="{LUMA_EMBED}" loading="lazy" title="Upcoming events"></iframe>
""" if SHOW_EVENTS else "")
    return f"""<h1>About</h1>
<p>bioeng.io gathers new preprints, papers, company news and community discussion from
across bioengineering, every day, and puts the most worthwhile of it on one page.
It is an index, not a publication: only the headline and its source appear here, and
every link goes straight to whoever wrote it.</p>
<p>Open-access work is treated differently from paid journalism. For preprint servers and
open-access journals the abstract is reproduced alongside the link, because that material
is published to be shared. For everything behind a paywall the board holds the headline
and the link, nothing more.</p>
<p>bioeng.io is independent and not affiliated with any of the publishers it links to.
Corrections, feeds worth adding and anything else:
<a href="mailto:{CONTACT}">{CONTACT}</a>.</p>
<h2>In person</h2>
<p>bioeng.io has an in-person side: <a href="https://svbioeng.com/">Silicon Valley
Bioengineering</a> (SV BioEng), a South Bay community for developers, engineers,
biologists, founders, researchers and students working where software, hardware and
biology meet. Talks and team forming. Upcoming events are at
<a href="https://svbioeng.com/events/">svbioeng.com/events</a>.</p>
{events}<h2>How the front page is ordered</h2>
<p>Each item gets a score that decays with age: the weight of its source, plus a bonus when
several independent outlets carry the same story, plus whatever discussion it is getting on
Hacker News, all divided by (hours&nbsp;old&nbsp;+&nbsp;2)<sup>{GRAVITY}</sup>.</p>
<p>There is no voting yet, on purpose. A vote count nobody is contributing to tells a reader
the place is empty. It goes in when enough people are here for the numbers to mean something.</p>
<h2>Where it comes from</h2>
<p class="note">Preprints and journals</p><ul class="src">{group("research")}</ul>
<p class="note">News</p><ul class="src">{group("news")}</ul>
<p class="note">Community</p><ul class="src">{group("community")}</ul>
<p>Something missing? <a href="/submit.html">Send the feed</a>.</p>"""


def render_rss(items: list[dict], now: dt.datetime, title: str = f"{SITE_NAME}: {HOME_LABEL}",
               link: str = f"{SITE_URL}/", desc: str = TAGLINE, self_path: str = "/feed.xml") -> str:
    def rfc822(d: dt.datetime) -> str:
        return email.utils.format_datetime(d.astimezone(dt.timezone.utc))
    out = [f"""<?xml version="1.0" encoding="UTF-8"?>
<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom"><channel>
<title>{esc(title)}</title><link>{esc(link)}</link>
<atom:link href="{esc(SITE_URL + self_path)}" rel="self" type="application/rss+xml"/>
<description>{esc(desc)}</description><lastBuildDate>{rfc822(now)}</lastBuildDate>"""]
    for r in items:
        pub = parse_date(r.get("published") or "") or parse_date(r.get("first_seen") or "") or now
        out.append(f"<item><title>{esc(r['title'])}</title><link>{esc(r['url'])}</link>"
                   f"<guid isPermaLink=\"false\">{esc(r['id'])}</guid><pubDate>{rfc822(pub)}</pubDate>"
                   f"<description>{esc(', '.join(dict.fromkeys(r['sources'])))}</description></item>")
    out.append("</channel></rss>")
    return "\n".join(out)


def write(path: Path, text: str):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--offline", metavar="DIR", help="read fixtures from DIR instead of the network")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--now", help="override current time (ISO), for tests")
    args = ap.parse_args(argv)

    now = parse_date(args.now) if args.now else dt.datetime.now(dt.timezone.utc)
    log = lambda s: print(s, file=sys.stderr)

    cfg = load_json(FEEDS_FILE, {"sources": []})
    # Entries that carry only "_group" are section headings for the human reading the file.
    sources = [s for s in cfg["sources"] if s.get("url")]
    topics = load_json(TOPICS_FILE, {"topics": []})["topics"]
    TOPIC_CACHE[:] = topics
    weights = {s["short"]: float(s.get("weight", 1.0)) for s in sources}

    log(f"[{iso(now)}] fetching {len(sources)} sources")
    fresh, report = collect(sources, Path(args.offline) if args.offline else None, now, log)
    fresh = merge_by_title(fresh)

    state = {} if args.dry_run else load_json(STATE_FILE, {})
    state = merge_state(state, fresh, now)
    evicted = drop_removed_sources(state, {s["short"] for s in sources})
    if evicted:
        log(f"  evicted {evicted} items from sources no longer in feeds.json")
    state = {i: r for i, r in state.items() if keep_item(r, sources)}
    tag_items(state, topics)

    view = cluster_similar(list(state.values()), now)
    ranked = sorted(view, key=lambda r: score(r, weights, now), reverse=True)
    for r in ranked:
        r["score"] = round(score(r, weights, now), 4)

    if args.dry_run:
        for r in ranked[:20]:
            print(f"{r['score']:7.3f}  [{r['section']:9}] {r['title'][:80]}  ({', '.join(r['sources'])})")
        return 0

    ok_n = sum(1 for r in report if r["ok"])
    if ok_n == 0 and state:
        log("!! every source failed; keeping previous site output untouched")
        return 1

    save_json(STATE_FILE, state)

    front, seen_src = [], {}
    for r in ranked:
        key = r["sources"][0]
        if seen_src.get(key, 0) >= MAX_PER_SOURCE_FRONT:
            continue
        seen_src[key] = seen_src.get(key, 0) + 1
        front.append(r)
        if len(front) >= FRONT_PAGE_N:
            break
    research = [r for r in ranked if r["section"] == "research"][:SECTION_PAGE_N]
    jobs = load_json(JOBS_FILE, [])
    ann = load_json(ANNOUNCE_FILE, [])

    write(PUBLIC / "index.html", layout(
        f"{SITE_NAME}: {TAGLINE}", "front", render_front(front, now), now, canonical="/",
        ld=jsonld(ld_site(), ld_org(), ld_itemlist(front, f"{SITE_NAME}: {HOME_LABEL}", "/"))))
    write(PUBLIC / "research.html", layout(
        f"Research: {SITE_NAME}", "research",
        "<h1>Research</h1>"
        '<p class="note">Preprints and journal papers, newest first.</p>'
        + render_items(research, now, grouped=True), now, canonical="/research.html",
        desc="New bioengineering preprints and journal papers, updated daily.",
        ld=jsonld(ld_itemlist(research, "Research", "/research.html"),
                  ld_breadcrumb([("bioeng.io", "/"), ("Research", "/research.html")]))))
    write(PUBLIC / "jobs.html", layout(f"Jobs: {SITE_NAME}", "jobs", render_jobs(jobs), now))
    write(PUBLIC / "announcements.html", layout(f"Announcements: {SITE_NAME}", "announcements",
                                                render_announcements(ann), now))
    write(PUBLIC / "submit.html", layout(f"Submit: {SITE_NAME}", "submit", render_submit(), now))
    write(PUBLIC / "about.html", layout(f"About: {SITE_NAME}", "about", render_about(sources), now))
    write(PUBLIC / "thanks.html", layout(f"Thanks: {SITE_NAME}", "",
                                         "<h1>Thanks</h1><p>That came through. If it needs a reply, "
                                         "it will go to the address you gave.</p>"
                                         '<p><a href="/">Back to the front page</a></p>', now))
    # --- permanent pages: one per qualifying item, one per topic ---
    by_topic: dict[str, list[dict]] = {t["slug"]: [] for t in topics}
    for r in ranked:
        for s in r.get("topics", []):
            by_topic[s].append(r)
    counts = {s: len(v) for s, v in by_topic.items()}
    live_topics = [t for t in topics if counts.get(t["slug"], 0) >= MIN_TOPIC_ITEMS]

    item_paths = []
    for r in ranked:
        if not has_substance(r):
            continue
        # Related = items sharing a topic, nearest first by score, excluding itself.
        pool, seen = [], {r["id"]}
        for s in r.get("topics", []):
            for o in by_topic[s]:
                if o["id"] not in seen:
                    seen.add(o["id"])
                    pool.append(o)
        path = item_path(r)
        write(PUBLIC / path.lstrip("/"),
              layout(f'{r["title"][:90]}: {SITE_NAME}', "",
                     render_item_page(r, topics, pool[:6], now), now,
                     desc=f'{", ".join(dict.fromkeys(r["sources"]))}: {r["title"][:150]}',
                     canonical=path,
                     ld=jsonld(
                         ld_breadcrumb([("bioeng.io", "/"), (r["title"][:60], path)]),
                         {"@context": "https://schema.org", "@type": "ItemList",
                          "name": r["title"], "url": SITE_URL + path,
                          "numberOfItems": 1 + len(r.get("also") or []),
                          "itemListElement": [
                              {"@type": "ListItem", "position": i + 1, "name": x["title"],
                               "url": x["url"]}
                              for i, x in enumerate(
                                  [{"title": r["title"], "url": r["url"]}] + list(r.get("also") or []))]})))
        item_paths.append(path)

    topic_paths, topic_feeds = [], []
    for t in live_topics:
        path = f'/t/{t["slug"]}.html'
        tit = by_topic[t["slug"]][:TOPIC_PAGE_N]
        feed_path = f'/t/{t["slug"]}.xml'
        write(PUBLIC / path.lstrip("/"),
              layout(f'{t["name"]}: {SITE_NAME}', "topics",
                     render_topic_page(t, tit, now), now,
                     desc=t["blurb"][:300], canonical=path,
                     ld=jsonld(
                         {"@context": "https://schema.org", "@type": "CollectionPage",
                          "name": f'{t["name"]} news and research',
                          "url": SITE_URL + path, "description": t["blurb"],
                          "isPartOf": {"@id": f"{SITE_URL}/#website"},
                          "about": {"@type": "Thing", "name": t["name"]}},
                         ld_breadcrumb([("bioeng.io", "/"), ("Topics", "/topics.html"),
                                        (t["name"], path)]),
                         ld_itemlist(tit, t["name"], path))))
        write(PUBLIC / feed_path.lstrip("/"),
              render_rss(tit[:40], now, title=f'{SITE_NAME}: {t["name"]}',
                         link=SITE_URL + path, desc=t["blurb"], self_path=feed_path))
        topic_paths.append(path)
        topic_feeds.append(feed_path)

    programs = load_json(PROGRAMS_FILE, {"programs": []})["programs"]
    write(PUBLIC / "programs.html", layout(
        f"Bioengineering departments: {SITE_NAME}", "programs", render_programs(programs), now,
        desc="A checked directory of university bioengineering departments.",
        canonical="/programs.html",
        ld=jsonld(ld_breadcrumb([("bioeng.io", "/"), ("Departments", "/programs.html")]),
                  {"@context": "https://schema.org", "@type": "ItemList",
                   "name": "Bioengineering departments",
                   "url": f"{SITE_URL}/programs.html",
                   "numberOfItems": len(programs),
                   "itemListElement": [
                       {"@type": "ListItem", "position": i + 1,
                        "item": {"@type": "CollegeOrUniversity", "name": g["name"],
                                 "url": g["url"]}}
                       for i, g in enumerate(programs)]})))
    write(PUBLIC / "search.html", layout(f"Search {SITE_NAME}", "search", render_search(), now,
                                         desc="Search recent bioengineering news, preprints "
                                              "and papers.", canonical="/search.html"))
    write(PUBLIC / "topics.html", layout(f"Topics: {SITE_NAME}", "topics",
                                         render_topic_index(topics, counts), now,
                                         desc="Bioengineering news and research by topic.",
                                         canonical="/topics.html"))

    write(PUBLIC / "feed.xml", render_rss(front, now))
    write(PUBLIC / "sitemap.xml", render_sitemap(
        ["/", "/research.html", "/topics.html", "/jobs.html", "/announcements.html",
         "/submit.html", "/about.html", "/search.html", "/programs.html"] + topic_paths + item_paths, now))
    if STATIC.is_dir():
        for f in sorted(STATIC.iterdir()):
            if f.is_file() and f.name != "mark.svg":   # mark is inlined, not served
                (PUBLIC / f.name).write_bytes(f.read_bytes())
    write(PUBLIC / "robots.txt", render_robots())
    # GitHub Pages serves 404.html for any missing path, and already sends open CORS and a
    # ten-minute cache on every file, which is what the old Netlify _headers file set.
    write(PUBLIC / "404.html", layout(f"Not found: {SITE_NAME}", "",
                                      "<h1>Not found</h1><p>Nothing lives at this address. Older "
                                      f"items drop off after {RETENTION_DAYS} days.</p>"
                                      '<p><a href="/">Back to the front page</a> or '
                                      '<a href="/search.html">search</a>.</p>', now, noindex=True))
    # Where the forms function sends someone whose submission was missing something.
    write(PUBLIC / "form-error.html", layout(f"Not sent: {SITE_NAME}", "",
                                             "<h1>That didn't go through</h1><p>Something in the "
                                             "form was missing or not in the expected format. Go "
                                             "back, check the email address and links, and try "
                                             "again.</p>"
                                             f'<p>Still stuck? Email <a href="mailto:{CONTACT}">'
                                             f"{CONTACT}</a>.</p>", now, noindex=True))
    write(PUBLIC / "opensearch.xml", render_opensearch())
    write(PUBLIC / "llms.txt", render_llms_txt(topics, counts, sources, now))

    # Published index, also the corpus the in-browser search reads. "page" lets a hit route
    # to the item page when one exists, matching how rows behave everywhere else.
    index = []
    for r in ranked[:600]:
        e = {k: r.get(k) for k in ("id", "title", "url", "domain", "sources", "summary",
                                   "published", "topics", "hn_points", "score")}
        if has_substance(r):
            e["page"] = item_path(r)
        index.append(e)
    save_json(PUBLIC / "data" / "items.json",
              {"generated": iso(now), "count": len(ranked), "items": index})
    save_json(PUBLIC / "data" / "sources.json", {"generated": iso(now), "report": report})

    log(f"done: {len(fresh)} fetched, {len(state)} in state, {ok_n}/{len(sources)} sources ok; "
        f"{len(item_paths)} item pages, {len(topic_paths)} topic pages, "
        f"{len(item_paths) + len(topic_paths) + 7} URLs in sitemap")
    return 0


if __name__ == "__main__":
    sys.exit(main())
