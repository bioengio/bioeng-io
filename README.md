# bioeng.io

Bioengineering news, research and community. A curated board rebuilt every day at
4 AM Pacific by `.github/workflows/build.yml` and served by GitHub Pages.

- `build.py`: fetches the sources and writes the site into `public/` (not committed).
- `feeds.json`, `topics.json`, `programs.json`: sources, topic pages, departments.
- `data/items.json`: the board's memory. Committed back after every run. Don't edit or delete it.
- `data/jobs.json`, `data/announcements.json`: approved posts, edited by hand.
- `static/`: icons and the share image (`make_assets.py` regenerates them; needs Pillow).

The forms post to a Supabase Edge Function (`bioeng-io-forms`), kept outside this repo.

Try it locally: `py build.py`, then `py -m http.server -d public 8000`.
