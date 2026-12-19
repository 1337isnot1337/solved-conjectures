# Prior-art search scripts, 12 December 2026

Archived query lists and source filters for the research notes. These programs are exploratory. Responses change, some sites throttle requests and absence from a search cannot establish priority. See the individual proof packages for what was actually checked. No responses or local configuration are included.

The collection scripts expect an existing output directory in the environment variable `T`, outside the checkout. They use Python with Requests and read public GitHub data via `gh api`. The original two request timeouts are retained in a shared local helper. The event-specific operations used for publishing and managing issues are excluded. The scripts were syntax checked after moving the helper. No new research runs were performed at wrap-up.

* `get934.py` is the line-diameter search and uses `pdftotext` on downloaded PDFs. `more934.py` is a follow-up from the output directory. `garbe.py` is for the diameter-three defect problem.
* `41.py`, `263.py` and `probe864.py` with `retry864.py` are the corresponding Erdős problem searches.
* `screenX.py` takes `dtz` or `dice`. The latter was a preliminary screen only. `screenR.py`, `screen158.py` and `screen1192.py` take the respective arguments `ruzsa`, `158` and `1192`.
* The two `filter.py` scripts expect the corresponding existing result files in the current working directory. The filters and `more934.py` use Beautiful Soup.
