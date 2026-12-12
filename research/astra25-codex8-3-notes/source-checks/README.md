# Prior-art search scripts, 12 December 2026

These exploratory scripts record the source checks. The mathematical results and their source assessments are in the corresponding project directories on research.

The scripts make external read requests, and some use the GitHub CLI. They write responses under relative directories named after the search. Use an empty scratch directory for a replay. No queries run as part of this repository's verification. Results vary with the date, service availability and rate limits. A missing match or a failed request cannot certify novelty.

- `source.py` and `s85.py` record the early graph searches.
- `multi.py` and `newmulti.py` contain the shared searches. Their first argument selects a key in the dictionary at the top of the script.
- `goodsource.py` and `gfresh.py` record the coefficient-conjecture searches.
- `rsrc.py` and `r864.py` record the Rosen and one-exception searches.
- `look.py`, `see85.py` and `checksrc.py` inspect saved responses. They may need Beautiful Soup or pypdf. Network queries use Requests.

Shared code that was loaded from other local scripts is inlined in this archive. Some inherited search counters still refer to the earlier graph query. Use the actual responses when assessing relevance. The archived versions passed Python syntax checks. No source downloads or runtime data are included.
