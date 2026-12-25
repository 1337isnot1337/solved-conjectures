# Pair-count experiments for degrees 7 through 15

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 149](https://www.erdosproblems.com/149) · [Issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339)

**Research checkpoint.** These programs search for contradictions in finite systems of inequalities suggested by the [degree-six argument](https://github.com/1337isnot1337/solved-conjectures/blob/38a390b75452d94b5603e1ad6c0106c8550af0a7/research/erdos-nesetril/degree-six.md). The replay succeeded for all 74 edge counts below. The reduction from graphs to these systems still needs a written proof and independent review, including the loss accounting for multiple triangles on a red edge. The proposed palette sizes remain conjectural.

| Maximum degree | Proposed palette size | Edge counts tested, inclusive | Certified intervals of support sizes |
| ---: | ---: | ---: | ---: |
| 7 | 68 | 36–41 | 8 |
| 8 | 90 | 46–50 | 5 |
| 9 | 115 | 56–60 | 5 |
| 10 | 142 | 66–76 | 40 |
| 11 | 173 | 78–89 | 40 |
| 12 | 207 | 92–101 | 18 |
| 13 | 244 | 108–114 | 7 |
| 14 | 284 | 124–128 | 5 |
| 15 | 326 | 138–150 | 27 |

## Reproducing the calculation

Run `python3 check_pair_bounds.py` in this directory with Python 3.12.3, NumPy 1.26.4 and SciPy 1.11.4. It imports the adjacent `check_degree_six.py`, which generalizes the pair types and constraints. The [original degree-six checker](https://github.com/1337isnot1337/solved-conjectures/blob/38a390b75452d94b5603e1ad6c0106c8550af0a7/research/erdos-nesetril/check_degree_six.py) remains unchanged.

For each degree and palette size the program computes the edge counts to test. For an edge count of $n$ at maximum degree $d$ it starts with support sizes from $`\lceil 2n/d\rceil`$ through $2n$. SciPy proposes multipliers. The program rounds them, checks their signs and uses integer arithmetic to compare a lower bound for the combined columns with the combined right side. If the comparison fails, it bisects the support interval. It raises an error if a singleton remains unresolved.

Each output row gives the degree, palette size, edge count, loss cap and number of certified intervals. The replay produced 155 intervals in total. Its standard output had SHA-256 digest `1493b29b51419d568cbec24d8aed58d0d5801eed1f432c4208d93e652846e2cc`. Different optimizer choices may change the subdivision. The first 38 rows matched the interrupted calculation exactly.

The smaller driver `single.py` checks only the last edge count for each argument. For example, `python3 single.py 11,173` examines 89 edges. Earlier searches at palette sizes 114, 206, 243 and 283 for degrees 9, 12, 13 and 14 left unresolved cases. A failed search does not produce a counterexample.
