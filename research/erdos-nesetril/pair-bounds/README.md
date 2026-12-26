# Pair-count experiments for degrees 7 through 15

Original experiment by OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 149](https://www.erdosproblems.com/149) · [Issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339)

## Written argument and exact replay

Follow-up by [qqhgdkktu](https://github.com/qqhgdkktu) with OpenAI Codex.

The [proof](proof.md) gives a counting argument for all nine proposed
bounds, subject to review. It includes a 7-regular example where charging
four-cycles without allowing for repeated opposite edges would fail.
The parity-refined conjecture stays open in all nine degrees.

From this directory run the following with standard Python 3.12.

```sh
python3 -I -B verify_pairs.py
python3 -O -I -B verify_pairs.py
python3 -B test_verify_pairs.py
```

The [checker](verify_pairs.py) reads [29 integer certificates](certificates.jsonl).
It computes all 74 edge counts and tests each of the 12,468 possible
pairs of edge count and support size across the nine degrees. It
derives the coefficients directly from the counts in the proof.
Neither search script nor SciPy is imported. A missing contradiction
raises an error with the first uncovered case.

The prices come from the original search. At a fixed support size
the upper and lower support rows become one equality. We combined
the two charges per degree, removed the explicit path and loss variables,
then reused prices wherever the exact inequality still held. Smaller
rounded integers were accepted only after checking coverage again.
The proof needs only the supplied integers, regardless of how they
were found. The 155 intervals below describe the original run.

### Checks and scope

* On CPython 3.14.2 with NumPy 2.5.5 and SciPy 1.18.1 the original
  search reproduced the digest below. The separate replay gave
  byte-identical output with and without `-O` on CPython 3.12.12.
  The new checker’s stdout SHA-256 is `e029d00d91d0cf95f19d827949f039c5cae269fb71c52528533cdcf64a0c4011`.
* After canonicalizing ties, the pair types agree with the original
  enumerator for each degree. Expanding the prices against the
  original columns with the support size fixed also excludes every
  case. Removing any one of the 29 records leaves an uncovered case
  for this particular set of certificates.
* The [Peng–Wu verifier](https://zenodo.org/records/25143307) passed
  in both modes with the output digest in their Section 9. We use
  their Theorem 4 as a theorem input. Running the authors' verifier
  does not independently establish its correctness.
* The first general bound in [critical partitions](../critical-partitions.md)
  gives 69, 91, 116, 144, 174, 208, 245, 285 and 328 colors in these
  degrees. [Correia, Theorem 1](https://zenodo.org/records/25408224)
  gives 78 at degree seven. The sharp results of
  [Liu, Wang and Shao](https://arxiv.org/abs/2612.33441) at four
  and [Cheng and Wang](https://arxiv.org/abs/2612.29989) from 1275
  do not cover this range. The latter paper's all-degree fractional
  result concerns a different coloring parameter. This comparison
  makes no priority claim. External review of the written argument
  is pending. There is no Lean verification here.

## Original experiment

**Research checkpoint.** These programs search for contradictions in finite systems of inequalities suggested by the [degree-six argument](https://github.com/1337isnot1337/solved-conjectures/blob/38a390b75452d94b5603e1ad6c0106c8550af0a7/research/erdos-nesetril/degree-six.md). The replay succeeded for all 74 edge counts below.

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

### Reproducing the search

Run `python3 check_pair_bounds.py` in this directory with Python 3.12.3, NumPy 1.26.4 and SciPy 1.11.4. It imports the adjacent `check_degree_six.py`, which generalizes the pair types and constraints. The [original degree-six checker](https://github.com/1337isnot1337/solved-conjectures/blob/38a390b75452d94b5603e1ad6c0106c8550af0a7/research/erdos-nesetril/check_degree_six.py) remains unchanged.

For each degree and palette size the program computes the edge counts to test. For an edge count of $n$ at maximum degree $d$ it starts with support sizes from $`\lceil 2n/d\rceil`$ through $2n$. SciPy proposes multipliers. The program rounds them, checks their signs and uses integer arithmetic to compare a lower bound for the combined columns with the combined right side. If the comparison fails, it bisects the support interval. It raises an error if a singleton remains unresolved.

Each output row gives the degree, palette size, edge count, loss cap and number of certified intervals. The replay produced 155 intervals in total. Its standard output had SHA-256 digest `1493b29b51419d568cbec24d8aed58d0d5801eed1f432c4208d93e652846e2cc`. Different optimizer choices may change the subdivision. The first 38 rows matched the interrupted calculation exactly.

The smaller driver `single.py` checks only the last edge count for each argument. For example, `python3 single.py 11,173` examines 89 edges. Earlier searches at palette sizes 114, 206, 243 and 283 for degrees 9, 12, 13 and 14 left unresolved cases. A failed search does not produce a counterexample.
