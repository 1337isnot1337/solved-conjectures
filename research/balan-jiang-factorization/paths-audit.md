# Checks and scope of the path construction

**12 December 2026.** Written argument with author checks, without independent mathematical review, refereeing or Lean verification. [Proof](paths.md) · [Orthogonal products](mixing.md) · [Exact check](check_paths.py) · [Issue #1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513)

## Statement and priority boundary

[Bandeira, Oberwolfach Report 21/2024, Open Problem 11, printed p. 1174](https://ems.press/content/serial-article-files/49476#page=12) asks for the growth of the supremum over nonzero complex positive semidefinite matrices. The denominator is the sum of absolute values of all entries. The lower bound concerns the infimum over **all** finite positive rank-one decompositions. The path construction replaces a fixed power loss in the [earlier result](lower.md) by a logarithmic loss. It leaves the constant-factor order open.

For background and attribution see the [earlier audit](REVIEW.md). The new argument uses a different family of matrices. The only external random-matrix comparison used here is [Bandeira, Boedihardjo and van Handel, Corollary 2.2 and Lemma 2.4](https://arxiv.org/pdf/2108.06312#page=10). In particular the expectation in that corollary is for a Gaussian matrix. We use it before conditioning on the orthogonal polar factors. The product estimate in this note only controls two prescribed small sets. It makes no assertion that the product has the full restricted isometry property at linear sparsity, or that it gives an optimal fast dimension reduction.

The 12 December screen used the earlier venue records and new queries on Balan–Jiang, Bandeira–Mixon–Steinerberger, positive factorization, entrywise norm, the earlier arXiv identifiers and the published lower bound. It included the workshop statement, author slides, arXiv, Semantic Scholar citations, DataCite including the Valency Hub prefix, Hexagon, Palomar, the Omega tracker and research index, Principia Math, Lee Marshall's list, Mathlib, formal-conjectures, open-math-agents, the Justin Sun Prize, personal repository searches, the graph-theory-AI catalogues, open-problems-catalog, count-ex-machina, MathDiscoveries, OpenAI's index, aixiv and indexed web results. The GitHub search initially hit a rate limit and later succeeded. OpenAlex citing-work requests were rate-limited. Some searches use metadata or local index snapshots. Social, forum and Wikipedia coverage was limited. There is no corresponding Erdős, OEIS or Kourovka number. We found no earlier full resolution in that bounded screen.

[Vaseghi v4](https://doi.org/10.5281/zenodo.25090762) gives deterministic projector examples, an upper bound for projectors, and approximation results. Our examples have a small spectral shift, are positive definite and need only exist. The two permanent branches and the open and closed issue and PR inventory identified the [existing partial publication](https://github.com/1337isnot1337/solved-conjectures/pull/1544). This is a continuation of that question.

## Uniformity and parameter checks

1. In the product estimate, start a trajectory at a **fixed** time from a **fixed** flat test. The deletion of the largest entries precedes the next random step. The conditional bound can therefore be iterated. The union bound costs at most the number of signed flat tests times the number of times and scales. The Gram estimate then allows the entire sequence of maximizing tests to depend on the realized matrices.
2. The scales obey $`R/B=O(p^{-8})`$, $`K/N=O(p^{-8})`$ and $`Rp/m=O(p^{-4})`$. Thus both error terms in (4) of the mixing proof, divided by the number of steps, are small constants times $`p^{-2}`$ plus $`O(1/m)`$. Taking the square root and summing over $`p+1`$ scales is allowed. The choice of the successful cut can depend on all steps. We estimate the event of failure at each fixed cut first.
3. The two types of nets have logarithmic sizes $`O(k\log p)=o(s)`$ and $`O(s\log p)=o(N/p^8)`$. For the first estimate count multisets of columns, since their order is immaterial. For a product in copy $`i`$, its output tests in (6) of the path proof are all sparse in the middle basis. The other dictionary comes from copy $`j\ne i`$. For the diagonal signs the two dictionaries are fixed independently of those signs, including at the middle times. The random event giving the endpoint separation need not be independent of these events.
4. The weak penalties at the ends are essential to the estimate of the sum of squared norms in (5). With unit penalties their contribution would be of order $`bN`$ instead of $`bN/T`$. The negative trace uses $`f+g=1`$ and includes all $`T+1`$ times.
5. The final powers come from $`k`$ of order $`N/p^9`$, $`T`$ of order $`p^7`$ and $`\sqrt B`$ of order $`p^5`$. The ratio is bounded below by a constant times $`N/p^{9+14+5}`$. Replacing $`N`$ by the ambient dimension costs seven more powers. The proof chooses all constants before taking the dimension large.

## Exact finite checks

Run `python3 -I -O -B check_paths.py` from the directory containing this note. The standard-library script constructs three rational examples in the original coordinates, tests positive definiteness by exact elimination, and forms the two quadratic forms using the nonconstant interpolation. It checks the exact trace formula and the upper bound on the sum of energies.

| Order | Endpoint norm | Trace pairing |
| ---: | ---: | ---: |
| 40 | 0 | −1/40 |
| 96 | 1/3 | −24/1225 |
| 176 | 1/2 | −11/625 |

These examples deliberately impose the endpoint angles. They check the coordinate changes and the pairing. They do not establish the random mixing event or certify the asymptotic lower bound by computation.
