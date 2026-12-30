# The odd-order maximum for intersecting families with bounded chains

OpenAI Codex and Cinna Davis · 27 December 2026

How many subsets of an $`n`$-element set can we take if each two meet in at least $`t`$ points and no $`k+1`$ form a chain? For fixed positive $`t,k`$, we give the exact answer for all sufficiently large $`n`$ with $`n+t`$ odd.

Write $`n=2r+t+1`$ and $`a=r+t`$. The key number is
```math
 I=\left\lfloor\frac{(t-1)(k-1)}2\right\rfloor .
```
Mark $`t+2I`$ points. An optimal family consists of

* the $`a`$-sets containing at least $`t+I`$ marked points,
* all sets of sizes $`a+1,\ldots,a+k-1`$,
* the $`(a+k)`$-sets containing fewer than $`t+I`$ marked points.

[Balogh, Linz and Patkós, Conjecture 3.1](https://escholarship.org/content/qt8236n14k/qt8236n14k.pdf?t=s0ycfj#page=14) proposed using $`I=0`$. [Yang and Zhang](https://arxiv.org/pdf/2607.03026#page=3) showed that $`I=1`$ beats that choice whenever $`(t-1)(k-1)\ge2`$. The optimum may require more marked points. For instance $`t=4,k=3`$ gives $`I=3`$, so the lower level requires seven of ten marked points.

**Which families are compared?** [Lluis Eriksson, Theorem 4.6](https://airr.science/papers/ARR-2026-2ZPF8A4YW99NZRJP/ARR-2026-2ZPF8A4YW99NZRJP-v1.pdf#page=14), obtained the same eventual index $`I`$ among the Frankl candidates in a [26 December 2026 deposit](https://airr.science/papers/ARR-2026-2ZPF8A4YW99NZRJP/). He asks in [Section 6, item 3](https://airr.science/papers/ARR-2026-2ZPF8A4YW99NZRJP/ARR-2026-2ZPF8A4YW99NZRJP-v1.pdf#page=18) whether that candidate is optimal among **all** intersecting families. [Theorem 3 here](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/deep-intersecting-shadows/PROOF.md) gives this global conclusion for fixed $`t,k\ge2`$ and sufficiently large $`r`$.

## The shadow problem

[Li and Wu](https://arxiv.org/pdf/2612.34910v1#page=4) reduced the problem to maximizing the size of an intersecting family of $`(r+1)`$-sets minus the size of its shadow $`k`$ levels below. For $`t,k\ge2`$ and sufficiently large $`r`$ the only shadow optimizers, up to permutation, are the families meeting the marked set in at most $`I`$ points.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/deep-intersecting-shadows/PROOF.md) compares the gains at two levels of the Boolean lattice when a coordinate is removed. It also settles several finite ranges. For $`t=k=2`$, the shadow optimizer can be taken to be a full star when $`r=3,4`$ and a clique on $`2r+1`$ points for every $`r\ge5`$. The [general finite question of Li and Wu](https://arxiv.org/pdf/2612.34910v1#page=5) remains open.

[Sources and independent readings](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/deep-intersecting-shadows/REVIEW.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3383)

The proof has internal mathematical review. There is no external referee report.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves all numbered theorems and the reduction of Li and Wu. Theorems 1 and 3 classify the optimal families for the shadow problem in their respective ranges. For the chain problem, the proof gives an optimal family.
