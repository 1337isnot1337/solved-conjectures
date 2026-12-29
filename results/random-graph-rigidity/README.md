# Random graphs are rigid in almost every dimension that their number of edges allows

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3445)

Place the vertices of a graph at generic points of $`\mathbb R^d`$ and make every edge a rigid bar. The graph is *$`d`$-rigid* if the framework cannot be deformed. A $`d`$-rigid graph on $`n\gt d`$ vertices needs at least $`dn-\binom{d+1}2`$ edges. For the random graph $`G(n,p)`$ this means that $`d`$ is at most about $`(1-\sqrt{1-p})n`$.

Krivelevich, Lew and Michaeli conjectured that nothing else matters once the average degree is much larger than $`\log n`$ ([Conjecture 1.11](https://arxiv.org/pdf/2311.14451v2#page=6)).

**The conjecture is true.** If $`\frac{np}{\log n}\to\infty`$ and $`\varepsilon\gt0`$ is fixed, then with probability tending to 1 the graph $`G(n,p)`$ is $`d`$-rigid for all $`d\le(1-\varepsilon)(1-\sqrt{1-p})n`$.

For $`p=\frac12`$ the largest dimension is about $`0.2929n`$. The known lower bound was $`0.21875n`$, and Peled and Peleg [asked for the correct constant](https://arxiv.org/pdf/2412.13127v2#page=14). They had proved the conjecture for $`p=o(n^{-1/2})`$.

## Idea of the proof

1. A random graph with slightly fewer edges already has almost the full rank in the rigidity matroid.
2. A few more random edges are added. Each edge outside the closure increases the rank, and this can happen only a few times. So the closure becomes almost complete.
3. In an almost complete closed graph, almost all vertices form a graph whose complement has small maximum degree. Such graphs are [rigid in high dimension](../bounded-degree-complement-rigidity/README.md), so these vertices form a clique of the closure. The other vertices have enough neighbours to join it.

For constant $`p`$ the first step is a statement on products $`a_i\otimes b_j`$ of generic vectors at random positions. Splitting the vertices into blocks of constant size shows that the rank is at least that of a graph limit. If the closure of a random pattern had extra elements, a limit argument and submodularity would show that the rank is already full. For $`p\to0`$ a different argument shows that the well-connected part of the closure grows step by step until it covers almost all vertices.

**Earlier tensor-rank result.** The dense-case calculation in [Proposition 7](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-graph-rigidity/PROOF.md#L39-L53) also follows from the erasure-capacity results of Henry D. Pfister, Oscar Sprumont and Gilles Zémor ([Corollary 8](https://arxiv.org/pdf/2611.14087#page=18) and [Theorem 15](https://arxiv.org/pdf/2611.14087#page=22)). With rate $`0\lt\kappa\lt1`$ in each factor, the transition for independent random positions is at density $`\kappa^2`$. A nonzero binary minor witnesses a nonzero polynomial minor over the complex numbers. Their paper treats tensor codes. The reduction to symmetric rigidity and the sparse regime are separate steps in the graph theorem.

## Verification

The [proof](PROOF.md) is written and has passed [independent internal reviews](REVIEW.md).

**Lean status:** full. The theorem, its version for global rigidity and the sharpness of the constant are [formalized in Lean](FORMALIZATION.md) without assumptions. The Lean proof does not use the Aldous–Hoover theorem.

The written proof uses the elementary part of the theorem on [complements of bounded-degree graphs](../bounded-degree-complement-rigidity/PROOF.md), and the Aldous–Hoover theorem. A [finite check](check_random.py) tests two identities of the proof and six sample graphs with up to 30 vertices. It does not prove the theorem, which is asymptotic. From the repository root, with Python 3.10 or later, run

```sh
python3 -I -B results/random-graph-rigidity/check_random.py
```
