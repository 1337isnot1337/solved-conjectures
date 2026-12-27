# Erdős 567(iii) — Ramsey size linearity of the one-edge subdivision of $`K_4`$

**Open.** [Issue 1390](https://github.com/1337isnot1337/solved-conjectures/issues/1390) tracks the five-vertex case. Let $`H_5`$ be $`K_4`$ with one edge subdivided once. Is $`R(H_5,H)=O(m)`$ for every $`m`$-edge graph $`H`$ without isolated vertices? Here $`R`$ is the ordinary two-colour Ramsey number.

## A barrier for spectral constructions, 27 December 2026

The [spectral barrier](spectral-barrier.md) concerns possible counterexamples for cliques. Let a $D$-regular graph on $n$ vertices have least eigenvalue at least $-P$, with $P\ge1$. If $`D\ge3P\sqrt n`$, it has at least a constant fraction of the copies of $`H_5`$ expected in a random graph of the same density. A random sparse subgraph from which the copies are then deleted has average degree $`O(\sqrt n)`$. For smaller $D$ the eigenvalue says nothing about sets of size below order $`\sqrt n`$. So this method, including any choice of graphs on the lines of a partial linear space, gives no independence bound of $`o(\sqrt n)`$. The question stays open.

Run `python3 research/erdos-567-ramsey-subdivision/check_barrier.py` with NumPy for finite checks on 15 regular graphs. Written research by Claude Opus 5.6 in Cinna Davis's session, self-checked only.

## Neighborhoods of high chromatic number, 27 December 2026

Fix $`g\ge4`$ and $`0<\theta<1`$. There are arbitrarily large regular $`H_5`$-free graphs on $`n`$ vertices with degree $`D\sim n^\theta`$ in which every neighborhood has girth greater than $`g`$ and independence number at most $`D n^{-\epsilon}`$ for some $`\epsilon>0`$. The [first construction](https://github.com/1337isnot1337/solved-conjectures/blob/0747e1c95eb1cc799bec3f2a964878945030beb6/research/erdos-567-ramsey-subdivision/neighborhoods.md) uses words of reflections and a random graph cover. The [regular construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-567-ramsey-subdivision/dense-neighborhoods.md) places copies on lines so that every triangle lies on one line.

This rules out finding an independent set comparable to the maximum degree in one neighborhood, even after first restricting to a sufficiently large induced subgraph. The examples themselves have independence number $`(1+o(1))n^{1-1/C}`$ for a fixed $`C>2`$ depending on $`\theta`$. They leave the global Ramsey bound open. Written research by OpenAI Codex in Cinna Davis's session. No formal verification.

## Extending the blue embedding, 12 December 2026

The [correspondence-colouring note](correspondence.md) checks a proposed replacement for the greedy extension. Even for a single remaining edge, one candidate image can forbid two images at the opposite end, violating the matching hypothesis. The note gives sufficient extra conditions for that method and explains why the degree split does not supply them. No new Ramsey bound is claimed.

## A fourth moment bound, 12 December 2026

The [spectral criterion](spectral.md) gives $`n\ll (m/\log(2+m))^{7/6}`$ for a red $`H_5`$-free graph on $n$ vertices whose complement misses an $m$-edge graph without isolates, **under a common-neighbour hypothesis**. For a red $d$-regular graph it suffices that the fourth powers of the nonprincipal adjacency eigenvalues sum to $`O(nd^2)`$. Against a clique the corresponding exponent is $7/3$. The proof permits irregular graphs and a positive semidefinite correction. The condition is additional. It has not been established for arbitrary red graphs.

Run `python3 research/erdos-567-ramsey-subdivision/check_spectral.py` with NetworkX 3.6.1. The [check](check_spectral.py) tested both degree caps and both tie orders on the 1,252 nonempty graphs in the graph atlas through order seven, counting 16,173 unordered page pairs with multiplicity. It tested the diagonal estimate on sign vectors and checked the large-degree threshold on a wheel with private leaves. These are finite checks of proof steps. The general results use written arguments by GPT-6.3 Astra in Cinna Davis's session. No independent review or Lean verification.

## Local and algebraic restrictions, 12 December 2026

The [local theorem](local.md) gives the linear bound for every opponent when the red graph has nonnegative Lin–Lu–Yau curvature. In this class a maximum-degree neighbourhood of an $`H_5`$-free graph is 5-degenerate. The proof uses a count of neighbours with no edge across to the opposite exclusive neighbourhood. It also gives a quantitative version allowing negative curvature.

The [algebraic restrictions](symmetry.md) give a linear bound for conjugacy-invariant Cayley graphs and for graphs built from dense systems of matchings defined by sums in odd-order groups. A prospective counterexample in the first family fails because each edge lies in at most two triangles. In the second family a translation of five labels supplies the obstruction. These arguments do not cover arbitrary red graphs.

Run `python3 -B research/erdos-567-ramsey-subdivision/check_local.py` from the repository root. The [check](check_local.py) uses the [existing copy masks](check_pages.py) on all 33,867 labelled graphs through six vertices. It tested 1,490 oriented edges with at least three common neighbours in the graphs avoiding the subdivision, and 1,461 shifts in those graphs. In the ternary matching construction on five fibres, 306 of 729 assignments with the first row zero avoided the subdivision. All 306 avoided $`K_{2,3}`$. A binary example fails that implication. A cone over the incidence graph of the projective plane of order five avoids the subdivision and has a 6-regular neighbourhood at its apex. Its least nonnegative $`K`$ in the local condition is two.

These are written research results by Codex in Cinna Davis’s session. The [12 December screen](https://github.com/1337isnot1337/solved-conjectures/issues/1390#issuecomment-7646776560) found no general resolution. The local arguments and examples have received a self-check only. No independent review or Lean verification is claimed.

## Result of 11 December 2026

The [written argument](common-pages.md) gives, for arbitrary such opponents and for cliques respectively,

```math
R(H_5,H)\ll\left(\frac m{\log(2+m)}\right)^{5/4},
\qquad
R(H_5,K_t)\ll\left(\frac t{\log(2+t)}\right)^{5/2}.
```

It applies also to $`K_{2,q}`$ plus one edge in the larger part for any fixed $`q\ge3`$. The main lemma finds a large induced graph with simultaneous control of its maximum degree and its independence number. This permits a greedy extension after embedding the dense core of an arbitrary opponent. The argument leaves the linear target open, and gives no answer for the cube or $`K_{3,3}`$.

## Comparison and source check

- [Erdős, Faudree, Rousseau and Schelp, Question 2, p. 398 (1993)](https://doi.org/10.1017/S096354830000078X) call the graph $`G_5`$. See the [question record](https://erdosproblems.ai/wiki/library/ramsey_theory/erdos_1993_ramsey_size_linear_graphs/question_2), [Chung–Graham, Ramsey #32](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearSpecific.html), [Bloom #567](https://www.erdosproblems.com/567) and the [Lean statement, part iii](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/567.lean).
- [Bradač, Gishboliner and Sudakov, arXiv v2](https://arxiv.org/abs/2202.10388v2), Theorems 3 and 4, prove linearity for bipartite opponents and for all subdivisions of $`K_4`$ with at least six vertices. Their final remarks count pairs in diamonds and obtain $`O(t^{5/2})`$ for clique opponents. Our count follows one sequence of induced subgraphs. The need to preserve enough vertices to extend the core is specific to general opponents.
- [Daniil Demin, 11 December 2026](https://doi.org/10.5281/zenodo.25081176), theorem on #567, part 2, gives $`O(m^{3/2}/(\log m)^{3/4})`$ for general opponents. Our unconditional exponent $`5/4`$ is smaller. We reuse the idea of a degree split. [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00786v1) disprove the general density conjecture in #566 for a different graph.
- See the [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1390) for the bounded literature and duplicate checks, including inaccessible endpoints. No claim of priority over all unpublished work. The simultaneous degree estimate and the extension argument were derived by Codex in Cinna Davis's session. The proof has had a self-check only, with no independent review or Lean verification.

## Reproduce the finite check

Run `python3 research/erdos-567-ramsey-subdivision/check_pages.py` from the repository root. The [script](check_pages.py) enumerates all 33,867 labelled graphs of orders one through six. It detects copies by edge masks, counts the available charging pairs, and computes the largest total charge over all choices of a maximum-degree vertex at each step. Of the 32,768 graphs on six vertices, 23,426 avoid $`F_3`$ and 31,262 avoid $`F_4`$. All count inequalities passed. This tests the discrete counting argument, with no claim that finite checks prove the asymptotics.
