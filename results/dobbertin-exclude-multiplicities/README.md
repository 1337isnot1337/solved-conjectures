# Mihaila–Thornburgh’s APN power exclude-multiplicity problem

[All powers](ALL-POWERS.md) · [Dobbertin asymptotic](PROOF.md) · [Dobbertin in every dimension](FINITE.md) · [Audit](AUDIT.md) · [Power checks](check-power.py) · [Dobbertin checks](check.py) · [Issue 1722](https://github.com/1337isnot1337/solved-conjectures/issues/1722)

**Answer to both alternatives of [Open Problem 8.1](https://arxiv.org/pdf/2509.02280#page=27).** Every binary almost perfect nonlinear power function in dimension at least three has a maximal Sidon graph. Every point outside it is a sum of three distinct graph points. The number of unordered representations is the exclude multiplicity.

For a power function on $`N=2^n`$ elements, the multiplicity at every point off the graph with **nonzero first coordinate** is at least $`N/88-1/3`$. On the vertical axis this same estimate holds except possibly at nonzero cubes in even dimension, where we prove positivity. Any distinct APN map differs from the power function in at least

```math
 \max\left\{2,\left\lceil N/88+2/3\right\rceil\right\}
```

positions. The [two-square argument](ALL-POWERS.md) uses three Walsh sums related by multiplication and squaring. It does not assume the known families exhaust the APN powers.

### An exact count on the vertical axis

For every Dobbertin power in even dimension $`n`$, put $`G=(-1)^{n/2+1}2^{n/2}`$. At $`(0,b)`$ with $`b\ne0`$ the multiplicity is $`(2^n-2+2G)/6`$ on cubes and $`(2^n-2-G)/6`$ on noncubes. A [twisted moment criterion](MOMENT.md) and its [evaluation](TRANSFER.md) complete the vertical equality for the six classical APN power families. [Kaleyski's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1906) for arbitrary even-dimensional APN powers remains open here. This [supplement](AXIS-AUDIT.md) is a written proof with author checks only.

## A sharp leading term for Dobbertin

For this family even the least represented point has asymptotically as many representations as the average.

Let $`q=2^m`$ for any positive integer $`m`$, $`Q=q^5`$, and $`E=\mathbb F_Q`$. The Dobbertin graph is
```math
 S=\{(x,F(x)):x\in E\},\qquad
 F(x)=x^{q^4+q^3+q^2+q-1}.
```
Write $`e_{\min}`$ for its minimum outside the graph. Then
```math
 \max\left\{1,\frac{q-2-2\sqrt q}{6}\right\}\le e_{\min},
 \qquad
 e_{\min}=\frac{Q}{6}+O(Q^{9/10}).
```
The coefficient is best possible. [Dobbertin’s APN theorem](https://doi.org/10.1007/978-3-642-56755-1_11) says that $`F(x+h)+F(x)=c`$ has at most two solutions for each $`h\ne0`$ and every $`c`$. Equivalently, no four distinct graph points sum to zero. Thus every distinct triple sums outside the graph and the mean multiplicity is exactly $`(Q-2)/6`$.

The two arguments serve different purposes. The [asymptotic proof](PROOF.md) constructs a six-dimensional family over $`\mathbb F_q`$ with a controlled number of parameters per triple. A smooth point on a boundary selects a component to which Lang–Weil applies. The [effective proof](FINITE.md) uses [Kölsch’s Walsh formulas](https://arxiv.org/abs/2611.18907), a sixth moment inequality, five conjugate targets and the restriction of the power map to the subfield. It also gives more than $`Q/42`$ triples whenever $`p=(a,b)`$, $`a\ne0`$ and $`b/F(a)\notin\mathbb F_q`$.

## Consequences

The graph is a maximal binary Sidon set, since adjoining any outside point creates a zero-sum quadruple. Moreover any different almost perfect nonlinear (APN) map on the same space disagrees with $`F`$ at at least $`1+e_{\min}`$ inputs, by [Mihaila–Thornburgh, Lemma 3.1](https://arxiv.org/pdf/2509.02280#page=7). Indeed take a new graph point at one changed input. Its old representing triples avoid that input and are pairwise disjoint by the Sidon property. Each requires a further changed input. In particular the asymptotic distance lower bound is $`Q/6-O(Q^{9/10})`$.

This supplies the missing family for the following consequence. For **each of the six families in [Mihaila–Thornburgh, Table 2](https://arxiv.org/pdf/2509.02280#page=5)**, on a field of size $`Q`$ the minimum is $`Q/6+O(Q^{9/10})`$. In odd dimension their Theorem 4.1 and Table 3 give $`(Q-2)/6`$ for Gold, Kasami, Welch and Niho. In even dimension their Theorem 4.19 and the discussion following it give $`Q/6+O(\sqrt Q)`$ for Gold and Kasami. Their Theorem 6.3 with the Kloosterman bound gives the same estimate for the inverse family in odd dimension. The mean gives the matching upper bound. The result passes to graphs related by affine permutations of the ambient binary space, since summing three translates retains one copy of the translation.

The [all-power theorem](ALL-POWERS.md) covers hypothetical further families too. It does not give exact multiplicities for all powers or settle the [single-change problem for arbitrary APN maps](https://github.com/1337isnot1337/solved-conjectures/issues/1613).

**Credit and verification.** Written argument by OpenAI Codex in Cinna Davis’s project, 12 December 2026. [Jung](https://doi.org/10.5281/zenodo.24987657) previously computed the extrema in dimensions 5 through 25 in steps of five. The present result is uniform in the dimension. Author checks only, with no independent review. **Lean status:** partial. [`DobbertinExcludeMultiplicities.lean`](../../lean/Conjectures/DobbertinExcludeMultiplicities.lean) proves the [all-powers theorem](ALL-POWERS.md), including the distance bound, using only the standard axioms. The Dobbertin asymptotic is not formalized. See the [formalization scope](FORMALIZATION.md). The two elementary scripts check calculations and witnesses. The proofs do not depend on computation.
