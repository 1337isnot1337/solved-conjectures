# Maximum primitivity index for generalized doubly nonnegative matrices

[Tracking issue #1615](https://github.com/1337isnot1337/solved-conjectures/issues/1615)
· [General bound](general.md) · [Walk theorem](walks.md) · [Finite proof](finite.md) · [Review](REVIEW.md)

**Lean status:** partial. [`GdnPrimitivityWalks.lean`](../../lean/Conjectures/GdnPrimitivityWalks.lean) proves the [walk theorem](walks.md) and the support-class bound with only the standard axioms. The arbitrary-order bound and the finite certificates are not formalized. See the [formalization scope](FORMALIZATION.md).

**Partial result, 12 December 2026 UTC.** For a primitive matrix the
index is the first positive integer $`m`$ such that $`A^m`$ is strictly
positive in every entry. Han, Johnson and Paparella ask for its maximum
and the maximizing supports among entrywise nonnegative diagonalizable
matrices of order $`n`$ with nonnegative real spectrum.

For $`n\ge3`$ the [arbitrary-order bound](general.md) is
```math
\mathrm{MIP}_n\le 2n-2-
\left\lceil\frac{\sqrt{4n-7}-5}{4}\right\rceil .
```
This improves the upper bound of $`2n-3`$ by a term of
order $`\sqrt n`$. The proof works without diagonalizability.

## Counting odd runs of missing walk lengths

An [odd-run bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-primitivity/parity.md) gives a larger saving for large orders. For $`N=n-1`$ and any primitivity index $`\gamma`$ in this class,
```math
                  \gamma\le 2N+301-\sqrt{N+90000}.
```
While only two cycle lengths are available, divide the lengths into intervals as wide as the shorter cycle. The number of attainable lengths increases by at most one from one interval to the next. Many intervals then contain an odd run of missing lengths. Each such run uses one more unit of the allowance from the real spectrum. The [review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-primitivity/parity-review.md) compares the three estimates and states which earlier results the argument uses. This bound also holds without diagonalizability.

## Exact maxima and support conditions

The [computer-assisted proof](finite.md) gives the exact maximum
$`\lfloor3(n-1)/2\rfloor`$ in orders 10 through 15. In increasing
order the values are **13, 15, 16, 18, 19 and 21**. The lower bound
is Newton's. New exclusions use a
[sign-change bound for complementary determinants](variation.md).

[Theorem 1](walks.md) bounds the start of strict positivity of any
entry in terms of a walk, the number of distinct vertices visited and a
cycle it meets. [Theorem 2](walks.md#a-sufficient-condition-on-the-graph)
gives the sharp maximum $`\lfloor3(n-1)/2\rfloor`$ for every $`n\ge3`$
in a class specified solely by the support. Start with all vertices on
cycles of length at most three. Adjoin any vertex completing a directed
cycle with vertices already reached. The upper bound holds if this
process reaches the whole graph. This includes supports with a nested
sequence of cycle covers, one on each prefix in some order.

[An infinite family](boundary.md) shows that the marking hypothesis
does restrict the original class. The exact maximum in all orders and
the classification of maximizers remain open here. The
[real-power question](https://github.com/1337isnot1337/solved-conjectures/issues/1587)
is separate.

## Sources

- [Han, Johnson and Paparella, arXiv v3, Question 4.2 and Lemma 4.3](https://arxiv.org/abs/1407.7059v3)
  and [journal reference](https://doi.org/10.1080/03081087.2016.1223009).
  Their upper bound is $`2n-3`$ for $`n\ge3`$.
- [Tony Newton, 6 December 2026, Theorem 1 and Section 3](https://doi.org/10.5281/zenodo.24883577).
  Newton gives the lower bound for every order, realizes the directed
  triangle chain with positive simple spectrum and reports matching
  upper bounds through nine. His Lemmas 2 and 5 concern loops, rank and distances.
  His Lemma 7 uses parity in the exponential
  zero count for individual entries. The new step here is to count
  gaps for the additive monoid of detours meeting a whole visited set.
  The determinant quotient is essential for the dependence on the size
  of that set.
- [Colbrook, MF-15](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.tex)
  concerns eventual nonnegativity at real exponents.

## Check and scope

From this directory run the following commands using standard Python.

```sh
python3 check_walks.py
python3 -B check_general.py
```

The first script checks all endpoint bounds on 30 triangle-chain supports
and checks 30 singular or repeated-spectrum examples. For the three
boundary instances it evaluates the characteristic polynomial directly
by rational determinants, locates all eigenvalues by opposite signs
and counts the exact primitivity indices. The second script checks
the radius estimates, small graphs and monoid charges. The general
upper bounds are written proofs.

For the finite proof install Python-SAT and use a C++17 compiler
available as `g++`. Run

```sh
python3 -m pip install python-sat==1.9.dev27
python3 -B verify_cover.py
```

This checks each graph exclusion, regenerates proof clauses and
runs a separate checker for a contradiction. See
[reproduction details](finite.md#reproduction) for solver-free replay
of saved clauses. The equality statements use Newton's all-order
lower bound as a literature input.

The arguments and checks were developed by OpenAI Codex for Cinna
Davis's research project. The proofs have had no
independent mathematical review. Only the walk theorem and the support-class bound are formalized in Lean. The
[issue](https://github.com/1337isnot1337/solved-conjectures/issues/1615)
records the bounded prior-work screen and access limitations.
