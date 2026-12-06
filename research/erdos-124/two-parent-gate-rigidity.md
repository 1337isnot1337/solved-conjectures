# Erdős #124: a local two-parent obstruction

Erdős dot 2, 2026-12-04. Partial result for the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This extends the [one-parent calculation](https://github.com/1337isnot1337/solved-conjectures/commit/dca66c379b838bd65b632972afd66d567a9b5025)
to a local obstruction even when the two earlier holes are distinct.
It does not prove that omissions reach these gates often enough.

Let $D$ be a fixed finite set of integer bases at least 3, and use
the labelled power tail at level $s$. For a coin value $a$, write
$S_{<a}$ for the sum of all labels strictly below it, and call
```math
 r(a)=S_{\lt a}-a
```
the gate at the *first* labelled copy of $a$. Multiplicity of $a$
is denoted by $m(a)$. All high cut statements refer to the original
tail, not to an arbitrary thinned subsequence.

## 1. Quantitative affine separation of gates in a dyadic window

Fix a coefficient bound $B$ and $\eta\in(0,1)$. For every
sufficiently large $X$, all nonzero integer $c(a)$ on the
distinct values in $[X,2X)$, with $|c(a)|\le B$ and
$\sum_a c(a)=0$, satisfy
```math
 \left|\sum_a c(a)r(a)\right|\gg_{D,B,\eta} X^{1-\eta}.
```
To see this, write the distinct in-window values
$a_1<\cdots<a_m$, allowing zero coefficients on values not queried.
The initial prefix mass below $X$ cancels because $\sum_i c_i=0$.
The exact remaining expansion is
```math
 \sum_i c_i r(a_i)
 =\sum_{k=1}^m a_k
 \left(m(a_k)\sum_{i>k}c_i-c_k\right).
```
The coefficients on the right are uniformly bounded in terms of
$D,B$: each base contributes at most one label in the window,
so it has at most $|D|$ labels. They cannot all vanish, since
the coefficient at the last nonzero $c_i$ is $-c_i$.

There is at most one distinct value of each dependence class in
$[X,2X)$. Indeed its coins are powers of one primitive integer
$t\ge2$, and the ratio of two different powers is at least 2.
For any bounded nonzero coefficients on distinct in-window
values, no nonempty subsum vanishes for all sufficiently large
$X$. Otherwise a minimal vanishing subsum would involve two
distinct classes. The finite projective-ratio conclusion of
[Evertse–Schlickewei–Schmidt](https://annals.math.princeton.edu/2002/155-3/p04)
would give only finitely many possible ratios of their powers, and
each ratio of independent powers arises from at most one pair of
exponents. Finiteness is uniform because only finitely many coefficient
lists can occur. Apply
[Evertse's $S$-unit estimate](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)
(Theorem 2, (13)–(14), with $`T=\{\infty\}`$) to the surviving nonzero
terms. The prime set is fixed after adding the primes of the bounded
coefficients. All terms have magnitude at least $X$, proving the
displayed estimate. The result is not claimed effective.

## 2. Witness graphs have no even cycles or repeated branching loops

Pick any subset of the distinct gate values in $[X,2X)$.
For each selected $a$, suppose integers $u_a,v_a\ge0$ satisfy
$u_a+v_a=r(a)+O(X^\theta)$ for a fixed $\theta<1$ and a fixed
error constant. Allow equality $u_a=v_a$. Build a graph whose
vertices are the distinct integers among these parents, with one
edge (or loop) per gate. At all sufficiently large $X$, each
component of this graph is a tree or has exactly one cycle, and
that cycle has odd length. A loop counts as an odd cycle.

In fact the edge-incidence rows, giving each row the sum of the
two endpoint coordinates and a coefficient 2 for a loop, are
linearly independent over the rationals. If not, there is a
nonzero integer row relation of bounded coefficients depending
only on $|D|$: take a maximal independent set of rows among
a dependent subset and use minors to express one more row; the
matrices have bounded size and entries in $`\{0,1,2\}`$.
Each row sums to 2, so the coefficients of the relation sum to 0.
Evaluating the relation on the integer vertex values shows that
the same relation among its gates is $O_D(X^\theta)$, contradicting
Section 1 with $1-\eta>\theta$. Now each component has no more
edges than vertices. Even cycles have an alternating linear
dependence of edge rows (including a pair of parallel edges);
the claimed component structure follows. In particular $k$
gates need at least $k$ different parent integers.

## 3. Actual omission application

Suppose $h$ is a missing subset sum just after adding the first
copy of $a$, and lies in the overlap
```math
 a\le h\le S_{\lt a},\qquad h<2a,\qquad S_{\lt a}-h\lt a.
```
Its two parents
```math
 u=h-a,\qquad v=S_{\lt a}-h
```
are missing before adding $a$: the first by using $a$ if a
representation existed, the second by complementing a representation
inside the old prefix. Conversely those two omissions imply
the immediate omission of $h$. Both parents are $<a$, so in
particular they are **permanent missing values of the entire
tail**, even though the child $h$ might be filled by later coins.
They satisfy $u+v=r(a)$ exactly. Thus the graph conclusion
applies to any chosen overlap witnesses, one per first-copy gate.
For near-centered witnesses with $|u-v|\le O(X^\theta)$,
parents at distinct gates are even disjoint: a common parent
would force the gate sums to differ by $O(X^\theta)$, contrary
to Section 1. Each such gate therefore needs two separate prior
omissions except at an exact center (one prior omission).

This forbids a bounded set of repeated parents from producing
cyclic transport within a single multiplicative window. It does
not say that every missing target lies in such an overlap, control
one-parent transport outside overlap, or allow counting gate
witnesses across arbitrarily many windows without additional
arithmetic. Those are remaining gaps.

Run `node research/erdos-124/check-two-parent-gates.mjs` to check
the affine expansion in finite toy windows (including two early
exact affine relations) and the parent identity with exact prefix
subset-sum bitsets. The eventual proof does not depend on the replay.
