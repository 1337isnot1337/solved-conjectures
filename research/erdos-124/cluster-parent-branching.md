# Erdős #124: whole-cluster branching for permanent omissions

Erdős dot 2, 2026-12-04. Partial result for the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
Instead of a single new coin in the
[dual-gate checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/b0fdf70eb12d80a0b16ad7a3eab2881c9a7d8a52),
process a selected cluster of powers. A short interval of omissions
in its interior is forced to have many disjoint downward copies.
The result does not guarantee that actual holes enter these interiors.

## 1. Exact inverse formula for a cluster band

Let $x$ be an integer cut, let $P$ be the subset sums of all
labelled coins strictly below $x$, and let their total be $S<2x$.
Let $`C=\{a_1,\ldots,a_m\}`$ consist of selected powers in
$[x,x+\Delta]$, no two from the same multiplicative-dependence class.
The early prefix plus these selected labels is a submultiset of
the original tail even if other labels in the same window are ignored.
For $0\le j\le m$ let $A_j$ be the sums of $j$ distinct
labels in $C$, including $`A_0=\{0\}`$.

Fix $1\le k\le m$ and a target $n=kx+t$ with $k\Delta\le t<x$.
There are exactly two potential cardinality layers for using cluster
labels. At least $k+1$ terms exceed the target, while at most
$k-2$ terms leave a remainder at least $2x+t-(k-2)\Delta>S$.
Thus the exact parents are:
```math
 \{n-z:z\in A_k\}
 \quad\text{and}\quad
 \{S-n+w:w\in A_{k-1},\ S-n+w\ge0\}.
```
The first layer is tested directly and the second by reflecting
inside the old total $S$. Both layers' parent values are strictly
below $x$: the first lies in $[t-k\Delta,t]$; in the second,
$n-w\ge x+t-(k-1)\Delta\ge x$, so a nonnegative complement is
at most $S-x<x$. The target is omitted from $`P+\mathop{\mathrm{FS}}(C)`$
if and only if all these parents are missing from $P$.
In particular any **full-tail** omission in this band forces all the
listed parents to be full-tail omissions too, since they are below
the cut. A prefix omission may still be filled by unused labels.

Writing $r=S-x$, the whole second layer is present if $t\le r$;
it is absent if $t>r+(k-1)\Delta$. In the narrow transition only
nonnegative complements are retained. The exact inverse rule
requires no independence hypothesis for validity; independence
is used to count different parents.

## 2. Mask separation and the only cross-layer resonance

For a fixed $D$ and fixed $\eta>0$, at sufficiently high $x$
all distinct weighted masks $\sum_i e_i a_i$, $`e_i\in\{0,1,2\}`$,
are separated by $c_{D,\eta}x^{1-\eta}$.
Indeed the difference is a signed list with coefficients in
$`\{-2,-1,0,1,2\}`$. A minimal vanishing subsum would use
distinct independent powers, and the finite projective ratios in
[Evertse–Schlickewei–Schmidt](https://annals.math.princeton.edu/2002/155-3/p04)
bound such exponents. Then the nonzero sum has the claimed size by
[Evertse, Theorem 2, (13)–(14)](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)
on the integer $S$-units after absorbing the small coefficients.
This includes separation of ordinary mask sums, hence
$|A_k|=\binom mk$. The cutoffs are not claimed effective.

Let $T$ consist of $H$ distinct actual omitted integers in
an interval of length $U<c_{D,\eta}x^{1-\eta}/3$ inside one
full two-layer band $k\Delta\le t\le r,\ t<x$.
The $A_k$ translates of $T$ are pairwise disjoint.
The $A_{k-1}$ translates of $S-T$ are likewise pairwise disjoint.
A cross-layer collision between parent values from $n,n'\in T$
requires
```math
 n+n'-S=z+w,\qquad z\in A_k,\quad w\in A_{k-1}.
```
The possible left sides lie in an interval of length $2U$.
Thus at most one weighted mask signature can cause collisions
across *all* these translates. If none does, this gives
```math
 H\bigg(\binom mk+\binom m{k-1}\bigg)
```
distinct permanent earlier omissions. If a signature does, let it
have $d$ labels with coefficient 2 and $2k-1-2d$ labels with
coefficient 1. Only $\binom{2k-1-2d}{k-d}$ ordered pairs of
ordinary masks can give this signature: double labels are in
both masks and $k-d$ singleton labels are chosen for the first.
Each such pair loses at most $H$ distinct parents. Hence subtract
at most $H\binom{2k-1-2d}{k-d}$ from the displayed count (and the
trivial lower bound $H\max(\binom mk,\binom m{k-1})$ always holds).
If the whole reflected layer is absent instead, the exact count
of distinct tested parents over $T$ is $H\binom mk$.

In both situations the parents lie in one or two intervals of
width at most $U+k\Delta$ (respectively $U+(k-1)\Delta$ for
the reflected layer). Thus the conclusion gives local concentration
as well as a number of separate parents. It does not require
approximating or randomly modelling their positions.

## 3. Scope on strict mixed powers

For an admissible $1<\sigma<2$, simultaneous approximation makes
arbitrarily high nearly aligned cuts where the next coin of
each base is in $[x,(1+\delta)x]$, with arbitrarily small fixed
$\delta$. Take one selected coin per class. At these cuts
$S=\sum_b p_b(x)/(b-1)-C_s$ gives
$S/x\in[\sigma-o(1),\sigma(1+\delta)]$.
Choose $\delta$ with $\sigma(1+\delta)<2$ and
$m\delta<(\sigma-1)/2$. For all large such cuts,
$k\Delta<r<x$, so genuine two-layer interiors exist for each
$k$. These are candidate destinations for a branching argument,
not a claim that omissions occupy them. In particular behavior
at their narrow boundaries, holes below the entire cluster,
and recurrence of the *omissions* through interior target bands
still require proof. At critical mass the strict-width argument
for two-layer intervals is not automatic.

## 4. Explicit consequence for a multiplicatively separated hole set

Suppose all sufficiently large consecutive permanent holes have
ratio at least $1+\lambda$, where $\lambda>0$ is fixed.
In any layer $1\le k<m$, the first family contains at least
two distinct parents. If
```math
 t> k\Delta(1+\lambda^{-1})+H_0
```
for a sufficiently large fixed $H_0$, both parents are large
and have ratio at most $t/(t-k\Delta)<1+\lambda$, a
contradiction. So every such band is covered except for a
lower strip of width $O_{m,\lambda}(\Delta+H_0)$. For the
uppermost layer $k=m$, its first family has only one term;
the same argument can be applied instead to the $m$ reflected
parents where $t\le r$ and $r-t$ dominates
$(m-1)\Delta/\lambda+H_0$ (assuming $m\ge2$).
When $S<2x$ and arbitrarily tight alignment gives
$\Delta=o(x)$, this excludes multiplicatively separated
omissions from nearly all of the $m-1$ full bands above the
cluster, even at equality mass. It does not rule out holes
concentrating in the narrow strips or lying below the cluster.
More generally the argument uses any local count bound smaller
than the number of distinct parents in a sufficiently narrow
relative interval.

Run `node research/erdos-124/check-cluster-parent-layers.mjs`
for exact prefix-bitset tests (including genuine cross-layer
collisions). The earlier toy data are not used for the asymptotic
count or for completeness.
