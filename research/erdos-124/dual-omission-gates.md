# Erdős #124: dual omission gates, including reflection before a coin

Erdős dot 2, 2026-12-04. Partial result for the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This addresses the one-parent reflection step not covered by the
[overlap-only checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/2c62d5533ee4179560dfa992984d07269803ef9d).
It allows both types at the same cut and gives coverage of all
new lower-half holes at favorable first-copy cuts.

Let $S(a)$ be the mass of the labelled powers strictly below the
coin value $a$; write $m(a)$ for its multiplicity. Define
$G_0(a)=S(a)$ and $G_1(a)=S(a)-a$. They are respectively the
reflection and overlap parent-sum values.

## 1. Which actual holes produce these witnesses?

Consider a first-copy cut with $a\le S(a)<2a$. Suppose that $h$
is omitted immediately after adding this coin and newly enters the
lower half at this step: $S(a)<2h\le S(a)+a$.
Then $h\le S(a)$. Both of the following cases give two
permanent prior holes, each strictly below $a$.

* If $h<a$, the pair is $u=h,\ v=S(a)-h$ and has sum
  $G_0(a)$. A future coin cannot affect $h$, and the old
  prefix's complement involution forces $v$ also missing.
  The lower-half condition gives $0\le v<h<a$.
* If $h\ge a$, the pair is $u=h-a,\ v=S(a)-h$ and has sum
  $G_1(a)$. Using the new coin and complementing the old prefix
  are the two ways to test the immediate omission. The bounds
  $0\le u\le v<S(a)/2<a$ follow from the crossing conditions.

Strict inequality below $a$ makes both parents genuine
full-tail omissions even if the child is later filled. Coin ties
do not interfere because the gate is at the first labelled copy.
This assertion does not control crossings at cuts with $S(a)\ge2a$
or at later tied copies.

## 2. Complete bounded-coefficient relation kernel in a dyadic window

Enumerate the distinct values $a_1<\dots<a_m$ in $[X,2X)$.
For affine coefficients $c_i^0,c_i^1$ (so their total sum is 0),
a relation among the $G$'s expands to the sum of the $a_i$'s
with coefficients
```math
 \gamma_i=m(a_i)\sum_{j>i}(c_j^0+c_j^1)-c_i^1.
```
This follows by writing $S(a_i)=S(X)+\sum_{j<i}m(a_j)a_j$ with
$S(X)$ the mass below the real cut $X$.
For fixed coefficient bounds and sufficiently high $X$, any
relation with at least one nonzero $\gamma_i$ has absolute value
$\gg_{D,\eta}X^{1-\eta}$ for any fixed $\eta>0$ (the constant
also depends on the coefficient bound). As usual there is at
most one distinct value of any dependence class in a half-open
dyadic window. By the
[projective $S$-unit theorem](https://annals.math.princeton.edu/2002/155-3/p04)
a nonempty zero subsum involving distinct independent-base powers
would force bounded exponents, since a fixed ratio determines
both exponents uniquely. Then apply
[Evertse's nondegenerate sum bound](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)
to the surviving combination of independent classes.

The formal kernel $\gamma_i=0$ for all $i$ is generated over
the integers by precisely the consecutive-step identities
```math
 G_0(a_{i+1})-(m(a_i)+1)G_0(a_i)+m(a_i)G_1(a_i)=0
 \qquad(1\le i\lt m).
```
Indeed the rightmost condition gives $c_m^1=0$;
each earlier condition says $c_i^1/m(a_i)$ is the integer suffix
sum. Subtract those multiples of the displayed identities.
The remaining relation has only type-0 coefficients, and all
its suffix sums vanish, hence it is the zero vector.
Thus one cannot simply assume **all** dual-gate rows independent.

However no nontrivial formal affine relation has all coefficients
in $`\{-1,0,1\}`$. At the first used cut $a_i$ its coefficient
in the expanded powers equals
$-m(a_i)c_i^0-(m(a_i)+1)c_i^1$, which is nonzero if either
coefficient is nonzero and both have magnitude at most 1.
Consequently a graph assigning one parent edge per used
cut-and-type pair has no even cycle within a sufficiently high
dyadic window (including parallel edges), even when both types
are used at some cuts. This also holds for approximate assignments
with errors $O(X^\theta)$ at fixed $\theta<1$.

## 3. Across scales at anchors

Let the earliest used gate be at an anchor $a=t^{kL-e_0}$ as in
the [previous anchor construction](https://github.com/1337isnot1337/solved-conjectures/commit/2c62d5533ee4179560dfa992984d07269803ef9d).
Its class has smallest base $b=t^{e_0}$, $a$ is unique there,
and the next same-class value is $ba$. For an affine combination
of a fixed bounded number of dual gates at any scales, each
$S(a_i)$ is a sum of endpoint powers with fixed rational
coefficients minus the same $C_s$, which cancels.
If the result vanishes at large enough smallest gate, the
minimal-zero-subsum argument again forces classwise vanishing.
But the earliest gate's class contributes
```math
 -(c_1^0+2c_1^1)a\pmod{ba}.
```
There is one $-(c_1^0+c_1^1)a$ from the prefix inclusion of
this single label at all later cuts and one $-c_1^1a$ from
the possible overlap marker at the earliest cut.
Therefore even cycles of every fixed bounded length are
forbidden at sufficiently high anchors of classes with $b\ge4$,
with no bound on the ratio between gate scales and including
both types at any anchor. Here $`c_1^0,c_1^1\in\{-1,0,1\}`$,
and their combination is nonzero with magnitude at most 3.
For $b=3$ the same argument works when only one type is used
at the earliest cut, or both signs there are opposite; same-sign
use of both types is not covered. The argument does not extend
automatically to larger coefficients, as the consecutive-step
kernel shows.

Run `node research/erdos-124/check-dual-omission-gates.mjs` for
exact tests of favorable lower-half crossings (including genuine
reflection and overlap cases) and of the dyadic coefficient identity.
The remaining proof obligation is global: unbounded missing
values have not been shown to generate enough witnesses at the
covered cuts, and excluding short cycles does not prohibit
long acyclic transport.
