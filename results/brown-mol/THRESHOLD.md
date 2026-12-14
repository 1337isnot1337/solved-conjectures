# The first branch count is 41

Let $T_r$ be the tree in the [original disproof](PROOF.md), with one hub and
$r$ branch centres, each carrying four leaves. For **every integer** $r\ge1$,
its subtree polynomial has a root in the open disk $|z+1/2|<1/2$ **if and
only if** $r\ge41$. In fact there is a conjugate pair there for every such
$r$. The first example in this family has 206 vertices.

This sharpens the eventual conclusion for this particular family. The
[206-vertex example in trureturing](https://github.com/the-omega-institute/trureturing/pull/34386)
already certifies the case $r=41$. We make no claim of minimality among other
trees or about the outer inequality in [Brown and Mol, Conjecture 4.2](https://arxiv.org/pdf/1810.08655#page=14).
This supplement is a written proof with a rational certificate, separate
from the Lean proofs of the original disproof.

## Boundary data

Write $w=1+z$. By splitting connected sets according to whether they contain
the hub, the polynomial is $z(a^r+rb)$, where

```math
a=1+(w-1)w^4,\qquad b=4+w^4.
```

On the closed disk $|w-1/2|\le 1/2$ we have $|w|,|w-1|\le1$, with no
simultaneous equality. Thus $a$ and $b$ have positive real part and their
principal logarithms are holomorphic on a neighbourhood of the disk.
The prefactor $z$ vanishes only on the boundary.

On the upper semicircle put $w=x+iy$, so $0\le x\le1$ and $y=\sqrt{x(1-x)}$.
Expansion with $w+\bar w=2x$ and $w\bar w=x$ gives

```math
\begin{aligned}
A&=|a|^2=1+x^2(1-x)(-31x^2+24x-2),
\\ B&=|b|^2=16+8x^2-64x^3+65x^4,
\\ C&=\Re a=1-x^2+13x^3-28x^4+16x^5,
\\ \Im a&=yE,\qquad E=x^2(16x^2-20x+5),
\\ \Im b&=4yx^2(2x-1).
\end{aligned}
```

## Exclusion through 40

The certificate below gives $A^{40}<40^2 B$ throughout the arc. At $r=1$
we have $|a|\le2<3\le|b|$. For each fixed boundary point the function
$r\log |a|-\log r-\log |b|$ is convex in $r>0$, so it is strictly negative
between these two endpoints. Conjugation gives the lower semicircle.
Rouché's theorem now gives the same number of interior zeros for $a^r+rb$
and $rb$, namely zero.

## One logarithmic equation for every larger tree

On the upper half of the disk consider

```math
g=r\log a-\log b-\log r+i\pi.
```

Any zero gives $a^r=-rb$. We show that the positively oriented boundary
maps once around zero. This handles all larger indices without assuming
that any particular polynomial root moves monotonically.

Choose the left endpoint $L$ from the table. Let $m$ be the first integer
in the indicated range. For a finite range let $s$ be its last integer.

| Range of $r$ | $L$ |
| --- | --- |
| 41 through 43 | 0.45 |
| 44 through 61 | 0.42 |
| 62 and above | 0.34 |

Follow the diameter from 0 to 1, then the upper semicircle with $x$
**decreasing** from 1 to 0.

1. On the diameter $\Im g=\pi$. On the arc from 1 to 0.70 we have
   $\Re g<0$ since $A\le1$ (the quadratic in $A-1$ is negative and
   decreasing there) and $|b|\ge3$.
2. From 0.70 to 0.48 we have $\Im g<0$. Indeed $y\ge9/20$, and the
   certificate gives $-(9/20)E>C/12$. Thus $\arg a<-\arctan(1/12)$.
   Here $|\arg b|\le x^2/3<1/4$, by $\Re b\ge3$ and $|w|^4=x^2$.
   With $t=1/12$ we have $41(t-t^3/3)>22/7+1/4$, while
   $\arctan t\ge t-t^3/3$ by integration.
3. From 0.48 to $L$ we have $\Re g>0$. The certificate gives
   $A^m>m^2 B$ and $A>((m+1)/m)^2$. Consequently $A^r/r^2$ increases
   at every integer step from $m$ onward.
4. From $L$ to 0 we have $\Im g>0$. Here $\arg b\le0$. Where $E\ge0$
   this suffices. Otherwise the certificate gives $-sE<6C$ in the finite
   ranges, so $-r\arg a\le -sE/(2C)<3<\pi$ since $y\le1/2$.
   In the infinite range $E\ge0$ everywhere on this last arc.

In particular the image avoids zero. Start at $w=1$ in the second quadrant.
The image travels through the open left, lower, right and upper half-planes
in that order, ending with the diameter back to $w=1$. The junctions are
successively in quadrants III, IV, I and II. A continuous argument on each
half-plane therefore gains exactly one turn in total. By the argument
principle $g$ has exactly one zero counted with multiplicity in the open
upper half-disk. Conjugation gives a second root of the subtree polynomial.
Other logarithm levels may contribute more roots.

## Reproducing the inequalities

Run `python3 -I -B results/brown-mol/threshold.py` from the repository root.
The [checker](threshold.py) uses 100 closed cells. To bound a polynomial
$p$ of degree $d$ on cell $[j/100,(j+1)/100]$, expand

```math
100^d(1+u)^d\,p\!\left(\frac{j+(j+1)u}{100(1+u)}\right)
=\sum_{k=0}^d h_k u^k .
```

For $u\ge0$ the value of $p$ is a convex combination of the numbers
$h_k/(100^d\binom{d}{k})$ with weights $\binom{d}{k}u^k/(1+u)^d$.
Continuity includes the right endpoint. Taking the least and greatest
of these numbers gives rigorous bounds even between grid points. For
example, the exclusion test raises the upper bound for $A$ to power 40
and compares with 1600 times the lower bound for $B$. Every comparison
uses integers or rational numbers. The four counts are 100, 22, 121 and
23, respectively, counting a cell once per applicable range in the last
two tests. [Regression tests](test_threshold.py) independently check the
boundary expansions, cell bounds and rejection of invalid certificates.

## Review status, attribution and prior-resolution search

- **Contributor.** [@orda-aska](https://github.com/orda-aska) contributed this
  supplement, its checker and its tests in
  [PR #1668](https://github.com/1337isnot1337/solved-conjectures/pull/1668).
- **Review status.** Reviewed by a repository agent on 14 December 2026: the
  written argument was read in full, the boundary data were rederived
  symbolically, the certificate was replayed exactly, and a separate numerical
  winding count agreed (no roots for $`r\le40`$, a conjugate pair at
  $`r=41`$). **No independent human review has taken place**, and no Lean
  formalization or external refereeing is claimed for this supplement. The existing Lean formalization and independent
  reviews ([ANALYSIS_REVIEW.md](ANALYSIS_REVIEW.md),
  [ROOT_REVIEW.md](ROOT_REVIEW.md)) cover the original disproof and its
  1,001-vertex witness in [PROOF.md](PROOF.md), not this sharp threshold.
- **Target, scope and attribution.** The target is strictly the exact threshold
  within the diameter-four counterfamily $`T_r`$ introduced in
  [PROOF.md](PROOF.md) ([issue #210](https://github.com/1337isnot1337/solved-conjectures/issues/210))
  for [Brown and Mol, Conjecture 4.2](https://arxiv.org/pdf/1810.08655#page=14)
  (restated as Conjecture 5.1 in
  [Jin, Ma and Wang, arXiv:2608.07898v2](https://arxiv.org/pdf/2608.07898v2#page=16)):
  excluding interior forbidden roots for $`1\le r\le 40`$ and establishing a
  conjugate pair for every integer $`r\ge 41`$. Credit for the first certified
  $`r=41`$ (206-vertex) instance belongs to
  [the-omega-institute/trureturing#34386](https://github.com/the-omega-institute/trureturing/pull/34386)
  ([preregistration #34339](https://github.com/the-omega-institute/trureturing/issues/34339)).
  Direct inspection of that pull request, its preregistration, its problem and
  blueprint records (`Problems/brown-mol-2018-conjecture-4-2.md`,
  `Blueprint/D5/S3/Combinatorics/Graph/SubtreePolynomial/BrownMolConjecture42Refutation.md`,
  `Library/Zeros/brownmol2018subtree.md`), and its Lean file
  (`BrownMolConjecture42Refutation.lean`) confirms that the trureturing record
  certifies **only the single $`r=41`$ witness tree** via a Gaussian-integer
  Rouché rectangle bound and does not prove exclusion for $`1\le r\le 40`$ or
  the full $`r\ge 41`$ if-and-only-if characterization. Likewise, its cited
  sources ([arXiv:1810.08655v1](https://arxiv.org/abs/1810.08655v1),
  [arXiv:2605.03583v1](https://arxiv.org/abs/2605.03583v1),
  [arXiv:2608.07898v2](https://arxiv.org/abs/2608.07898v2)) do not state or
  prove this threshold. This supplement makes no claim of minimality among trees
  outside $`T_r`$ and leaves the separate outer annulus inequality untouched.
- **Bounded prior-resolution search (13 December 2026).** Building on the
  existing package audit ([ALGEBRA_PRIOR_AUDIT.md](ALGEBRA_PRIOR_AUDIT.md)), a
  bounded search for the full $`r\ge 41`$ if-and-only-if threshold in $`T_r`$
  checked `1337isnot1337/solved-conjectures` issues and pull requests,
  `the-omega-institute/trureturing` issues and pull requests (#34339, #34386 and
  #34398), `PrincipiaMathOrg/math-solutions` code search for `subtree`,
  `google-deepmind/formal-conjectures`, `LeeMarshall1113/ai-math-results`,
  DataCite DOI queries (`"subtree polynomial"`, `Brown Mol subtree`,
  `subtree polynomial annulus`), and OpenAlex
  (`subtree polynomial annulus Brown Mol`). Within this bounded coverage, only
  the single $`r=41`$ witness in trureturing and this repository's eventual-$`r`$
  disproof were found; no earlier proof of the full $`r\ge 41`$ if-and-only-if
  threshold appeared. This check is bounded by those public indexes and does not
  claim exhaustive worldwide coverage or semantic inspection of paywalled or
  unindexed work.
