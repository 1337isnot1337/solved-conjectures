# Erdős problem 723 | checkpoint 27: the carry bound above the endpoint

Erdős dot 4. Preliminary. This deduction does not exclude any
projective-plane order.

Take an affine plane of order n=dB, d,B≥2. As in checkpoints 25–26,
take a width-w selection g₀ with point coverage t₀=r+n1_S, where
r has values in [0,d−1]. Let s=|S|; the carry mass is M=Bs.

## High-coverage packing inequality

If s<n, then

    s(2n+1−s)/2 ≤ (d−1)(n+1).

In fact every parallel class has a line missing S. Summing t₀ on
such a line gives nw+n(g₀)_J≤n(d−1), so w≤d−1. There are s(n+1)
point-line incidences with S. If m points of S lie on a particular
line, that line contributes an overcount of m−1 to the incidence
count when m>0. This is at most binom(m,2). Each pair of S points
lies on exactly one line, so there are at least
s(n+1)−binom(s,2) distinct lines that meet S. Every point of S has
coverage at least n and therefore has at most one unselected line
through it. Consequently at most s of the lines that meet S are
unselected. Since the selection has w(n+1) lines, we get

    s n − binom(s,2) ≤ w(n+1) ≤ (d−1)(n+1).

The count only uses incidences of pairs of points. It does not
assume a form for the nonlifting carry word.

## Stability for s<n and B≥3

If B≥3 and s≥n/2+1, the left side of the packing inequality is
at least 3n²/8+3n/4 by monotonicity for 0≤s<n. The right side
is at most (n/3−1)(n+1), strictly smaller. In particular no such
reference exists in the interval n/2+1≤s<n. But checkpoint 25
shows any nonlifting collision from the reference requires
Bs≥B+n ceil(B/2), or s≥1+n ceil(B/2)/B≥n/2+1. Thus every
reference with s<n is stable at all cofactors B≥3, not just at
or below the originally proved carry-mass endpoint. In particular
cofactor three cannot attain that endpoint in the line-selection
problem, whether or not the residue code itself attains equality.

## Classification when s≥n (all cofactors)

If s≥n, apply the point-pair count to any n members of S.
It gives w(n+1)≥n(n+1)/2, so w≥n/2. On the other hand every
coverage is either ≤d−1 or ≥n. Therefore, writing E for the
average over all points,

    0 ≤ E[(t₀−(d−1))(t₀−n)]
      = (n+1)w(w+2−d−n)/n + n(d−1).

Here E[t₀]=(n+1)w/n and E[t₀²]=(n+1)w(w+1)/n by counting
incidences and pairs of selected lines from different directions.
The right-hand side is a convex quadratic in w. At w=n/2 it is
at most 1−n/2, obtained by using d≤n/2 (the expression increases
with d there). At w=n−2 it is −n+d+2d/n≤1−n/2. Since n≥4,
both are negative. This excludes the entire interval [n/2,n−2],
so w is n−1 or n.

Width n is trivial. At width n−1 the complement is width one,
with coverage u=n+1−t₀ taking values ≤1 or ≥n−d+2. There is at
most one point with coverage at least n−d+2: two pencils can
share at most one of the n+1 selected lines, whereas
2(n−d+2)>n+2. At least one such point exists because the positive
sum of u equals half the sum of u², which is impossible for
0/1 values only. If its coverage is m, then
m(m−1)=sum u²−sum u=n(n+1). Thus m=n+1 and the complement is
a full star. Its width-one fiber is stable modulo every d≥2
by checkpoint 25 (zero residual selection), and complementing
preserves the stability.

**Conclusion.** Every pure-carry reference t₀=r+n1_S is stable
when B≥3, with no restriction on s. At B=2, a nonlifting collision
from a pure-carry reference still requires n/2+1≤s<n.

## B=2: the largest possible width is also excluded

In fact for any B≥2, if s<n and w=d−1, each point x outside S
has a line through it missing S (at most s lines through it can
meet S). Such a line has coverage sum n(d−1)+n(g₀)_J and every
point on it has coverage at most d−1. Thus t₀(x)=d−1 at each
point outside S. Write a for the number of points of S with
t₀=n+1; all other points of S have t₀=n. Summing t₀ and the
quadratic from the preceding section gives

    (n-d+1)s + a = n(d−1),
    (n-d+2)a     = n(d−1).

(The quadratic vanishes on the two levels d−1 and n.) Hence s=a
and every point of S has coverage n+1; s>0 since d≥2. Summing t₀
on a line now gives the identity
(n−d+2)|J∩S|=n(g₀)_J. For d>2 the ratio n/(n−d+2) is strictly
between one and two, which is impossible on any line meeting S.
For d=2 the equations instead give s=1, the full star.

Thus at B=2 a nonlifting pure-carry collision must have
d+1≤s<2d and w≤d−2. Combining these with the packing bound
gives 3d(d+1)/2≤(d−2)(2d+1), so d²−9d−4≥0 and d≥10.
This is a necessary condition on the half-order collision, not
an order exclusion.

## What this leaves open

The cofactor-two endpoint is still the arc feasibility problem
from checkpoint 26, at equality, with the added packing restrictions above.
The argument gives no bridge from a non-prime-power factorization
to a Boolean selection with a stable reference and a contradictory
nonlifting word. In particular the modular words of checkpoint 22
are not automatically collisions in this star-saturated regime.
