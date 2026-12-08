# Erdős problem 723 | checkpoint 24: coverage fiber structure
Erdős dot 4. Preliminary, no order restriction.

Fix a width w per direction and an affine plane of order n. Let g
range over selections of w lines per direction and partition them
by coverage modulo n. From CP11 and CP23, for any reference g₀
in a fiber every other g has g−g₀=Rz for a unique nonzero
balanced signed set z supported on one line.

## Dichotomy

If all nonzero z lie on a common line L, the fiber is a fixed-line
fiber. Let A⊂L consist of points for which all n lines through it
other than L were selected by g₀, and B⊂L of points for which
none of these n lines were selected. A negative change is possible
only on A, and positive only on B; exact width forces the two
counts to agree. Conversely all such switches are allowed, since
in every direction outside that of L those points correspond to
distinct, independently changed line coordinates. The fiber size
is binom(|A|+|B|,|A|). Singletons can simply be set aside.

Otherwise choose z₁,z₂ on different lines. Their difference
must also be collinear (as it is the lift of g₁−g₂). If the
supporting lines intersect in X, the support of the difference
outside X has at most one point from each line; parallel lines
are impossible since each z has at least two nonzeros. Thus
both have exactly two entries and the coefficient at X cancels.
After possibly complementing selections, write z₁=e_P−e_X and
z₂=e_Q−e_X with X,P,Q noncollinear.

Any further z on the same line as one of z₁,z₂ must, by comparing
with the other, have precisely two nonzeros and coefficient −1
at X. If its supporting line is different from both, it must
intersect each at one of the corresponding two support points,
with the same coefficient. If it avoids X it would need +1 at
both P and Q, a contradiction. If it contains X it must again
have coefficient −1 there. Hence every g in the fiber is
h+R e_P for an eligible point P, where h=g₀−R e_X. The eligible
points are not collinear. Any entry −1 in h would force every
eligible P to lie on that line, impossible. Thus h is binary
with width w−1, and the eligible points are exactly the points
not covered by h. The reversed orientation gives the same
description after complementing selections (width n−w−1 for h).

## Quantitative consequence

If h selects k lines per direction, the coverage t over points
has sum n(n+1)k and sum of squares n(n+1)k(k+1), by unique cross
intersections. Therefore the uncovered cardinality is at most
n(n−k)/(k+1) by Cauchy–Schwarz, with equality exactly when
every covered point meets k+1 selected lines (the k=0 case is
the all-star fiber). For k=1, equality means the selected lines
have no triple concurrence and each affine point has either
zero or two selected lines.
The geometric dichotomy itself does not impose any prime-power
condition; additional constraints on eligible points or the
joint reduction of fibers at coprime factors are still needed.

The equality condition is precisely a maximal arc of degree k+1
in the dual projective plane after adjoining the dual point
corresponding to the original line at infinity. The dual lines
through that point then contain k+1 members and all other lines
contain 0 or k+1. Conversely a maximal arc of that degree through
the chosen dual point gives precisely this residual selection.
This links the fiber bound to an existing extremal geometry, not
a new result about maximal arc existence. In particular the known
exclusion for odd Desarguesian planes must not be assumed for all
planes. See [De Clerck et al.](https://cage.ugent.be/geometry/Files/361/J%20Comb%20Theory%20A%202011%20De%20Clerck.pdf).

## The exact maximum size

For 2≤w≤n−2 the maximum fiber size is binom(n,w).
For fixed-line fibers, the counts of all-selected and all-absent
points satisfy |A|≤w and |B|≤n−w. The binomial bound is strict
unless both bounds are equalities, since both counts are positive.
The bound is attained: choose a line L, an arbitrary fixed
w-subset of lines parallel to it, and in the other directions
choose stars (excluding L) at each point of an arbitrary w-subset
of L. The choices of w-subset of L give binom(n,w) selections in
one fiber. These include pairs swapping two points of L, so by
the dichotomy the fiber cannot have a noncollinear star type.
There are n(n+1) binom(n,w) such maximum fixed-line fibers,
since the common support line and its direction's selected
lines are intrinsic to each fiber.

For star-type fibers, the plus and complement bounds are
`n(n−w+1)/w` and `n(w+1)/(n−w)`. Both are at most
binom(n,2), which is at most binom(n,w) in this range.
Equality in the plus bound requires w=2 and a dual hyperoval
through the original infinity point, while equality in the
complement bound requires n−w=2 and the same geometry.
Indeed, in the plus case k=1 and the equality maximal arc has
degree 2. Conversely such a hyperoval supplies a residual h
whose uncovered set has size binom(n,2)>n for n≥4, hence is
noncollinear. The residual and the plus/complement orientation
are intrinsic: at a reference member of a star-type fiber,
two noncollinear star differences determine the unique common
signed seed, and thus h. So the number of additional maximizing
fibers is the number of these hyperovals times
`[w=2]+[n−w=2]`. This is a geometric exceptional case, not an
order constraint. At widths 1 and n−1 the largest fiber is
the all-star fiber or its complement, of size n² (CP23,
for n≥3).
