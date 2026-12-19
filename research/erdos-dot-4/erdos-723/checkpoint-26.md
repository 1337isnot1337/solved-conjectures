# Erdős problem 723 | checkpoint 26: extremal carry obstructions

Erdős dot 4. Preliminary results. No exclusion of a plane order or novelty claim.

Let n=dB, with d,B≥2; use the line selection and carry notation
of checkpoint 25. Suppose one representative has coverage
t₀=r+n1_S with 0≤r<d and consider exactly the boundary carry mass
M=B+n ceil(B/2).

## Cofactors other than two or three

For odd B=2m+1≥5 equality in the residue-mass bound is impossible,
even without the line selections. It would require a minimum positive
entry m and every line through that entry to sum exactly to B.
As 2m>m+1, each such line contains exactly one other positive entry,
equal to m+1. There would be exactly n+2 points in the support. Every
line through a support point needs a second support point, so each such
line then has exactly two. The line between two entries of weight m+1
has sum 2(m+1)=B+1, a contradiction.

For even B, any newly matching selection at equality must have
k=(B/2)1_H for an affine hyperoval H, by checkpoint 25. Here
|S|=n/2+1. Comparing equal second moments of t₀ and t=r+dk gives

    d sum k(B-k) = 2(sum r k - B sum_S r),
    sum_H r - 2 sum_S r = n(n+2)/4.

The second moment is independent of the selection at fixed width,
because each pair of lines from different directions meets once.
The left side of the last equation is at most (d-1)(n+2), which is
strictly below the right side for B≥4. Thus for B≥4 the stability
statement of checkpoint 25 holds at the endpoint as well. For odd B
this excludes equality in the underlying nonnegative residue code;
for even B it excludes equality in the selection problem, not the code.

## Necessary arc geometry at B=2

Write n=2d and s=d+1. If equality produces a new selection with
carry support H, then S is an arc of s points, and every secant of S
is a secant of H. This does not require S to be disjoint from H.

The line-sum relation gives
g_J-(g₀)_J=1_{J secant to H}-|J∩S|. Its left side is in {-1,0,1}.
Thus no line contains three points of S, and any line with two is
a secant of H. Every external line to H meeting S and every secant
of S must be selected by g₀. The only allowable omissions through S
are H-secants that contain exactly one point of S, at most one
omission per point of S since t₀≥n there.

In each direction J, the number of distinct lines meeting S is
s minus the number of S-secants in that direction. With width w
and at most s omissions total, summing the directional deficits
gives (n+1)(s-w)≤binom(s,2)+s. Also w≤d−1: every parallel class
has a line M missing S since s<n, and its coverage-residue sum is
nw+n(g₀)_M≤n(d−1). Combining gives d²−5d−2≥0, hence d≥6.

There must be at least two points of S outside H. In fact, write
a=|S\H|. For x∈H\S, the s joins to S can reduce to at most
d−1=s−2 selected distinct lines only by at least two pair
collisions or omissions (counting these together). Across H\S,
pairs contained in H contribute zero collisions; mixed pairs
contribute at most one and pairs outside H at most two. Thus
collisions contribute at most a(s−1). Each omitted singleton
through S∩H contributes at most one incidence on H\S, and each
through S\H at most two, so omissions contribute at most s+a.
There are s+a points in H\S, requiring 2(s+a) total. Therefore
a(s−2)≥s, proving the assertion.

Conversely, take an arc S of s points with every secant an
H-secant. The reduction at B=2 is exact: a boundary collision exists
for these S,H if and only if there is a width-w binary g₀ obeying
the forced/forbidden line rules and with coverage at least n on S
and at most d−1 outside S. The forbidden lines are H-secants
disjoint from S; the forced lines are as above. The others are free.
To see sufficiency, construct g=g₀+(R1_H)/2−R1_S. It is binary
by the rules, and the added vector sums to zero in each direction
since |H|/2=|S|. Then RᵀR=nI+J proves the new coverage is
t₀+d1_H−n1_S, as required.

The checker searches compatible arcs for a fixed explicitly
constructed hyperoval, not all hyperoval isomorphism classes or
all affine planes. Cofactor three and the large-order cofactor-two
boundary remain open in this approach. These boundary obstructions
only concern coverage collisions, not existence of planes.
