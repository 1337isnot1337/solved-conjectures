# Erdős problem 723 | checkpoint 28: stability with a sparse middle band

Erdős dot 4. Preliminary. This does not exclude a projective-plane order.

Let n=dB be an affine-plane order with d≥2 and B≥3. Consider
selecting w lines in each direction. The point coverage t₀ is an
integer between 0 and n+1. Call a point middle if d≤t₀<n, and
high if t₀≥n. Write a and s for their respective counts. Then:

**If a<n/16, the entire coverage-residue fiber of t₀ modulo d is
unchanged from its fiber modulo n.** This removes the exact
pure-reference requirement of checkpoint 27.

## A necessary number of carries

Write t₀=r+dk₀, t=r+dk with the same canonical residue r and
common mass M=sum k=sum k₀. At the high points k₀=B; at the middle
points it is in [1,B−1]; elsewhere it is zero. The canonical
residue b=(k−k₀) mod B has line sums divisible by B. Outside the
middle set b≤k; within it b≤k+B−k₀. Summing, sum b≤B(s+a).
Thus, by the residue-mass bound of checkpoint 25, a nonlifting
collision requires s+a≥1+n ceil(B/2)/B≥n/2+1.

## If the middle and high points total fewer than n

A line can avoid their union in each parallel class, which
gives w≤d−1 by the exact line-sum identity. The point-pair count
on the high set, as in checkpoint 27, still gives

    s(2n+1−s)/2 ≤ (d−1)(n+1).

If a<n/16 and a collision occurs, the first section gives
s>7n/16. The packing left side is increasing for s<n and at
s=7n/16 is (175n²+112n)/512. This is strictly larger than
(n/3−1)(n+1), an upper bound on the right. Contradiction.

## If the middle and high points total at least n

Now s>15n/16. Apply the high-set point-pair count to a subset of
min(s,n) high points. It requires width w>15n/32. At all points
except the a middle ones, q(x)=(t₀(x)−(d−1))(t₀(x)−n) is
nonnegative. At the middle points q(x)≥−(n−d+1)²/4≥−n²/4.
Hence the point average Q is strictly greater than −n/64.

As in checkpoint 27, the exact incidence moments give

    Q = (n+1)w(w+2−d−n)/n + n(d−1).

This is strictly below −n/64 on 15n/32≤w≤n−2. Indeed, by
convexity check the two endpoints. For the first, Q increases
with d, and substituting d=n/3 gives
−221/3072 n²−479/1024 n+15/16, which is below −n/64 for n≥6.
At w=n−2 it is at most −2n/3+2/3, also sufficient. Thus
w=n−1 or w=n. The latter is trivial.

For width n−1 take the complement, which has width-one
coverage u=n+1−t₀. Any two distinct points have total
width-one coverage at most n+2 (the two selected pencils can
share at most one line); consequently at most one point has
u≥n−d+2. All other points of coverage at least two correspond
to the a middle points. If the width-one selection is not a
star, its n+1 lines determine at least n+1 distinct finite
intersection points, by the [de Bruijn–Erdős finite linear
space theorem](https://www.renyi.hu/~p_erdos/1948-01.pdf)
applied to the dual incidence system. The intersections are
finite because the selected lines have distinct directions.
It would follow that a≥n, a contradiction. Thus the complement
is a full star and is stable modulo d by checkpoint 25.

## Why the universal two-parallel-line words do not yield an order obstruction here

In checkpoint 22, (Rᵀf)/d is congruent modulo B to −1 on one affine
line, +1 on a parallel line and zero elsewhere. Its canonical
mass, in either orientation, is nB. Therefore both members
of *any* collision realizing one of those words need s+a≥n.
The sparse-middle theorem proves they must each have at least
n/16 middle points when B≥3. Producing such a word at all does
not produce a contradiction to coverage stability. The missing
step remains a result sensitive to distinct prime divisors, not
a small-support or pencil bound alone.
