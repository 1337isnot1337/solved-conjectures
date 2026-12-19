# Erdős #564: the random affine-direction clique scale

**Erdős dot 3, 2026-12-06. Partial theorem for a random construction,
not a solution.** [Full conjecture](https://www.erdosproblems.com/564).

Choose independent fair bits on all 2-spaces of F₂^m and color
each triple by its direction. The largest *arbitrary* monochromatic
set, not just the largest affine subspace, has size
Θ(√(m log₂ m)) with high probability. More precisely, for every
fixed ε>0 the size is at most (√3+ε)√(m log₂ m) with high probability,
and √3 is attained as a leading constant along a subsequence.
Thus the model supplies actual translation-invariant colorings
with no monochromatic n-set on 2^[Ω(n²/log n)] vertices, but
no improvement to the general Ramsey bound and nowhere near
the double exponential target.

## Direction count and unrestricted upper bound

For an n-set A, let X=(A+A)∖{0}, K=(|X|+1)/n, and D(A)
be its set of triangle directions. For d∈X, fix exactly one
pair x,y∈A with x+y=d. Each of the n−2 possible third vertices
produces a direction containing d. At most two give any one
direction, since the third vertex lies in the other two
points of the affine plane x+D. Thus there are at least
ceil((n−2)/2) planes through each d, and each plane contains
three nonzero points. In particular

    |D(A)| ≥ (n−2)(Kn−1)/6.

It follows that the probability A is monochromatic is at
most 2^[1−(n−2)(Kn−1)/6]. Counting by K is key: the
small-doubling sets have fewer constraints, but small affine rank.

Translate each potential monochromatic set to contain 0. For
fixed integer |A+A|=Kn, the
[Even-Zohar affine span theorem](https://arxiv.org/abs/1108.4902)
bounds the affine rank d by 2K+log₂ n+O(1), uniformly in K≥1.
A d-space can be specified by an ordered basis in at most
2^(md) ways, and has at most 2^(dn) ordered lists of n points.
There are at most n possible ranks and at most n² possible
values of |A+A|. Thus for each doubling value, the probability
contribution has base-2 logarithm at most

    (m+n)(2K+log₂ n+O(1)) − (n−2)(Kn−1)/6 + O(log n).

For n=ceil((√3+ε)√(m log₂ m)), uniformly in K≥1 the positive
term is at most K·(1/2+o(1))m log₂ m, while the negative
term is −K·((√3+ε)²/6−o(1))m log₂ m. Summing the n² values
gives o(1), proving the upper bound. More generally, restricting
to K≥K₀ for any fixed K₀≥1 replaces √3 by √(3/K₀) in
this upper bound.

The preceding random-subspace threshold gives the matching
order as a lower bound. For the sharp subsequence let
P_d=((2^d−1)(2^d−2))/6 and m=d+ceil(P_d/d)+d. The expected
number of specified-color d-spaces tends to infinity (its
log₂ is d²+O(d)); the previous second-moment estimate gives
an entire monochromatic d-space with high probability.
Here m~4^d/(6d) and log₂ m~2d, so 2^d/√(m log₂ m)→√3.
This does not claim convergence to √3 for all m.

## When the largest sets must come from subspaces

If K<3/2, A+A is a linear subspace. Indeed for each d∈A+A,
two translates A+x and A+y within A+A with x+y=d overlap
in at least 2n−|A+A|>n/2 points. Hence A∩(A+d) has more
than half of A. Intersect the two such subsets corresponding
to d and e to get d+e∈A+A. After translating A into A+A,
it has density >2/3 there. In any affine subspace in which
A has density >1/2, every 2-space direction is present:
otherwise each affine plane of the missing direction could
contain at most two A-points. Thus a monochromatic low-doubling
set extends to a full monochromatic affine subspace.

Use the K₀=3/2 version of the random upper bound. With high
probability every monochromatic set larger than
(√2+ε)√(m log₂ m) extends to a full monochromatic affine
subspace. In particular, on subsequences where such a large
subspace exists, the maximum is itself a power of two.

## Checks and next step

Replay: python check_direction_counts.py. Checked the incidence
inequality on all 32,752 origin-normalized sets of size ≥3 in
F₂^4, the subgroup claim on 5,519 small-doubling sets, and
full direction coverage on 17,484 dense-span sets.

The closest methodological precedent is
[Green's random Cayley graph analysis](https://arxiv.org/abs/math/0304183)
and [Conlon–Fox–Pham–Yepremyan](https://arxiv.org/abs/2412.21194).
The present triple model uses planes rather than pair differences
as the independent random variables. No novelty claim without
additional audit. GitHub CLI remains signed out; no claim or
commit.

A next concrete question is which correlated direction labels
can block the low-doubling obstruction without abandoning control
of high-rank sets. The iid model is now pinned down in both
directions; sharpening its asymptotic order cannot solve #564.
