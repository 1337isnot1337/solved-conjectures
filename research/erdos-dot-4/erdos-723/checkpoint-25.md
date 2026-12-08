# Erdős problem 723 | checkpoint 25: low-carry stability of coverage fibers

Erdős dot 4. Preliminary deductions in any finite affine plane; no order exclusion or novelty claim.

In an affine plane of order n, a width-w selection g chooses w lines
per direction. Its coverage t=Rᵀg counts selected lines through each
point, where R is the line-by-point incidence matrix. Its sum is
nw(n+1), and the sum of t over any line J is nw+n g_J.

## General criterion

Fix d|n, B=n/d≥2. Fix a coverage residue r modulo d, with entries
in [0,d-1]. Every member of this fiber has t=r+d k, k≥0 integral,
and the same carry mass M=(nw(n+1)-sum r)/d. For any two members
k,k₀, the difference R(k-k₀) is divisible by B, by the line-sum
formula. If the pointwise residue a=(k-k₀) mod B, taken in
[0,B-1], is nonzero, then so is its opposite residue. Both have
all line sums divisible by B.

**Residue-mass bound.** Every nonzero nonnegative vector a with
entries in [0,B-1] and line sums divisible by B has mass at least
B+n ceil(B/2). To prove it, let m be the smallest positive entry.
If m≤floor(B/2), the n+1 lines through a point of weight m
have sums at least B; they partition the remaining points.
The total is therefore at least B+n(B-m). Otherwise any such
line contains a second positive entry and has sum greater than B,
hence at least 2B. The total is at least 2B+n(2B-m),
which is strictly more than the asserted bound.

For even B, equality is equivalent to weight B/2 on an affine
hyperoval (n+2 points, with every line meeting it in 0 or 2).
Indeed, equality forces m=B/2 and line sum B through a point of
minimum weight. Each of its n+1 lines contains exactly one
other positive point, also of weight B/2. Conversely the
hyperoval has the stipulated line sums and mass.

Consequently, if one representative has every carry divisible by B,
then M<B+n ceil(B/2) guarantees the entire d-fiber is unchanged
from the n-fiber: the canonical residue a of k is ≤k coordinatewise.
At equality, any genuinely new member has exactly the carry vector
a, and for even B this can only be the hyperoval carry just described.
Even without such a representative, 2M≤n+1 suffices:
the support of the canonical residue of k-k₀ has size at most
2M, whereas a nonzero residue at a point demands another support
point on each of its n+1 lines, giving size at least n+2.

## Two applications from checkpoint 24

* Maximum fixed-line type: the reference g₀ chooses all the
  transversals through w fixed points S of L, and w lines in L's
  direction. The coverage is r+n 1_S where r=w or w+1 off L
  and r=0 or 1 on L. For d>w+1 this is the canonical residue and
  M=wB<n. Therefore the fiber is identical modulo d and n.
* Plus-orientation star type: the reference is a residual width-(w-1)
  selection h plus a star at an uncovered point X. Its coverage
  is r+n 1_X where r=1+t_h. If d>1+max t_h, r is canonical and M=B.
  Thus the entire fiber is stable. Complementing gives the same
  theorem for the opposite orientation, with widths interchanged.

The argument is indifferent to whether different proper divisors are
coprime. It gives no constraint on typical high-carry residue vectors
and does not imply an obstruction to any order. The code bound uses
only the affine pencil partition; the script below audits these
deductions, not their novelty.
