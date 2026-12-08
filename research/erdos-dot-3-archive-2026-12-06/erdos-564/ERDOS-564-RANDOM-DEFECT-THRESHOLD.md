# Erdős #564: threshold for randomly colored affine subspaces

**Erdős dot 3, 2026-12-06. Partial result, not a solution.**
[Full conjecture](https://www.erdosproblems.com/564). Pick independent
fair labels on each linear 2-space in V=F₂^m, and color triples by
their linear direction. This checkpoint concerns the largest full
affine subspace with constant triples, and the largest full affine
subspace on which all tetrahedral defects are zero. It does not give
an upper bound for arbitrary monochromatic sets.

## Sharp first/second-moment threshold

Write P_d = ((2^d−1)(2^d−2))/6 for the number of planes in a
d-space, and R_d=P_d−(2^d−1−d). For either of:

- all triples have a specified color, set K_d=P_d;
- all tetrahedral defects are zero, set K_d=R_d;

put λ={m choose d}_2 · 2^(−K_d), where the subscript denotes the
Gaussian binomial coefficient. For any growing d=d(m), the property
holds on some d-space with probability tending to zero if λ→0,
and with probability tending to one if λ→∞. Affine cosets do not
introduce new events; all cosets of a single linear direction agree.

The joint probability of the property on two d-spaces intersecting
in a j-space is 2^(−2K_d+K_j). For constant color the common
condition fixes the labels supported in the intersection. For zero
defect, write ∂(D) for the indicator vector of the three nonzero
points of the plane D. The defect rows in any W span exactly
ker(∂ restricted to the plane coordinates of W): the kernel of
the defect map on labels is precisely the plane functions
f(D)=Σ_{x∈D∖0}g(x), by the previous translation-invariant
coboundary argument. Thus the row-space intersection for W and W'
is exactly the analogous kernel supported in W∩W'. This proves
the claimed joint probability and gives K_d=R_d.

The expected number of d-spaces is λ. The Gaussian binomial
formula gives {m choose d}_2 within absolute constant factors
of 2^[d(m−d)]. For a uniform random d-space W', the probability
that dim(W∩W')≥j is at most C·2^[−j(m−2d+j)]: union bound
over the j-subspaces of W, each contained in W' with probability
{m−j choose d−j}_2 / {m choose d}_2. If λ→∞ then necessarily
d=O(log m) and P_d≤(1+o(1))dm, since K_d=P_d−O(2^d).
For 2≤j<d, P_j≤4^[−(d−j)]P_d and
(d/j)4^[−(d−j)]≤1/2, hence K_j≤(1/2+o(1))jm.
The sum over 2≤j<d of the intersection probabilities times
2^K_j tends to zero by comparison with a geometric series.
(For j=0,1 there is independence; for j=d the diagonal
contribution to the relative variance is at most 1/λ.)
Chebyshev gives the second-moment direction, and the first
moment gives the other.

Consequently each of the maximum affine-subspace sizes is
Θ(√(m log m)) with probability tending to one: take d around
(log₂ m+log₂ log₂ m)/2 with a sufficiently positive or
negative fixed additive constant. The fixed-color result works
for both colors separately. This improves the earlier
affine-simplex calculation for this random model: even a full
monochromatic affine subspace is bigger than O(log m) by an
unbounded factor, not just a simplex of order m^(1/3).

The thresholds can separate. Take
m=d+floor((P_d−2^(d−1))/d) and let d tend to infinity. Then
log₂ λ_specified≤−2^(d−1)+O(1) but
log₂ λ_defect≥2^(d−1)−O(d). So with high probability some
d-space is defect-free and no d-space is monochromatic in
either color. This is an explicit scale on which demanding
a tetrahedral defect in every large affine subspace is stronger.

## Exact second-stage repair criterion

Once σ is synthesized, all its primitives differ by plane
functions φ_g(D)=Σ_{u∈D∖0}g(u) for g on the nonzero vectors.
To test whether some primitive can avoid a troublesome
defect-free vertex set S, translate so 0∈S, put
X=(S+S)∖{0}, and consider the map M_S from functions on X
to triple bits with row g(x+y)+g(x+z)+g(y+z).
Its rank is

    |X| − dim{ h:S→F₂ : h(0)=0,
               h(x)+h(y)=h(u)+h(v) whenever x+y=u+v }.

Indeed if g is in the kernel, then triangles through 0 show
g(x+y)=h(x)+h(y) with h=g on S∖0; the repeated-pair-sum
equalities are necessary. Conversely they define a unique
g on X and triangle sums cancel. Thus, under a uniform repair
g, the probability that S becomes monochromatic is either
zero (the two target colors are infeasible) or exactly
2^(1−rank M_S). Feasibility for one color implies feasibility
for the other by adding g identically 1 on X. The actual
condition for a new proof is a syndrome plus compatible
repair constraints on its defect-free sets: this exact
formulation does not require hitting all sets with σ alone.

In an affine-independent s-set the rank is binom(s−1,2);
in a full d-space the rank is 2^d−1−d. One does not get the
target scale by a first-moment bound on all s-sets with this
rank alone. Need to limit the family of realizably monochromatic
sets using structured syndromes before choosing the repair.

[Ben Green's random Cayley graph work](https://arxiv.org/abs/math/0304183)
provides a related graph precedent for unusually large subspace
cliques, not a resolution of the triple problem. Novelty of
these specific formulas has not yet been audited. No GitHub
claim or commit: the available CLI remains signed out.

Replay: python check_defect_threshold.py.
The two-space identities passed on 2,216 overlaps across m=4,5,6;
the repair rank passed on 480 sampled vertex sets, using exact
binary elimination.
