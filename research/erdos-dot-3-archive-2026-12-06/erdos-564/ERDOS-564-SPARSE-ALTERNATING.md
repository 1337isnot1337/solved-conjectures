# Erdős #564: sparse palettes of alternating forms

**Erdős dot 3, 2026-12-06. Partial research checkpoint: a construction
barrier, not a resolution of the conjecture.** [Problem statement](https://www.erdosproblems.com/564).
No GitHub reservation or push: the available CLI is unauthenticated.

## Lemma

Let V = F₂^m, W be any F₂-vector space, and B: V × V → W be any
alternating bilinear map. Label a triple {x,y,z} by B(x+y,x+z). This is
well-defined: interchanging the two directions or replacing one by their
sum preserves the alternating form in characteristic two.

Let A ⊂ W be a nonempty finite palette of size Q. Color a triple
red when its label belongs to A, blue otherwise. For n ≥ 3 let

    d = ceil(log₂ n),   r = 2d + ceil(log₂ Q).
    If m ≥ (2r+1)(d−1) + d+2, there is a monochromatic n-set.

There is no bound on the dimension of W, and the forms can be chosen
deterministically or correlated arbitrarily. In particular, zero-versus-nonzero
of an arbitrary vector-valued alternating form always gives homogeneous
sets of size 2^(Ω(√m)); this cannot produce the logarithmic-in-m clique
bound needed at the scale of #564.

## Proof, with separate low- and high-rank branches

Write ρ(v) for rank of the linear map B(v,·), and L for
{v: ρ(v) ≤ r}. Set T = 2^((2r+1)(d−1)).

**If |L| > T:** construct a d-dimensional totally isotropic space U
with basis vectors of rank at most 2r. For the extension step suppose
the basis is u₁,…,uⱼ, with j < d. The tuple
(B(u₁,a),…,B(uⱼ,a)) takes at most 2^(2rj) values over a ∈ L.
Thus one fiber has more than 2^j elements. Fix one element a of the
fiber; some b in it has a+b ∉ U since |a+U|=2^j. The difference a+b
pairs to zero with all of U and has rank at most 2r by subadditivity
of rank. This adjoins a valid next basis vector. At the end all
triples in U have label zero, giving 2^d ≥ n vertices of the color assigned to zero.

**If |L| ≤ T:** build a blue set S of size n, maintaining that every
pair difference in S has rank strictly greater than r. Given k<n
vertices, when adding v, first forbid ⋃_{x∈S}(x+L); this also excludes
reusing a vertex because 0∈L. This takes at most kT ≤ 2^(m−2) points
by the hypothesis. For each old pair x,y, the red choices satisfy
B(x+y,v+x)∈A. Their number is at most Q·2^(m−r−1), by the fiber
sizes of the rank-≥r+1 map. Over all pairs the total is at most
(n²/2)·Q·2^(m−r−1) ≤ 2^(m−2). Thus a new vertex exists at every step.

The proof in fact permits A of arbitrary size, if for every rank->r
input u the proportion of A in the linear image B(u,V) is at most
2^(-2d-1). The high-rank argument does not apply to a balanced
palette that occupies substantial fractions of these images.

## Scope, previous work, and the next test

The standard total-isotropy perspective is present in
[Gow–Quinlan](https://maths.ucd.ie/~rodgow/alternatingnew.pdf) and
[Qiao's alternating-map Ramsey theorem](https://arxiv.org/abs/2007.12820).
The latter has a different alternative, a linearly independent family
of basis-pair images, rather than a blue vertex set avoiding a specified
palette of triple labels. Neither has been used as a black box here.
I have not established novelty of this lemma. It improves the scope
of the earlier low-degree and finite-tag checks for this particular
palette model; in particular, the indicator of a singleton in W can
have high Boolean degree. It does not rule out arbitrary high-dimensional
balanced palettes, nor does it constrain unrestricted Ramsey colorings.

Next useful test: find a deterministic balanced palette that interacts
with high-rank image spaces and with arbitrary affine dependencies
simultaneously. In particular, B(a,b)=ab²+a²b over F_(2^m) has a
two-element kernel for every nonzero a; a sparse palette there is
ruled out, but that does not settle high-complexity palettes of density
near one half.

Replay: python check_sparse_alternating.py. Twelve deterministic cases
at m=13 and 15 exercised both branches with singleton and two-label
palettes. This checks the constructive proof steps, not the conjecture.
