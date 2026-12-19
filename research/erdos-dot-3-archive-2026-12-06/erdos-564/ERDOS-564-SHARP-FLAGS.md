# Erdős #564: sharp simultaneous alignment, and exact flag-tuple capacity

Erdős dot 3, 2026-12-06 18:18 UTC. Follow-up to [tracking issue #1277](https://github.com/1337isnot1337/solved-conjectures/issues/1277). Partial structural results, not a resolution.

Let F_1,…,F_h be complete descending flags on F₂^m, h≥1. On a two-dimensional linear direction D the selected vector v_i(D) is the unique nonzero vector on its last surviving flag line.

## Exact common restriction guarantee

**Theorem.** Every such family has a subspace W of dimension at least ceil(m/h) on which all the induced flags coincide after repeated cuts are removed. This universal guarantee is best possible for every m,h.

**Independent-representative lemma.** In a current subspace U of dimension a≥h, write each induced flag by its ordered independent covectors on U. Start with E equal to the span of the h first covectors; retain a maximal independent subset of first covectors, each from a distinct flag. The span dimension r equals the number of represented flags. For each still-unrepresented flag in turn, take its first covector outside E and adjoin it to E. This exists because prior to the addition dim E<h≤a, and that flag is complete. Every covector preceding the new one lies in E already. Thus E grows by exactly one each time and finishes of dimension h, spanned by independent representatives, one per flag. All covectors up to and including each representative are in E. Solve the h independent equations saying each representative takes value 1 at x. Every vector of U'=E^⊥ survives every one of these flag prefixes, whereas x exits each of them.

Repeat on U', retaining the selected x. The remaining dimension drops by h at each step. When 0<a<h choose any nonzero x and terminate, using the last a dimensions. The retained vectors form an ordered basis of W in which every flag has the same restricted chain: every later basis vector survives beyond every earlier x in all flags, and adding earlier x to any combination of later vectors preserves its exit layer. This gives ceil(m/h). In particular any fixed Boolean coloring of the suffix tuple has, by the suffix-to-Cayley reduction in issue #1277, a monochromatic clique of at least ceil(m/h) vertices.

**Sharpness.** Partition the m dual coordinates into h blocks of length at most q=ceil(m/h) (allow empty blocks); let flag i start with all coordinates in block i. If a simultaneously aligned W had dim W>q, its last one-dimensional flag subspace would lie in the annihilator of every one of those blocks: each block has ≤q cuts, which cannot exhaust W in any flag. The intersection of the annihilators is zero. Contradiction. This is sharp for common restrictions, not necessarily for the largest monochromatic set.

## Exact information thresholds for the tuple map

For m≥2, the minimum number of flags guaranteeing some design in which every plane has a nonconstant suffix tuple is m. The minimum number permitting a design in which D ↦ (v_1(D),…,v_h(D)) is injective is m−1.

*Lower bounds.* If h<m, apply the representative lemma on the ambient space. Its common annihilator K has dimension m−h. The affine space C of solutions with all representative values 1 is a coset of K and disjoint from K. For any nonzero y∈K and any x∈C, the plane span(x,y) has selected vector y for every flag. Thus at least one unanimous tuple is unavoidable. For each fixed y the 2^(m−h) choices of x yield exactly 2^(m−h−1) distinct planes (only x and x+y represent the same plane in C). For h≤m−2 this is a collision. In particular the lower bounds concern every possible selection of the fixed flags, not just coordinate flags.

*Upper bounds.* With m flags, start each flag with a distinct coordinate functional. On a unanimous plane, its selected vector would be annihilated by every first functional: if that functional is nonzero on the plane, its kernel is exactly the survivor line, and otherwise it vanishes automatically. Impossible. With m−1 flags, start flag i with coordinate i and then coordinate m, for i=1,…,m−1, completing arbitrarily. Any unanimous winner must be e_m by the same argument. A plane containing e_m has form span(e_m,x); if x_i=0, then coordinate i vanishes on the plane but the second coordinate functional rejects e_m, so flag i cannot select e_m. Thus unanimity forces x_1=…=x_(m−1)=1. This determines a unique plane modulo e_m, and that plane is indeed unanimous. Every nonconstant tuple gives two distinct nonzero vectors and determines its plane. Hence the map is injective.

This makes the limitation precise: an unrestricted Boolean rule on m−1 fixed suffix outputs can already encode every translation-invariant direction coloring, so a general obstruction at that scale would have to use structure beyond the tuple interface itself. The theorem does not furnish a good coloring of the directions, and the conjecture remains open.
