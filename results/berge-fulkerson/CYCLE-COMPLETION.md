# Berge–Fulkerson: a common-radical test for completing prescribed cycles

**Scope:** a constructive and exact test for a supplied partial flow and vertex-disjoint uncolored cycles. This does not claim a partial flow with those properties always exists. Direct written self-audit only; no independent review, formal verification, or priority claim.

Use the [symplectic formulation](SYMPLECTIC-FLOW.md) in a four-dimensional binary vector space V. Fix a three-dimensional subspace H. In a loopless cubic graph, leave only the edges of a collection of vertex-disjoint cycles uncolored. Every other edge is labeled in H, nonzero, and the incident values sum to zero at each vertex outside the uncolored cycles. At a vertex of an uncolored cycle, its one remaining colored edge supplies a fixed nonzero value l_i in H. Chords, if any, are treated as colored edges.

A completion consists of zero-sum nonzero labels on all edges with all local planes isotropic for one nondegenerate alternating form on V. Such a completion gives a six-matching cover preserving the prescribed partial labels up to a single symplectic identification with the palette. The following test is necessary and sufficient for this **prescribed-flow completion**, not for existence of an arbitrary cover.

## Common radical and cycle tests

Choose a nonzero vector r in H that belongs to every local plane of every vertex outside the uncolored cycles. If there are no such vertices, any nonzero r is allowed. Write b for the unique nonzero alternating form on H with radical span(r): it is the pullback of the unique nonzero alternating form on the two-dimensional quotient H/span(r).

On each cycle in cyclic order write s_0=0 and s_i equal to the sum of the previous attached values. Require the sum of all l_i to be zero, so the prefixes close. Then this cycle must pass at least one of two tests.

* **Inside H:** there is z in H such that z+s_i is never zero and b(z,l_i)=b(s_i,l_i) for every i.
* **Outside H:** there is a linear functional lambda on H satisfying lambda(r)=1 and lambda(l_i)=b(s_i,l_i) for every i.

The whole completion exists exactly when a single choice of r works on every cycle, allowing different cycles to use different tests. There are seven choices of nonzero r, eight possible z, and at most eight functionals on H, so the procedure is polynomial in the supplied graph size.

## Proof of necessity and sufficiency

The restriction of any nondegenerate alternating form B on V to H has rank two and a one-dimensional radical. Indeed a three-dimensional subspace cannot be totally isotropic for a nondegenerate form on four dimensions, while an alternating form has even rank. Its radical therefore selects a nonzero r. An isotropic two-dimensional subspace of H must contain r, so the prescribed exterior planes force the common-radical condition.

The flow recursion around a cycle requires its consecutive edge values to be x+s_i, with one starting vector x. It closes precisely when the attached values sum to zero. The isotropy equation at the corresponding vertex is B(x+s_i,l_i)=0, giving the equations in either test. If x is outside H, every x+s_i is outside H and hence nonzero. Its pairing functional on H must satisfy B(x,r)=1: it cannot vanish because r already pairs trivially with all H and B is nondegenerate. This proves necessity, including the condition that an inside choice avoid every prefix.

Conversely, fix a successful r, take any x_0 outside H, and extend b to V by declaring B(x_0,h) to be a linear functional on H taking value one at r and B(x_0,x_0)=0. This form is nondegenerate: pairing a radical element with r first forces it into H, then pairing with H forces it into span(r), and pairing with x_0 forces it to be zero. For an inside test put x=z. For an outside test any required lambda is B(x,-) on H for some x outside H. In fact it differs from B(x_0,-) by a functional vanishing on r, and the image of b(h,-) for h in H is exactly that two-dimensional annihilator. Choose this h and take x=x_0+h. Thus all cycle choices can be realized using the *same* extension B. The recursion then gives nonzero labels, zero sum, and isotropic local planes everywhere. Vertex-disjointness of the uncolored cycles leaves their choices independent after the common r is fixed.

## A simple structural corollary

Suppose each uncolored cycle is even and all its attached edges carry one constant nonzero value l, which may differ from cycle to cycle. If the exterior planes have a common nonzero r, every cycle passes a test. If l=r, choose any z in H other than zero and r and alternate z,z+r inside H. If l differs from r, choose a functional with lambda(r)=1 and lambda(l)=0 and alternate outside H. The prefixes are zero and l, and b(l,l)=0. The input includes neither four already-packed matchings nor a switch forest.

## Small obstruction certificates

The test also gives a compact explanation of failure. If the exterior local planes have no common nonzero vector, at most three such planes already certify this: retain a new plane only when it strictly lowers the dimension of their intersection in H. Otherwise, for each surviving candidate r select one failing cycle.

If its prefix sum does not close, that sum already certifies failure. If it closes but the outside equations are inconsistent, at most four equations, counting the equation at r, suffice: choose a basis of the coefficient rows in the three-dimensional space and one row inconsistent with it. For the inside equations, the coefficient space has dimension at most two, since b has a radical, so at most three inconsistent rows suffice. If the inside equations are consistent, at most two equations define their entire affine solution set, and at most eight prefix occurrences can witness that every element of that set is forbidden. The prefix values are computed from the given labels, not guessed. This gives small linear certificates without claiming a similarly small obstruction to unrestricted Berge–Fulkerson.

A supplemental exact comparison on 1,024 generated prescribed-label cycle systems agreed with exhaustive testing of all nondegenerate binary forms and all starting labels on each cycle (166 of the instances admitted a completion). This checks the local test implementation and is not independent proof review.

## Rigidity of the labels on a perfect matching

In a non-3-edge-colorable cubic graph with a six-matching cover, the palette labels on **every** perfect matching span dimension at least three in the four-dimensional binary quotient. Here the perfect matching can be different from all six matchings of the cover.

Indeed, suppose all labels on a perfect matching M lie in a two-dimensional subspace U; enlarge a one-dimensional span to any two-space if necessary. Use the nondegenerate alternating form supplied by the cover. Each cycle of the complementary 2-factor has its labels in one affine coset x+U because the step differences are the labels on M.

If U is isotropic, it equals its orthogonal complement. On a cycle whose coset is outside U, the functional B(x,-) on U is nonzero, and all attached nonzero labels must lie in its one-dimensional kernel by isotropy. They are therefore constant, and the cycle is even: the consecutive labels alternate between two values. Repaint that cycle by the two remaining nonzero values in U, alternating, while leaving its attached labels unchanged. Cycles already in U need no change. This produces a nowhere-zero flow entirely in U, which is an ordinary cubic three-edge-coloring.

If U is nondegenerate, decompose V into U and its orthogonal complement. On a complementary cycle, write y_i for the U-projection of an edge label and l_i for the attached M label at the next vertex. Isotropy gives B(y_i,l_i)=0 in the nondegenerate plane U, so y_i is either zero or l_i. The next projection y_i+l_i is the other one. Therefore zero and nonzero projections alternate and every complementary cycle is even. Again the graph is three-edge-colorable by M and two alternating colors.

Furthermore, if the labels on a perfect matching lie in a three-space H, let r be the radical of the restriction of the cover form to H. A graph that is not three-edge-colorable must have some complementary cycle receiving no matching edge labeled r. To see this, each cycle's labels are in H or outside H as a whole. An outside cycle cannot receive r by isotropy, as pairing any outside label with r gives one. If no cycle lay outside H, the entire cover flow would be supported in H and the earlier symplectic rigidity argument would already three-edge-color the graph.

## Related sources and audit

The underlying cubic conjecture is [Fulkerson's](https://doi.org/10.1007/BF01584085). [Luo et al.](https://doi.org/10.1002/jgt.70097) construct partial matching covers with odd dividers, and [the two-matching characterization of Zhang](https://www.sciencedirect.com/science/article/pii/S0012365X08007176) uses 3-edge-colorability after suppression. Neither is taken as the extension test above. A bounded search did not locate this common-radical formulation; no literature priority is claimed.

The audit checked the wraparound equation, the possible last prefix, nondegeneracy of the shared extension, and independence of local inside/outside choices. No existence premise for the prescribed outside labels has been removed in the unrestricted conjecture.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/7aba364ee8cf6dd3755428304828789a1c4f1239/research/berge-fulkerson-cycle-completion.md), blob `6cc377b9956bfe123ed8b4ab376b0ee6abb17eba`.
