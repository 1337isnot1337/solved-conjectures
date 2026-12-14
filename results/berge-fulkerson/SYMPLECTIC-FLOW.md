# Berge–Fulkerson: an exact symplectic test for a prescribed binary flow

**Scope:** an equivalent flow formulation and a structural sufficient criterion, not an existence theorem for the requisite flow on every bridgeless cubic graph. Direct written self-audit only. No independent review, formal verification, or priority claim.

## Formulation

Let V be four-dimensional over the two-element field. For a nowhere-zero V-flow on a loopless cubic graph, the three incident values at any vertex are x,y,x+y with x,y independent. Call their two-dimensional span the local plane. A Berge–Fulkerson cover exists if and only if some such flow has all its local planes isotropic for one nondegenerate alternating form on V.

For the proof take the even-weight subspace of the six-bit palette, modulo the all-one vector. The ordinary binary dot product descends to a nondegenerate alternating form: the radical of its restriction before quotienting is exactly the all-one line. Every nonzero class has exactly one weight-two representative. Two different classes are orthogonal precisely when these two pairs are disjoint. A flow whose local planes are isotropic therefore gives three different, pairwise disjoint index pairs at every vertex, covering all six indices. The edges carrying each one index are a perfect matching and together give the cover. Conversely a cover yields exactly these pairs, including at every vertex their sum equal to the all-one vector, zero in the quotient. Every nondegenerate alternating form in dimension four is isometric to this standard form: choose a vector and a partner of pairing one, split off their plane, and repeat on its orthogonal complement.

## Test for a prescribed flow

For each vertex take the exterior product x wedge y of any two independent incident values, and let W be their span in the six-dimensional space of bivectors. This product depends only on the local plane, since every change of basis in that plane has determinant one. Let K be its annihilator in the six-dimensional space of alternating forms. Exactly the forms in K make all local planes isotropic.

In a fixed basis an alternating form has entries a12,a13,a14,a23,a24,a34 above the diagonal. It is nondegenerate if and only if its Pfaffian bit
Q(a) = a12 a34 + a13 a24 + a14 a23
is one; the determinant is its square. Thus a prescribed flow can be relabeled into a cover if and only if Q is not identically zero on K. This is tested on a basis of K and all pairwise sums of basis vectors. Those values determine the quadratic restriction by polarization. A positive tested vector supplies the form; a negative test rules out this relabeling, not other flows.

The polar form of Q is nondegenerate on the six entries, pairing each coordinate with its complementary coordinate. If Q vanishes on K then K is totally isotropic for this polar form, so its dimension is at most three. In particular a prescribed flow passes the test whenever the dimension of W is at most two.

## Full-span flows with local-plane span at most three

Suppose the edge values span all of V and dim W is at most three. Then G has a Berge–Fulkerson cover, though not necessarily by relabeling the prescribed flow.

The only case not already proved is that K has dimension three and every form in K is singular. Every nonzero singular alternating form in dimension four has rank two and is a decomposable wedge of two covectors. Any two of these forms have wedge product zero because the polar form of Q vanishes on K. Their associated covector planes therefore intersect. Choose two independent elements a wedge b and a wedge c, with a,b,c independent. A third independent element either has a covector plane containing a, in which case all elements of K share the factor a, or its plane does not contain a. In the latter case its intersections with the first two planes are different lines, so it lies in their common three-dimensional span U. Hence K equals the exterior square of U. These exhaust the possibilities.

If K consists of forms with the common factor a, every local plane lies in ker a. Otherwise it would have a vector x with a(x)=1 and a nonzero vector y with a(y)=0; some a wedge b would evaluate to one on that pair. This contradicts that the edge values span four dimensions. In the second case project V to the dual space of U by evaluation. The restriction of this projection to every local plane has rank at most one, since all alternating forms on the image vanish there. Thus every local plane contains the same kernel line L. Its sole nonzero value ell occurs on exactly one incident edge of each vertex, giving a perfect matching. On every cycle in its complement the two remaining values alternate between x and x+ell, because their sum at each vertex is ell. Each cycle is even. Alternate two colors on them and give the ell-matching the third color. Repeating these three perfect matchings gives the desired six-cover.

This proof also shows that if a prescribed flow is supported in a three-dimensional subspace and passes the symplectic test, the graph is already three-edge-colorable: in the genuinely three-dimensional case, the restriction of a nondegenerate form has rank two with a one-dimensional radical, and every isotropic plane in that subspace contains the radical. In a smaller subspace the three incident nonzero values themselves give the colors.

## Audit and sources

The original problem is [Fulkerson's](https://doi.org/10.1007/BF01584085); [Seymour](https://doi.org/10.1112/plms/s3-38.3.423) and [Jaeger's survey](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Jaeger2.pdf) discuss its coloring and flow connections. [Later cubic partial results](https://doi.org/10.1016/j.ejc.2021.103344) and [Oum's layered cycle-cover exposition](https://arxiv.org/abs/2607.16356) do not establish the required full cubic existence. The dot form, Pfaffian, and two families of maximal singular planes in the Klein quadric are classical linear algebra; the proof of the needed classification is included. A bounded search did not settle priority for this precise prescribed-flow test and full-span criterion.

Audit checked the weight-two representatives, the quotient radical, the fixed-flow versus existence distinction, the annihilator signs in characteristic two, and the alternation that gives actual three-edge-coloring in the exceptional class. No general bound on the span of local planes of an available flow is asserted.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/0253df15e8870d62806256ca575d8ed1e11c104d/research/berge-fulkerson-symplectic-flow.md), blob `5bc66151465d9d962ba152884b6a7736483c688b`.
