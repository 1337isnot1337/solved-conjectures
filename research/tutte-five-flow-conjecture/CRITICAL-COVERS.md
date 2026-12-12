# Critical flow covers and five-valued potentials

This note applies the irredundant-cover method of Nagy, Pach and Tomon to
a hypothetical smallest counterexample to Tutte's 5-flow conjecture.
It gives an exact necessary condition on every assignment of two edge
magnitudes. A direct construction below shows that this condition is
automatic in the high-girth critical class; the stronger cover structure
remains available, but this necessary condition alone cannot exclude it.

Let $`G`$ be a connected loopless bridgeless graph with no nowhere-zero
$`\mathbb F_5`$-flow, such that every edge contraction has one. Orient its
edges, write $`B`$ for the incidence matrix with head entry $`+1`$ and tail
entry $`-1`$, and put

```math
\mathcal C=\ker B,\qquad
d=\dim\mathcal C=|E(G)|-|V(G)|+1.
```

For an edge $`g`$, let $`\ell_g\in\mathcal C^*`$ be its coordinate
functional. Contractions retain loops. A smallest bridgeless
counterexample has the stated contraction property, since contraction
preserves bridgelessness and decreases the number of edges.

## The critical central and affine covers

The hyperplanes $`\ker\ell_g`$ form an irredundant cover of $`\mathcal C`$,
and their normals span $`\mathcal C^*`$.

Indeed, the cover assertion says exactly that every flow has a zero edge.
For each $`g=uv`$, take a nowhere-zero flow on $`G/g`$. On the original
graph, the only possible imbalances are at $`u,v`$, and they are opposite.
There is a unique value on $`g`$ that balances both. That value must be
zero, since otherwise it would give a nowhere-zero flow on $`G`$.
The resulting flow $`f_g`$ therefore satisfies

```math
\ell_g(f_g)=0,\qquad \ell_h(f_g)\ne0\quad(h\ne g).
```

It is a private point for $`\ker\ell_g`$, proving irredundancy. The
coordinate functionals span the dual because the coordinate map on
$`\mathcal C`$ is injective. Each is nonzero because $`G`$ is bridgeless.

Now assume additionally that $`G`$ is simple, cubic, 3-edge-connected and
cyclically 6-edge-connected, as available for a smallest counterexample
in the [stated reduction](README.md#target-and-sources). Fix an edge
$`e=uv`$ and restrict to the affine space

```math
\mathcal A_e=\{f\in\mathcal C:\ell_e(f)=1\},\qquad D=d-1.
```

The other coordinate hyperplanes give an irredundant affine cover of
$`\mathcal A_e`$ with these exact properties:

- It has $`3D-1`$ hyperplanes, and their normal vectors span dimension
  $`D`$.
- Their total intersection is empty.
- There are precisely two parallel classes of size two: the two other
  edges at $`u`$, and the two other edges at $`v`$. All remaining classes
  are singletons. The two hyperplanes in each pair are distinct.

For irredundancy, use $`f_g/\ell_e(f_g)`$ when $`g\ne e`$. The vertex
equation at $`u`$ expresses $`\ell_e`$ in terms of the other coordinates,
so those coordinates still span $`\mathcal C^*`$; their restrictions to
$`\ker\ell_e`$ span its dual. Cubicity gives $`|E(G)|=3d-3`$, hence
$`|E(G)|-1=3D-1`$. Setting all other coordinates to zero contradicts
the same vertex equation when $`\ell_e=1`$, proving empty intersection.

For the parallel classes, a proportionality between the restricted
normals of distinct edges $`g,h\ne e`$ is equivalent to

```math
\ell_g-a\ell_h=b\ell_e\qquad(a\in\mathbb F_5^\times).
```

There are no dependencies on one or two coordinates, by
3-edge-connectivity. Thus $`b\ne0`$, and the displayed relation has
minimal support $`\{e,g,h\}`$. Minimal nonzero supports in the cut space
are bonds, so this set is a three-edge cut. Every three-edge cut here is
a vertex star: cyclic connectivity forces a forest shore, and a cubic
forest shore $`S`$ with $`c`$ components satisfies
$`|\delta(S)|=|S|+2c`$, which equals three only for one vertex.
Only the stars at $`u,v`$ contain $`e`$. Simplicity makes their two pairs
disjoint. On $`\mathcal A_e`$ each star equation has a nonzero constant
term, so the two zero hyperplanes in its pair cannot coincide.

## Every magnitude assignment admits an edge-separating potential

For every assignment $`x\in(\mathbb F_5^\times)^{E(G)}`$ and every edge
$`j`$, there is a vertex potential $`\varphi:V(G)\to\mathbb F_5`$ such that

```math
\varphi(\mathop{\mathrm{head}}g)-\varphi(\mathop{\mathrm{tail}}g)
   \in\{0,x_g,-x_g\}\quad(g\in E(G)),
\qquad
\varphi(\mathop{\mathrm{head}}j)-\varphi(\mathop{\mathrm{tail}}j)=x_j.
```

This is the cut-space specialization of Nagy, Pach and Tomon's
**Lemma 3.4**, with their Definition 2 of a versatile subspace.
The source is [*Hyperplane covers of finite spaces and applications*,
Transactions of the AMS 379 (2026), 137–156](https://doi.org/10.1090/tran/9483);
the [author manuscript, Section 3](https://cs.bme.hu/~ppp/publications/Hyperplane_covers.pdf)
contains the stated lemma. The following proves this specialization
directly.

Work in the complex group algebra $`\mathbb C[\mathcal C^*]`$, writing
$`X^aX^b=X^{a+b}`$. For the fixed assignment $`x`$ and edge $`j`$, set

```math
A=\prod_{g\ne j}(1-X^{x_g\ell_g}).
```

Evaluation at a flow $`f`$ sends $`X^a`$ to
$`\zeta^{a(f)}`$, where $`\zeta`$ is a primitive fifth root of unity.
At the private flow $`f_j`$, every factor of $`A`$ evaluates nonzero,
so $`A\ne0`$. The full product evaluates to zero at every flow, because
the coordinate hyperplanes cover $`\mathcal C`$. Fourier inversion on
this finite abelian group therefore gives

```math
(1-X^{x_j\ell_j})A=0.
```

Consequently the coefficients of $`A`$ are invariant under translation
by $`x_j\ell_j`$. Choose a nonzero coefficient at $`z`$. The coefficient
at $`z-x_j\ell_j`$ is also nonzero, so both exponents occur as subset
sums in the expansion of $`A`$. There are $`s_g,t_g\in\{0,1\}`$ with

```math
z=\sum_{g\ne j}s_gx_g\ell_g,
\qquad
z-x_j\ell_j=\sum_{g\ne j}t_gx_g\ell_g.
```

Subtracting gives $`\sum_gw_g\ell_g=0`$, where
$`w_j=x_j`$ and $`w_g=(t_g-s_g)x_g`$ for $`g\ne j`$.
The kernel of the normal matrix is exactly

```math
\left\{w:\sum_gw_g\ell_g=0\right\}
   =\mathcal C^\perp=\mathop{\mathrm{im}} B^{\mathsf T}.
```

Thus $`w=B^{\mathsf T}\varphi`$ for a vertex potential $`\varphi`$,
and its coordinate bounds and prescribed $`j`$-coordinate are precisely
the asserted conclusion.

Since $`\{0,x_g,-x_g\}`$ depends only on the magnitude class of $`x_g`$,
it suffices to consider $`x_g\in\{1,2\}`$. In concrete terms, color each
edge by one of these two magnitudes. An admissible potential may collapse
an edge, or map its endpoints to points of the five-cycle at the specified
cyclic distance. Every edge of a critical graph must be separable by such
a potential. Finding a magnitude coloring and an edge collapsed by
**every** admissible potential would therefore exclude that graph from
being a smallest counterexample.

The criterion is not automatic for simple cubic graphs. On $`K_4`$ with
vertices $`u,v,w,z`$, assign magnitude two to $`uw,vw`$ and magnitude one
to the other four edges. Every admissible potential collapses $`uv`$.
Otherwise translation and negation normalize
$`\varphi(u)=0,\varphi(v)=1`$. The two magnitude-two constraints force
$`\varphi(w)\in\{0,2,3\}\cap\{1,3,4\}=\{3\}`$, whereas the two
magnitude-one constraints force $`\varphi(z)\in\{0,1\}`$.
Neither choice satisfies the magnitude-one constraint on $`wz`$.
This symbolic control has triangles and does not address the
high-girth critical class.

## Versatility is automatic in the high-girth critical class

Let $`G`$ be a connected simple cubic graph that is cyclically
6-edge-connected, has girth at least five, and has more than thirty
vertices. Then the potential conclusion above holds for every assignment
of nonzero edge magnitudes and every prescribed edge, independently of
whether $`G`$ has a nowhere-zero 5-flow.

Fix an oriented edge $`a\to c`$. Its radius-three neighborhood contains
at most $`2+4+8+16=30`$ vertices, so choose $`v`$ at distance at least four
from $`\{a,c\}`$. Among the three edges at $`v`$, choose two, $`vb,vd`$,
of the same magnitude class. Preassign

```math
\varphi(a)=\varphi(b)=\varphi(d)=0,
\qquad \varphi(c)=x_{ac}.
```

The set $`S=\{a,c,b,d\}`$ induces only the edge $`ac`$, so these
assignments respect all edges within $`S`$ and $`|\delta(S)|=10`$.
The only vertex outside $`S`$ with two neighbors in $`S`$ is $`v`$.
Indeed, a common neighbor of $`a,c`$ would make a triangle; a common
neighbor of one of $`a,c`$ and one of $`b,d`$ would put $`v`$ within
distance three of $`\{a,c\}`$; and a second common neighbor of $`b,d`$
would make a four-cycle. No outside vertex has three neighbors in $`S`$.

Every component $`T`$ of $`G-S`$ contains a cycle. Otherwise the cubic
tree formula gives $`|\delta(T)|=|T|+2`$, while the preceding incidence
bound gives $`|\delta(T)|\le |T|+1`$, a contradiction. If $`G-S`$ had two
or more components, every component and its complement would contain a
cycle. Each component would therefore have boundary at least six,
contradicting the total boundary size ten. Hence $`G-S`$ is connected.

Choose a spanning tree of $`G-S`$ rooted at $`v`$, and assign its other
vertices in postorder. Each has an unassigned parent, so at most two
neighbors have already been assigned. Each such neighbor permits three
potential values; two three-element subsets of $`\mathbb F_5`$ always
intersect. Finally assign $`v`$. Its constraints from $`b,d`$ coincide,
since both have potential zero and the two edges have the same magnitude
class. Together with its third neighbor there are again at most two
distinct three-element constraints. This completes the potential with
the prescribed nonzero difference on $`ac`$.

A cubic graph of girth at least twelve has at least
$`2(1+2+4+8+16+32)=126`$ vertices, by expanding the two breadth-first
trees at an edge. Thus every smallest counterexample in the cited
high-girth reduction already satisfies this potential condition.
Any further use of its irredundant cover must retain information beyond
cut-space versatility; no collapsing magnitude coloring exists in this
class.

## Verification scope

The proof is symbolic and uses no graph census or computational test.
On November 29, 2026, the coordinating agent and the three-flow agent
independently reviewed the saved cover proof, the cited source statement,
the group-algebra signs, the symbolic $`K_4`$ control, and the complete
automatic-versatility construction. Both reviews passed; no computational
validation was needed or claimed.
