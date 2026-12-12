# A sum of squares for three-flows and bounded one-sided corrections

Let $`G`$ be a loopless quintic multigraph on $`n=2k`$ vertices with $`m=5k`$ labeled edges. Orienting every edge with value one gives a nowhere-zero ternary flow exactly when each vertex has outdegree one or four. Precisely $`k`$ vertices then have outdegree four. Conversely any ternary flow in fixed reference directions determines one such orientation by reversing the edges with value minus one.

## A positive tensor and its exact mean

Give each vertex one reserved tail slot and three optional tail slots. Each slot can take any incident edge. The independent sets of slots that match to distinct physical edges form a transversal matroid. Represent it by a real matrix with one row per edge and one column per slot. Its allowed entries are independent generic real parameters and the other entries are zero. Each term of a minor corresponds to a matching and has its own monomial, so one can specialize all parameters simultaneously with every matchable minor nonzero. This also follows by assigning the allowed entries distinct labels $`j`$ and the integer values $`2^{2^j}`$: in any minor the highest power of two dominates the sum of the others. [Generic matrices for transversal matroids](https://bpb-us-e1.wpmucdn.com/blogs.gwu.edu/dist/3/152/files/2016/04/TransversalNotes-2ltphpb.pdf).

The reserved columns are independent. Every set of vertices meets at least $`5/2`$ times as many edges as vertices, providing Hall's inequality. The full matrix has rank $`m`$ because a set of edges on $`u`$ endpoints has size at most $`5u/2`$ and sees $`4u`$ slots. Quotienting by the reserved columns therefore gives a space $`V`$ of dimension $`m-n=3k`$. At each vertex $`v`$, let $`z_v\in\bigwedge^3 V`$ be the exterior product of its three optional columns in a fixed order. Put
```math
                 T=\sum_v z_v\otimes z_v .
```
Multiply by taking the exterior product in each tensor factor separately. The summands commute since both factors change sign under an interchange; repeated summands vanish. For any nonzero top-form coordinate $`\omega:\bigwedge^{3k}V\longrightarrow\mathbb R`$,
```math
       (\omega\otimes\omega)(T^k)
          =k!\sum_{|S|=k}\left(\omega\left(\bigwedge_{v\in S}z_v\right)\right)^2 .
```
A term is positive precisely when matching the reserved slots and the three optional slots at every vertex of $`S`$ fills every edge. Assign each matched edge its tail. Thus the scalar is positive **if and only if the original graph has a nowhere-zero three-flow**.

In uncontracted coordinates one can recover the physical count exactly by averaging. For a set $`S`$ of size $`k`$, let $`A_S`$ be the square matrix of all reserved columns and the optional columns at $`S`$. Now assign independent unbiased signs to every allowed entry of the full matrix. In the expansion of $`(\det A_S)^2`$, distinct matchings use different sets of entries, so their cross terms have mean zero. Each squared matching monomial has mean one. Each orientation with outdegree four precisely at $`S`$ has $`(4!)^k`$ slot matchings, since the four outgoing edges at each such vertex can be assigned in any order. If $`F_G(3)`$ counts physical ternary flows in fixed reference directions, this gives
```math
    \mathbb E\left[k!\sum_{|S|=k}(\det A_S)^2\right]
                   =k!(4!)^k F_G(3).
```
This identity also covers matrix samples where the reserved columns become dependent.

## Compressing one-sided corrections for any proposed signing

Suppose a proposed positive set $`P`$ has size $`k+r`$, so that the excess of positive over negative vertices is $`2r`$. Reversal covers the opposite excess. Give four slots to each vertex of $`P`$ and one to every other vertex. There are $`m+3r`$ slots. If their transversal matroid has rank below $`m`$, decreasing quotas anywhere cannot yield a flow. If it has rank $`m`$, its dual has rank $`3r`$ and is represented over the reals by the rows of a nullspace basis of the slot matrix, with the original slot labels as columns. With $`r=0`$ full rank itself decides the given signing.

For $`r>0`$, fix three removable slots at each positive vertex. Flipping $`r`$ distinct positive vertices to negative yields a three-flow with the remaining signs fixed precisely when their $`3r`$ removed slots form a basis of the dual. This is the complementary-bases identity: what remains is exactly $`m`$ slots and must match all physical edges. Equivalently, with $`c_v=4`$ on $`P`$ and $`c_v=1`$ elsewhere, a set $`D`$ of $`r`$ flips succeeds precisely when
```math
          3|D\cap X|\le\sum_{v\in X}c_v-|E(G[X])|
                       \qquad(X\subseteq V(G)).
```
Indeed these are the edge-to-slot Hall inequalities after the flips. Before any flips, nonnegativity of the right sides on all shores is exactly the full-rank test.

Take any specified pool of positive vertices and form its three-slot exterior products in the dual space $`U`$. Keep actual vertices whose products form a basis of their span $`W`$. At most $`\dim W\le\binom{3r}{3}`$ vertices suffice, independently of the graph order, defect count or distances. For every fixed independent set of external dual slots, and every number of additional whole triples sought from the pool, existence of an independent extension is unchanged. In a successful extension replace an omitted triple by expanding its exterior product in the saved basis and wedging with all the other slots. Some retained triple gives a nonzero term. It is disjoint from the already selected slots and independent with them. Repeating removes all omitted triples. Any required flips or individually labeled restrictions can first be set aside as external slots or excluded when defining the original pool. This assertion keeps extension decisions in the same matroid; replacing exterior graphs can change that matroid. The earlier [three-path representative sets for bipartite fragments](THREE-PATH-EXCHANGES-AND-PHYSICAL-REPRESENTATIVES-FOR-REMOTE-SWITCHES.md) apply the exterior argument to a residual routing network. Here the dual rank is exactly three times the signing excess parameter in the whole graph. [Linear representative families](https://arxiv.org/abs/1304.4626).

For unrestricted physical flips one can strengthen the dimension test by allowing all four ways to delete three slots of the same positive vertex. Write $`L_v\subseteq U`$ for the span of its four dual columns. The local span of the resulting triple products is $`\bigwedge^3 L_v`$, of dimension zero, one or four. Any two products from the same vertex wedge to zero because $`\dim L_v\le4`$. Every nonzero product with $`r`$ factors therefore demotes different vertices, and changing the choice of three labels at a single vertex gives the same outdegree quota. The larger span
```math
                W_{\rm all}=\sum_{v\ {\rm in\ the\ pool}}\bigwedge^3 L_v
```
can be used for the rank threshold below. For the full positive pool the spaces $`L_v`$ collectively span $`U`$. Indeed a set of columns spans a dual matroid exactly when its complement is independent in the primal, and the complement of the positive slots consists of one independent slot per negative vertex. Groups of rank below three add no triple to $`W_{\rm all}`$.

The ranks of these groups have a physical formula. Put $`f(X)=\sum_{v\in X}c_v-|E(G[X])|`$. For a subset $`Z`$ of positive vertices,
```math
          \dim\sum_{v\in Z}L_v
                 =\min_X \bigl(f(X)+4|Z\setminus X|\bigr).
```
Deleting the four slots at each vertex of $`Z`$ leaves $`\max_X(4|X\cap Z|-f(X))`$ edges unmatched in a maximum assignment by the deficient form of Hall's theorem. Substituting this loss into the dual rank formula proves the identity. In particular $`\dim L_v=\min(4,\min_{X\ni v}f(X))`$. A positive vertex with zero triple therefore has a shore containing it with $`f(X)\le2`$. Its connected component containing that vertex still has slack at most two, since slack is additive over components and nonnegative. If the component contains $`p`$ positive vertices, then $`f(X)=1+3p-\beta(X)`$, so its cycle rank is at least $`3p-1`$. For $`r=1`$ a failure of the one-sided correction requires such a witness at every positive vertex of the pool.

## A rank threshold that forces a successful correction

In the full-rank case let $`W`$ be either the fixed-triple pool span or the enlarged $`W_{\rm all}`$. Suppose it satisfies
```math
                         \dim W>\binom{3r-1}{3}.
```
Then some $`r`$ physical vertices in the pool correct the signing. Choose coordinates of $`U`$ and order coordinate triples by the sum of distinct powers of two labeling their indices. Echelonize a basis of $`W`$ so its largest nonzero coordinate triples are distinct. They form a family of $`\dim W`$ pivots. In a uniform random partition of the $`3r`$ coordinates into triples, the expected number of missing pivot triples is
```math
                r\left(1-\frac{\dim W}{\binom{3r}{3}}\right)\lt 1 .
```
Some partition therefore consists entirely of pivots. The corresponding basis forms have nonzero exterior product. Their leading monomials have disjoint supports, and replacing any of them by a lower term strictly reduces their total weight, so no other term can cancel the leading product. Expand the basis forms in physical vertex products. Some $`r`$ distinct physical vertices have a nonzero wedge, exactly the dual-basis test. The argument also works after quotienting by already fixed independent external slots when the remaining rank is divisible by three. [Initial monomials in exterior algebra](https://people.maths.ox.ac.uk/scott/Papers/twofamilies.pdf).

The strict threshold is sharp for arbitrary collections of triples: take all coordinate triples supported in a single hyperplane. For $`r\ge3`$ the equality case can be analyzed further when the nonzero physical triples collectively span the full dual space. [Structure at the perfect matching threshold](exterior-forms-at-the-perfect-matching-threshold.md). The parameter and the ambient graph order can both grow. Whether every four-edge-connected quintic graph admits a signing whose correction pool contains a dual basis remains open.
