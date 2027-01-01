# Stanley’s tree-isomorphism conjecture: joint core profile from separated leaf weights

**Restricted theorem.** Let $`T`$ be a proper tree on at least three vertices. Its core $`Q`$ is the tree obtained by deleting the original leaves. Give each core vertex $`v`$ weight $`w_v=1+`$ its number of original leaf neighbors. Put $`c=|V(Q)|`$. If all weights are multiples of a common $`d\ge c+1`$, the ordinary chromatic symmetric function determines the full joint cut profile of the core: for every spanning forest of $`Q`$, record the multiset of pairs (component weight, component order), preserving multiplicities across different forests. On a further reconstructible signature class below this yields $`T`$ itself, permitting repeated weights at internal core vertices. The general conjecture remains open. Lean verifies the joint profile recovery in Section 1 from the component sizes of all spanning subgraphs. The step from the chromatic symmetric function and the later reconstruction criteria are written arguments. No priority claim is made.

## 1. Exact inversion of the pendant-edge expansion

Use Stanley’s power-sum expansion over edge subsets. Fix a subset of core edges and its components $`C`$. Let $`w(C)=\sum_{v\in C}w_v`$, $`s(C)=|C|`$, and $`L_C=w(C)-s(C)`$, the original leaves associated to that block. Omitting $`j`$ edges to those leaves produces $`j`$ singleton leaves and one component of order $`w(C)-j`$. The pendant choices over different core components are independent. Thus if the total number omitted is $`t`$, the contribution has factor $`\prod_C\binom{w(C)-s(C)}{j_C}`$, has monomial $`p_1^t\prod_C p_{w(C)-j_C}`$, and shares sign $`(-1)^{|V(T)|-\#C-t}`$ with all such choices on the same number of core components. This follows because the full tree subset has $`(c-\#C)+(n-c-t)=n-\#C-t`$ edges.

Taking the $`p_1`$-free part forces all original pendant edges to be selected since every core weight is at least two. Its terms with the largest number of factors correspond to no core edges selected, and recover the multiset of individual weights and $`c`$. For any $`0\le t\le c-1`$ under our hypothesis, $`w(C)-j_C\ge d-t\ge2`$, so the factors $`p_1`$ come only from omitted leaves. Each other power-sum index $`u=w(C)-j_C`$ uniquely gives $`w(C)=d\lceil u/d\rceil`$ and its decrement $`j_C`$, since all $`w(C)`$ are multiples of $`d`$ and $`0\le j_C<d`$. This separates weighted cut profiles even when several blocks have the same weight.

Fix one multiset of undecremented weights $`w_1,\dots,w_b`$ and group positions with equal weights. Assign the actual components of each contributing forest to these positions in all ways respecting the weights. For a fixed decrement vector $`(j_i)`$, the relevant coefficient, after removing its common sign, gives

```math
\sum_{\mathrm{assignments}}\prod_i\binom{w_i-s_i}{j_i}
```

after multiplying by the product of the factorials of multiplicities of each identical pair $`(w_i,j_i)`$. Indeed a choice of decrements for actual components contributes once to the unordered monomial; permuting the positions within each identical pair multiplies this count by the stated factorials and accounts for exactly the aligned assignments. This holds for every total decrement at most $`c-1`$.

For each coordinate the polynomial $`\binom{w_i-s_i}{j}`$ in $`s_i-1`$ has degree $`j`$ and nonzero leading coefficient. Triangular basis change therefore recovers the sums of all products $`\prod_i\binom{s_i-1}{a_i}`$ of total degree at most $`c-1`$ from those coefficient sums. For any prescribed tuple of positive component orders $`s'_1,\dots,s'_b`$ summing to $`c`$, choose $`a_i=s'_i-1`$. Because $`\sum_i(s_i-1)=\sum_i a_i=c-b`$, the product is one exactly at $`s_i=s'_i`$ for every $`i`$, and zero otherwise. Its sum counts the assignments with that prescribed tuple. Sum these ordered counts over the distinct orderings inside the equal-weight groups and divide by $`\prod_w (\#\{i:w_i=w\})!`$ to recover the multiplicity of the joint profile. This proves invertibility using coefficients with $`p_1`$ exponent at most $`c-1`$ only. The forward formula also shows that the joint profile determines $`X_T`$.

## 2. Colored degrees and edge-sums, then a reconstructible class

Use the joint profile of Section 1, and assign a variable $`x`$ per **deleted** core edge. For each weight $`a`$, sum the number of singleton core blocks of that weight against $`x^{\#\text{deleted}}`$ over all core forests. For a particular vertex $`v`$ this is $`x^{d_Q(v)}(1+x)^{c-1-d_Q(v)}`$, since every incident edge must lie in the deleted set and other edges are free. Divide by $`(1+x)^{c-1}`$ and put $`y=x/(1+x)`$. One obtains the exact degree polynomial $`\sum_{v:w_v=a}y^{d_Q(v)}`$.

For each unordered pair of weights $`\{a,b\}`$ do the same for unordered pairs of distinct singleton blocks with those weights. The normalized contribution of $`\{u,v\}`$ is $`y^{d_Q(u)+d_Q(v)-{\boldsymbol 1}_{uv\in E(Q)}}`$. Its exponent counts the union of required deleted incidences. The baseline without the adjacency subtraction, $`\sum y^{d_Q(u)+d_Q(v)}`$, is determined by the individual degree polynomials, with distinctness and unordered-pair multiplicities at equal weights. Subtracting the baseline and dividing by $`1-y`$ gives

```math
\sum_{uv\in E(Q),\,\{w_u,w_v\}=\{a,b\}} y^{d_Q(u)+d_Q(v)-1}.
```

In particular the edge counts by the unordered pair of weights and **sum** of core degrees are recovered, with repeated weights allowed. No edge indicatrix or independent ordering of vertices is assumed.

Call $`(w_v,d_Q(v))`$ the signature. Assume $`c\ge3`$, every internal core vertex has a distinct signature, and for any fixed unordered weight pair the sum of degrees identifies the unordered pair of **possible endpoint signatures**. In this last check use only pairs of signatures for two distinct vertices and omit leaf–leaf pairs (impossible if $`c\ge3`$). Then the recovered counts give the number of edges between every signature pair. Each internal signature identifies one vertex, so reconstruct the internal adjacencies and the exact number of leaves of each signature at each internal vertex; leaves of the same signature are interchangeable. Attach $`w_v-1`$ original leaves to each reconstructed core vertex. A core of order one or two is immediate from its weights.

For example, two internal vertices of different degrees may share their weight, with all other weights distinct. The only repeated weight group has two elements; within it there is only one unordered distinct pair, and toward any other group the two possible degree sums differ. Taking an arbitrarily long path in the core and a branching vertex alongside it allows these repetitions at unbounded core size. We make no numerical diameter claim. Properness is recognizable by the leading star-basis partition (a deep vertex gives a part of size one, whereas a proper tree has none). Thus a putative tree mate of this restricted family is proper as well. Its recovered weights and signatures then impose the same hypotheses; reconstruction is among all trees, not just competitors supplied with the correct modulus.

## 3. Three-weight wedges give additional linear disambiguation

For three distinct weights $`a,b,h`$, count one singleton of each weight in each core forest and apply the same deletion-count transform. The resulting polynomial is $`P=\sum_U y^{D(U)-e_Q(U)}`$, where $`U`$ ranges over the triples, $`D(U)=\sum_{v\in U}d_Q(v)`$, and $`e_Q(U)\le2`$. The baseline $`B=\sum_U y^{D(U)}`$ is known by multiplying the three colored degree polynomials. The marked-single-edge polynomial $`M=\sum_U e_Q(U)y^{D(U)-1}`$ is also known: for each of the three weight pairs multiply its edge-sum polynomial by the degree polynomial of the missing weight, then add. Distinct weights prevent a marked-edge endpoint from being counted as the third vertex. The identity

```math
P-B-(1-y)M=(1-y)^2\sum_{U:e_Q(U)=2}y^{D(U)-2}
```

now gives the entire degree-sum distribution of wedges with those three weights. This calculation requires only the aggregate edge sums, not the resolution of pair-signature collisions.

Here is a direct use. Suppose every internal vertex still has unique signature, and a collision between two types of candidate edges of weights $`a,b`$ involves weight classes with individually distinguishable signatures. Let $`z`$ be a vertex of a third weight $`h`$ that occurs exactly once. Suppose all adjacencies from $`z`$ to the $`a,b`$ classes already follow from noncolliding pair data. For vertices $`u,v`$ in the two classes and a fixed sum $`d_Q(u)+d_Q(v)`$, subtract the known wedges formed by the two edges at $`z`$. The surviving wedge coefficient gives the linear equation

```math
\sum_{\substack{w_u=a,w_v=b\\ d_Q(u)+d_Q(v)=D}}
{\boldsymbol 1}_{uv\in E(Q)}
\big({\boldsymbol 1}_{uz\in E(Q)}+{\boldsymbol 1}_{vz\in E(Q)}\big).
```

It is read at exponent $`D+d_Q(z)-2`$. In a tree the marked $`u`$–$`v`$ edge cannot coexist with both anchor edges, so this counts each remaining wedge exactly once. Along with the unweighted edge count at that pair and sum, it resolves a two-candidate collision whenever the two anchor multipliers differ; multiple anchors give an explicit linear system in general. If these equations resolve every signature ambiguity, the reconstruction conclusion goes through. This is a sufficient test, not a promise that the equations separate all cores.

## Singleton-safe weights need no derivatives

The degree, pair and wedge arguments use only **singleton** core blocks, not the orders of other blocks. Thus they apply with a different input condition: no individual core weight may be the sum of weights of two or more distinct core vertices. The $`p_1`$-free coefficients already give all weighted cut partitions, and the multiset of vertex weights is known from the term of largest factor count. Under this condition a block is a singleton exactly when its weight is an individual core weight. The singleton degree, pair and wedge counts are therefore available without any higher $`p_1`$ coefficients or common modulus.

For example every set of weights in an integer interval $`[B,2B)`$ with $`B\ge2`$ is singleton-safe, with arbitrary repetitions. This provides a second route to the repeated-signature reconstruction test in an entire interval of weights; it need not be an arithmetic-progression class. It also shows why singleton-based reconstruction can extend further than recovery of all component orders: large weight sums may still collide between blocks of different orders, and those collisions are not claimed to be recoverable by this shortcut.

## Alternative arithmetic tags without derivatives

The joint profile can also be recovered from the $`p_1`$-free part alone when the allowed component weight encodes its order. For example, if every vertex weight is congruent to the same $`a`$ modulo $`d`$, with $`a`$ invertible modulo $`d`$ and $`d>c`$, then $`w(C)\equiv a\,s(C)\bmod d`$. The order is the unique integer in $`[1,c]`$ with that residue after multiplying by $`a^{-1}`$. Thus all subsequent degree and wedge certificates also apply to that class. This is complementary to divisible weights, whose zero residue usually reveals no order and requires the inversion above.

More generally, fix labels $`0,\ldots,q-1`$ for core vertices, choose base $`c+1`$, and choose a modulus $`D>(c+1)^q`$. If the weights of label $`i`$ are all congruent to $`(c+1)^i`$ modulo $`D`$, then each block weight residue records its complete label histogram without carries: every count is at most $`c`$ and the entire encoded integer is smaller than $`D`$. The $`p_1`$-free coefficients therefore give the colored forest profile in which every component records its histogram. This is an encoding lemma for such chosen leaf inflations, not an identification of arbitrary unmarked trees or a reconstruction theorem for all colored cores.

## Centered weight tags can root the entire core

There is a second reconstruction criterion independent of degree-signature separation. Suppose the recovered joint profile distinguishes sets containing a particular core vertex $`u`$ by their pair (total weight, order): no subset containing $`u`$ and subset omitting $`u`$ have the same pair. This is a search on the already recovered multiset of individual weights when $`u`$ has unique weight (the no-collision condition itself forces uniqueness from singleton subsets). Mark the unique component containing $`u`$ in every term and use a separate variable $`z`$ with exponent equal to its total weight. Discard the component orders after marking. This recovers the rooted weighted cut polynomial

```math
R_{Q,u}=\sum_{A\subseteq E(Q)} z^{w(C_u)}\prod_{C\ne C_u}x_{w(C)}.
```


For example, write $`w_v=B+e_v`$ with every $`e_v\ge0`$. If $`e_u>\sum_{v\ne u}e_v`$, mark a component precisely when its total weight minus $`B`$ times its order exceeds the sum of the other deviations. This criterion need not make $`w_u`$ exceed the total weight of the other vertices. For instance, a common factor $`d\ge c+1`$ with weights $`2d`$ on all but two vertices, $`3d`$ on one, and $`4d`$ on the root gives separation by excess, even though weight $`4d`$ alone also occurs on pairs of weight-$`2d`$ vertices. The other core vertices may have unrestricted repetitions within this tagged class.

There is also a direct tagged uniform example without derivatives. Attach $`q-1`$ leaves to every vertex of an arbitrary rooted core tree and one additional leaf at its root, for any fixed $`q\ge2`$. The weights are $`q`$ except for the root weight $`q+1`$. The root component is exactly the unique block of each $`p_1`$-free term with weight $`1\bmod q`$. Therefore the ordinary chromatic symmetric function of this unrooted inflated tree determines the rooted core, and hence the inflated tree. This uses tags on the given input; it is not a method for tagging a possible mate of an arbitrary untagged tree while preserving equality of its chromatic symmetric function.

For clarity, the weighted rooted cut polynomial distinguishes positive-weight rooted trees by the rooted factorization of [Aliste-Prieto, de Mier and Zamora](https://arxiv.org/abs/2002.08186) (the weighted version is also used in the [repository’s earlier bare-root proof](https://itsdavis.com/solved-conjectures/docs/research-results/stanley-tree-subdivisions/bare-root/)). At a root of weight $`w`$, it is

```math
z^w\prod_i(R_{Q_i,r_i}+U_{Q_i}),
```

where the $`Q_i`$ are the branches rooted at their contact vertices, and $`U_{Q_i}`$ is the unrooted weighted cut polynomial. Each branch factor is monic linear in $`x_{w(Q_i)}`$, whose sole contribution is the connected unrooted-branch term. Other variables in the factor have lower indices, since weights are positive; the rooted monomials have no component of full weight other than the one marked by $`z`$. This monic linear factor is irreducible over the polynomial ring. The least exponent of $`z`$ in the whole polynomial gives $`w`$, since each branch factor has nonzero value at $`z=0`$. Unique factorization recovers the branch factors with the displayed normalization, and subtracting each value at $`z=0`$ recovers its rooted polynomial. Induct on the number of vertices. Thus whenever the joint profile supplies the root mark, it gives the full weighted core even if the signature-collision equations are insufficient.

## Attribution and limitations

- [Stanley, 1995](https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/stanley.1995.pdf) supplies the power-sum forest expansion. [Orellana–Tomba](https://arxiv.org/abs/2611.18940) explain properness detection and recoverability for *uniform* leaf weights, giving a reduction of the general conjecture. The inversion here uses nonuniform but separated divisibility classes and recovers weight and order jointly.
- [Zeng](https://arxiv.org/abs/2608.18179) and [Awan](https://arxiv.org/abs/2609.13464v2) obtain reconstruction when internal weights are isolated, using leading layers or a first derivative. This criterion allows repetitions at internal vertices whose degree signatures separate, but adds arithmetic separation and a degree-sum condition; it is not a strict superset of those results.
- [Aliste-Prieto, Martin, Wagner and Zamora](https://doi.org/10.1112/blms.13144) recover a generalized degree sequence from the ordinary CSF. The weighted-core degree and edge-sum calculations here are derived from the recovered joint profile, and concern the pendant-weight tags on the core rather than just degrees in the original tree.
- Searches on higher derivatives, weighted-core polynomials, leaf extension and arithmetic weights did not verify the same joint inversion or an unrestricted proof. No priority claim is made.
- Audit: low powers of $`p_1`$ cannot arise from a shrunken core component; shifts decode before repeated blocks are aligned; factorials handle indistinguishable repeated pairs; factors of $`(1+x)`$ count arbitrary remaining cuts; an edge joining two leaves is excluded only for cores of order at least three.
