# A polynomial quotient with the intersection cohomology character in every bidegree

This note treats the thin complete bipartite quivers appearing in the [quantum Laurent positivity problem](https://github.com/1337isnot1337/solved-conjectures/issues/3042). The main construction is independent of the two alphabet sizes. It extends the direct calculations for [two](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/equal-slopes.md) and [three](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-blocks.md) equal blocks.

We assume the equivariant decomposition of the semistable stack character stated and argued in [Mıhcı, Section 5](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex), including the sign for block permutations. We work over the complex numbers. The conclusion is an equality of graded characters of the product of symmetric groups. We do not put a multiplication on intersection cohomology.

## The quotient

Let $`V`$ consist of $`a`$ sources and $`b`$ sinks, with $`k`$ arrows from each source to each sink, where $`a,b,k`$ are positive. The dimension is one at every vertex. Use the slope given by the proportion of sources. Put
```math
 g=\gcd(a,b),\qquad (a,b)=g(a_0,b_0),\qquad c=ka_0b_0 .
```
A subset $`U`$ is balanced if its counts are $`d(U)(a_0,b_0)`$ for an integer $`d(U)`$. Write $`G=S_a\times S_b`$.

Keep all the source and sink variables $`x_i,y_j`$ initially, of degree one. For balanced $`U`$, write $`S_U`$ for the polynomial ring on its variables modulo
```math
 \prod_{i\in I,\ j\notin J}(x_i-y_j)^k
 \qquad \text{for } b_0|I|>a_0|J| ,                        \tag{1}
```
where $`I,J`$ are sets of sources and sinks in $`U`$ and the product stays in $`U`$. This presents the equivariant cohomology of the semistable locus, graded by half the cohomological degree. Indeed [Franzen and Reineke, Theorem 5.1](https://arxiv.org/pdf/1512.03748#page=6) gives the cycle map isomorphism, and localization for the union of forbidden coordinate subspaces gives (1). Each equivariant cycle on the unstable locus is accounted for by those subspaces, whose Euler classes are the displayed products up to sign.

For disjoint balanced sets put
```math
 P_{UW}=\prod_{i\text{ source in }U,\ j\text{ sink in }W}(x_i-y_j)^k .
```
This has degree $`c\,d(U)d(W)`$. Choose a primitive $`g`$-th root of unity $`\zeta`$, and put
```math
 \xi=(-1)^{c(g-1)}\zeta .
```
In particular $`\xi^g=1`$.

**Theorem.** Form the quotient
```math
 H=S_V/\left(P_{U,U^c}-\xi^{d(U)}P_{U^c,U}:
             \varnothing\ne U\subsetneq V\text{ balanced}\right).       \tag{2}
```
Its graded $`G`$-character equals that of the intersection cohomology of the projective semistable moduli space times one polynomial variable of degree one fixed by $`G`$. Setting the mean of all vertex variables to zero removes this last factor.

Our proof has two parts. We first resolve (2) by a complex indexed by cyclic orders of balanced partitions. We then use the assumed stack character to compute its Euler characteristic. We give the homological details because the cyclic relation at a root of unity matters in both parts.

## A fact about cyclic chains

Let $`R`$ be a commutative complex algebra. Consider a unital $`R`$-algebra $`B`$ graded by subsets of a finite nonempty set $`V`$, with component $`R`$ at the empty set. The product for disjoint subsets has their union as degree and other products are zero. Some components may be zero. Let $`\tau`$ be an automorphism acting on each component by a unit of $`R`$ and fixing $`R`$. On tensors of total degree $`V`$ assume the product of the units is one. We use total degree to mean one occurrence of each vertex, so such tensors have disjoint labels.

In chain degree $`n`$ take tensors over $`R`$ of $`n+1`$ components, of total degree $`V`$. Define
```math
 T(a_0,\ldots,a_n)=(-1)^n(\tau(a_n),a_0,\ldots,a_{n-1}).
```
Let $`b'`$ be the alternating sum of the $`n`$ internal mergers of consecutive entries, starting with sign plus. Add the last term $`(-1)^n(\tau(a_n)a_0,a_1,\ldots,a_{n-1})`$ to obtain the twisted Hochschild differential $`b`$ for $`n\ge1`$. Both differentials vanish in degree zero. Pass to the quotient by $`1-T`$ with differential $`b`$. The *positive part* uses just nonempty labels in every slot.

**Cyclic chain lemma.** Suppose $`V=V_1\sqcup V_2`$ with both parts nonempty and $`B`$ is the ordinary tensor product over $`R`$ of two such algebras on the parts, with $`\tau`$ the product of their automorphisms. Suppose on all tensors of degree $`V_1`$ in the first algebra the product of the units is the same $`u`$, and $`1-u`$ is invertible in $`R`$. Then the positive part of the cyclic complex in degree $`V`$ is acyclic.

Here are details of the argument. First consider the full twisted Hochschild complex, allowing empty slots. On tensors of a fixed length put $`M=1+T+\cdots+T^n`$ and let $`s`$ prepend the unit. The identities
```math
 b(1-T)=(1-T)b',\qquad b'M=Mb,\qquad b's+sb'=1
```
follow by grouping consecutive mergers before and after rotation. They hold without requiring the total twist to be one. Thus $`F=(1-T)sM`$ satisfies $`bF+Fb=1-T^{n+1}`$, using the operators for the respective lengths. On the first factor in total degree $`V_1`$, division by $`1-u`$ gives a contraction.

The unnormalized twisted Hochschild complex of the tensor product in total degree $`V`$ is the diagonal of the two simplicial modules in degrees $`V_1,V_2`$. The faces are the mergers just described without the alternating signs, and degeneracies insert units after the indicated slot. The last face uses the automorphism. The simplicial identities follow from associativity, multiplicativity of the automorphism and the unit. By [Weibel, Eilenberg–Zilber Theorem 8.5.1](https://math.mit.edu/~hrm/palestine/weibel/08-simplicial_methods_in_homological_algebra.pdf#page=23), the homology is that of the total tensor complex. That complex is contractible by the contraction on the first factor. Flatness is unnecessary here.

In the full degree $`V`$ we have $`T^{n+1}=1`$. Use the first quadrant double complex with columns alternately $`b`$ and $`-b'`$, starting with $`b`$ in column zero, and horizontal maps to the left alternately $`1-T`$ and $`M`$, starting with $`1-T`$ into column zero. The identities above give anticommutation. Every column is acyclic. Each horizontal row is exact away from column zero by the averaging projection $`M/(n+1)`$ for the finite cyclic action. Row homology at column zero gives the cyclic quotient with differential $`b`$, so it too is acyclic. The positive part is a direct summand as a complex. Products of nonempty slots cannot produce an empty slot, and the only terms that can remove the last empty slot of a word cancel against each other in the cyclic quotient. For the latter assertion rotate it to put that unit first and compare the first and last faces. This proves the lemma.

## The resolution

Let $`R`$ now be the polynomial ring on all the vertex variables, and for balanced $`U`$ take the component $`B_U`$ to be $`S_U`$ extended by the unused variables, an $`R`$-module. Use $`B_\varnothing=R`$ and zero components for unbalanced subsets. Multiplication on disjoint balanced components is multiplication by $`P_{UW}`$ after multiplying polynomial representatives. This is well-defined. An internal forbidden set on $`U`$ remains forbidden in the union, and an internal forbidden set on $`W`$ becomes forbidden on adjoining $`U`$. In each case the larger product (1) divides the smaller product times $`P_{UW}`$. Associativity follows from factorization over disjoint sets.

Use the twist $`\tau(U)=\xi^{-d(U)}`$. On the positive cyclic complex in total degree $`V`$, a term on $`r=n+1`$ blocks is the tensor product over $`\mathbb C`$ of the $`S_{U_i}`$, with the cyclic relation above. Indeed over $`R`$ the internal ideals on the disjoint components are added. Shift the degree up by
```math
 \sum_{i\lt j}c\,d(U_i)d(U_j).
```
The differential is then homogeneous of degree zero. In degree one its two terms are multiplication by $`P_{U,U^c}`$ and by $`-\xi^{d(U)}P_{U^c,U}`$. Its degree-zero homology is (2). We show exactness in positive degrees without using the stack character formula.

First remove the common translation variable, the mean of all coordinates. All the relations, shifts and differentials are independent of this variable in difference coordinates. Work over the polynomial ring on the remaining coordinates. We show that all homology is supported at the origin.

Localize at a closed point other than the origin. Group the vertices according to equality of their coordinate values there, giving at least two nonempty classes. For a balanced component $`U`$ to survive, its intersection with each class must be balanced. Otherwise some class has a strict excess of sources within $`U`$, and the corresponding forbidden product is a unit. When the intersections are balanced, the localized internal ideal is precisely the sum of the internal ideals on these intersections. Indeed a forbidden set has an excess in at least one class. Conversely for a forbidden set confined to one class the extra outgoing factors in (1) are units. This argument applies also when the common translation variable has been removed. In particular if a full class is unbalanced the complex is zero.

Write $`P^*_{UW}`$ for the product restricted to pairs in different classes, a unit here. Change coordinates on ordered tensors by multiplying by
```math
 \prod_{i\lt j}P^*_{U_i U_j}.
```
This turns internal mergers into multiplication using only the factors within each class. Rotating the last slot $`U`$ to the front changes its twist to
```math
 \tau'(U)=\xi^{-d(U)}P^*_{U,U^c}/P^*_{U^c,U}.                \tag{3}
```
Indeed the ratio of the new coordinate factors is the displayed ratio of products. The same change works for the last merger. The twist (3) is multiplicative on disjoint sets, since the two mutual products cancel. Thus the new complex comes from the tensor product, over the localized base, of the algebras for the different classes, each extended by the unused variables and with the indicated twist.

For a full class $`E`$ put $`e=d(E)`$. At the chosen point the ratio in (3) is $`(-1)^{ce(g-e)}`$: for each other class the same number of arrows occurs in the two directions of comparison and the differences are opposite. Hence $`\tau'(E)`$ has value $`\zeta^{-e}`$, since $`ce(g-e)\equiv c(g-1)e`$ modulo two. As $`0\lt e\lt g`$, this is different from one. Apply the cyclic chain lemma with that class as first factor and the others grouped together. Exactness at the chosen point follows.

Finally, at the origin the module of chains in degree $`n`$ has depth at least $`n`$ when nonzero. Each ordered partition with $`n+1`$ blocks has $`n+1`$ free translation variables before normalization, leaving $`n`$ independent free variables afterwards. The cyclic action on ordered partitions is free, so we may select one order per orbit when considering modules over the base. The complex is finite since $`n+1\le g`$. Each homology module is finitely generated and supported at the origin, hence has finite length there. Starting at the top positive degree, a module of positive depth has no nonzero submodule of finite length. Thus the top differential is injective. By the depth lemma its cokernel in the next module has depth at least the next degree. Continuing down to degree one kills every positive homology module. Reinstating the common translation variable gives the claimed resolution.

## The Euler characteristic

For clarity, the assumed stack formula for each $`S_U`$ sums over partitions of $`U`$ into balanced blocks. A block $`E`$ gives the graded representation
```math
 W_E=IH^*(X_E)\otimes\mathbb C[z_E]
```
with a free variable of degree one, and the shift for a partition is the sum of $`c\,d(E)d(F)`$ over unordered block pairs. A permutation of equal blocks acts with the extra sign of the permutation raised to $`c\,d(E)^2`$. Thus one may order the tensor factors of a partition using the sign $`(-1)^{c\,d(E)d(F)}`$ for interchanging two factors. This is a convention for comparing orderings, equivalent to assigning parity $`c\,d(E)`$ to each block for this purpose. For stabilizers it gives precisely the stated block sign.

Expand each chain module by this formula. One can select equivariant graded isomorphisms for each size and transport them along bijections of the labels, since the acting groups are finite and every graded piece is finite-dimensional. This uses no compatibility of those isomorphisms with the differential. The expansion indexes a fine balanced partition $`\mathcal P`$ of $`V`$ with its blocks grouped into a coarser cyclically ordered partition. All shifts add to the single shift for $`\mathcal P`$, since every pair of fine blocks is counted once.

Fix $`\mathcal P`$ and use the ordering convention above to identify its tensor of $`W_E`$ independently of the grouping. Moving the last coarse block of size $`d`$ to the front gives the sign $`(-1)^{cd(g-d)}`$ in those identifications. Therefore the factor $`\xi^{-d}`$ in the cyclic relation becomes just $`\zeta^{-d}`$, leaving the ordinary chain sign $`(-1)^n`$. The remaining grouping spaces have a simple description. Use one square-zero variable for each fine block, with distinct variables commuting, and twist each variable by $`\zeta^{-d(E)}`$. Take the positive cyclic chains in the degree using each variable once. Products of disjoint monomials are their union, and the resulting spaces with their permutation actions are exactly the grouping spaces.

If there is more than one fine block, these spaces have zero alternating character by the cyclic chain lemma, separating one fine block from the rest. Its twist is different from one. The differential on these grouping spaces commutes with the stabilizer of the fine partition, so the cancellation holds equivariantly, including after tensoring with the common shifted factor and summing over the orbit. For a single fine block the only term is $`W_V`$ in degree zero. The resolution therefore gives exactly the character in the theorem.

## Application

In the [current algebra argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/currents.md), the coprimality requirement can be dropped. In fact (2), after removing the common mean, is a graded quotient of the permutation polynomial ring, and the intersection cohomology character obeys the same numerical hard Lefschetz and duality inequalities with a permutation-invariant ample class. The proof applies without change for either input of type zero. The case of two sign twists with larger multiplicities on both sides remains.
