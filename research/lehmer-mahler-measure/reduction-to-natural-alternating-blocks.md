# Reduction of Lehmer's conjecture to natural alternating blocks

Use norm descent to replace a nontorsion algebraic unit by a reduced one of no greater Mahler measure. For a reduced unit of degree $`n`$, form the multiplicative group of its conjugates modulo torsion, tensor with $`\mathbb Q`$, and let $`\Omega`$ be the rational lines represented by the conjugates. Write $`H`$ for their transitive Galois permutation group and $`r=|\Omega|`$. Then $`n/2\le r\le n`$, and each line has at most two conjugates above it. [Descent and height inequality](mahler-gap-for-solvable-splitting-fields.md).

If Lehmer's conjecture fails, there is a sequence of reduced units with $`n\to\infty`$ and $`\log M\to0`$. For **every** inclusion-minimal nonsingleton block $`B`$ on such a sequence, the group induced by its setwise stabilizer must contain the alternating group in its natural action on $`B`$, for all sufficiently large $`n`$. Moreover,
```math
|B|\gg \frac{n}{(\log M)^2(\log(3n))^{212}} .
```
A uniform gap for reduced units with such natural alternating blocks would therefore prove the unrestricted conjecture. The block can be a proper subset of the conjugate lines. The natural symmetric action on the reciprocal pairs of a Salem number is one genuine remaining case.

## From a permutation orbit to height

Write $`b=|B|`$ and $`P`$ for the permutation group induced on $`B`$. It is primitive, because its proper blocks would also be blocks for $`H`$. An ordered tuple of $`k`$ independent lines with local $`P`$-orbit size $`u`$ has a lift to multiplicatively independent conjugates generating a field of degree $`N\le2^k(r/b)u`$. Amoroso and David give
```math
\log M \ge c_k n N^{-1/k}(\log(3N))^{-A_k}.
```
Thus a local orbit $`u\ll b^{k-\delta}`$ for fixed $`k,\delta>0`$ with $`k-\delta\ge1`$ forces $`\log M\gg n^{\delta/k}/(\log(3n))^{C_k}`$. Any two distinct lines are independent. In particular it suffices for an orbit under a first-point stabilizer on other points (a suborbit) to have size $`O(b^{3/4})`$. Bounded $`b`$ also suffices. If $`|P|\le b^a`$ for fixed $`a`$, the rank alternatives give $`\log M\gg_a\sqrt n/(\log(3n))^{C(a)}`$. The subgroup preserving the block acts on its integral lattice of conjugate vectors, and a finite subgroup of $`\mathrm{GL}_u(\mathbb Z)`$ injects modulo three. Thus $`b`$ is bounded at bounded rank. [Block and rank argument](mahler-gap-for-solvable-splitting-fields.md#the-primitive-action-on-a-smallest-block). [Amoroso and David, Theorem 1.6](https://doi.org/10.1515/crll.1999.058).

We exclude every primitive action other than the natural alternating and symmetric groups. We use the O'Nan–Scott theorem for the permutation structure and the classification of finite simple groups in the almost simple case. [Liebeck, Praeger and Saxl, *On the O'Nan–Scott theorem for finite primitive permutation groups*](https://doi.org/10.1017/S144678870003216X).

## Regular normal groups, product actions and diagonal actions

If a normal subgroup acts regularly on $`B`$, it gives $`B`$ the structure of a group torsor. In group coordinates the operation $`F(x,y,z)=xy^{-1}z`$ is preserved by $`P`$: the normalizer acts by translations and automorphisms. It suffices for this to hold for a transitive subgroup of index two, at a cost of at most two in orbit sizes.

Choose an affine chart for the finitely many real projective points in $`B`$ by normalizing a nonvanishing real linear functional to one on their lines. If the homogeneous rank is at most four, the lattice bound applies. Otherwise the affine dimension is at least four. The ordinary-plane theorem gives three points $`x,y,z`$ spanning an affine plane containing exactly those three labels. If $`F(x,y,z)=y`$, then $`z=yx^{-1}y`$ is determined by $`x,y`$, and the independent triple has orbit $`O(b^2)`$. Otherwise $`F`$ is distinct from all three: equality to $`x`$ would give $`y=z`$, and equality to $`z`$ would give $`x=y`$. It is outside the plane. These four lines are independent and the fourth point is determined by the first three, giving orbit $`O(b^3)`$. This covers affine type, twisted wreath type, and both regular holomorph types. [Bonnice–Edelstein ordinary-flat theorem in the form of Theorem 6.2](https://eccc.weizmann.ac.il/report/2009/032/download/).

In a subgroup of a product action on $`b=h^\ell`$ labels with $`h,\ell\ge2`$, use a pair differing in just one coordinate. Its subdegree is at most $`\ell(h-1)=O(b^{3/4})`$, since $`h\le\sqrt b`$ and $`\ell\le\log_2 b`$. This covers product action and compound diagonal type.

In simple diagonal type the labels are cosets of a full diagonal subgroup of $`T^j`$ for a nonabelian simple group $`T`$, and $`b=|T|^{j-1}`$. The stabilizer of the identity coset acts by simultaneous automorphisms and permutations of factors. For $`j\ge3`$, cosets represented by tuples with just one nonidentity coordinate form an invariant set of size at most $`j(|T|-1)=O(b^{3/4})`$. For $`j=2`$ the labels identify with $`T`$. The subgroup preserving both factors individually has index at most two, is transitive, and normalizes a regular copy of $`T`$. The torsor proof applies.

## Almost simple groups with alternating socle

Let the socle be $`A_m`$. Bounded $`m`$ gives bounded $`b`$, so take $`m`$ sufficiently large. Then $`P`$ is $`A_m`$ or $`S_m`$ as an abstract group. Except in the natural action, its primitive degree satisfies $`b\gg m^2`$. Here is the small-index argument. Its point stabilizer is maximal in $`P`$. If intransitive on the natural letters, it must be the stabilizer of a $`j`$-subset, with $`1\le j\le m/2`$, and $`j\ge2`$ gives index at least $`\binom m2`$. If transitive and imprimitive on the letters, it preserves a partition into blocks of equal size $`a`$, with $`2\le a\le m/2`$. The number of such partitions is at least $`\binom{m-1}{a-1}`$ for $`a\ge3`$ by choosing the block of the first letter, and at least $`(m-1)(m-3)`$ for $`a=2`$. The alternating group is transitive on these partitions because the stabilizer contains an odd permutation in one block. If the point stabilizer is primitive on the letters, Bochert's bound gives index at least $`\lfloor(m+1)/2\rfloor!/2`$ unless it contains $`A_m`$, which would contradict faithfulness. [Small-index subgroups, Dixon and Mortimer, Chapter 5](https://doi.org/10.1007/978-1-4612-0731-3).

Choose a seven-cycle $`g`$ on the natural letters. It moves a label in the faithful $`b`$-point action, giving an orbit $`O`$ of length seven under $`\langle g\rangle`$. The preimage of this cyclic group in the block stabilizer acts linearly on the rational span of the conjugate lines in $`O`$. Its finite linear image surjects onto the cyclic permutation action on $`O`$, so its order is divisible by seven. By Cauchy's theorem it contains an order-seven rational matrix. Its minimal polynomial contains $`\Phi_7`$, forcing rank at least six. Choose six independent labels in $`O`$. They are determined by one label and specified powers of $`g`$. Their local orbit size is at most $`b`$ times the number of conjugates of $`g`$, hence at most $`b m^7\ll b^{9/2}`$. The height bound applies with $`k=6`$ and $`\delta=3/2`$. This leaves only the natural action.

## Almost simple groups of large classical rank

Let the socle $`T`$ be a finite simple classical group of natural dimension $`d`$ over a field of size $`q`$ (or $`q^2`$ for a unitary group). Fix $`k\ge2`$ temporarily and put $`s=3+\lceil2\log_2(k+1)\rceil`$. First suppose $`d\ge12s+24`$.

For $`j=s`$ and $`j=\lfloor d/3\rfloor`$, the socle contains a copy $`K_j`$ of $`\mathrm{SL}_j(q)`$ acting identically outside a direct summand of dimension at most $`2j`$. In the linear group use a diagonal block. In the other classical families choose $`j`$ hyperbolic pairs and use $`A`$ and its inverse transpose on the two isotropic spaces. Entries in $`\mathbb F_q`$ work for the unitary involution as well. Such pairs exist since the Witt index is at least $`\lfloor d/2\rfloor-1`$. The embedded special linear group is perfect, so its image lies in the derived isometry group. It fixes a nonzero complementary space pointwise, so passage to the simple projective group is injective on this copy. The odd-dimensional orthogonal group in characteristic two can also be treated in its symplectic model.

Any nontrivial complex representation of $`K_j`$ has dimension at least $`q^{j-1}-1`$ for $`j\ge3`$. The subgroup of last-column translations is the additive group of $`\mathbb F_q^{j-1}`$. Its conjugates generate $`\mathrm{SL}_j(q)`$ by elementary matrices, so at least one nontrivial character occurs. The upper-left $`\mathrm{SL}_{j-1}(q)`$ permutes all those characters transitively, using the field trace pairing to identify the character group with the dual space. Every one therefore occurs. Applied at $`j=\lfloor d/3\rfloor`$ to the faithful permutation representation on $`B`$, this gives $`b\ge q^{\lfloor d/3\rfloor-1}-1`$, hence $`q^d\le b^{C_0}`$ for an absolute $`C_0`$.

Take $`K=K_s`$ and a label $`x`$ moved by $`K`$. On its orbit $`O=Kx`$, we need the **rank of the root vectors**, although $`P`$ acts initially only on their lines. Average an inner product on the real vector space of all root vectors over the finite splitting group. Send each line to its orthogonal rank-one projector. The block stabilizer acts on the projectors by conjugation, and its kernel on the labels fixes every projector. Thus $`K`$ acts genuinely and nontrivially on the real span of the projectors for $`O`$. If the original vectors over $`O`$ span dimension $`l`$, their projectors lie in a space of symmetric operators of dimension $`l(l+1)/2`$. Complexifying and applying the last-column bound gives
```math
l(l+1)/2\ge q^{s-1}-1>k(k+1)/2 .
```
Real rank equals rational rank for the rational root vectors. Choose $`k`$ independent labels $`g_1x,\ldots,g_kx`$ in $`O`$, with $`g_i\in K`$.

Their images under $`h\in P`$ are determined by $`hx`$ and the conjugation map $`g\mapsto hgh^{-1}`$ on $`K`$. To count these maps, realize the support of $`K`$ by an inclusion matrix $`i`$ of width $`u\le2s`$ and a coordinate projection $`p`$ with $`pi=I`$, using its fixed complement. Every supported element is $`I+i(A-I)p`$. For conjugation by a matrix $`h`$ lifting an element of $`T`$, the pair $`(hi,ph^{-1})`$ determines all images. There are at most $`(q^2)^{2du}\le q^{8ds}`$ pairs. Passing to projective matrices only decreases the count. The outer factor contributes at most $`|\mathop{\mathrm{Out}}(T)|\ll\log |T|\ll d^2\log(2q)`$. [Kohl's outer automorphism bound](https://stefan-kohl.github.io/preprints/outbound.pdf).

The local orbit of the chosen labels has size at most $`b\,q^{8ds}|\mathop{\mathrm{Out}}(T)|\le C b^{C_1s}`$ with an absolute $`C_1`$. Choose $`k`$ once and for all large enough that $`C_1s<k/2`$. The height bound gives a positive power of $`n`$ uniformly in $`d,q`$ and the choice of faithful action.

## Bounded rank and the remaining block

The preceding choice of $`k`$ fixes the dimension cutoff absolutely. In the almost simple case with bounded classical dimension, exceptional Lie type, or sporadic socle, the theorem of Babai, Cameron and Pálfy gives $`|P|\le b^a`$ for a fixed exponent $`a`$. Its full statement permits varying field sizes: it bounds alternating degrees and natural dimensions of classical composition factors. The quotient by the socle lies in its solvable outer automorphism group. Accidental isomorphisms in these remaining families have bounded alternating degrees and bounded classical dimensions. The polynomial-order block argument applies with a separate fixed choice of tuple size. [Babai, Cameron and Pálfy, primary theorem](https://doi.org/10.1016/0021-8693(82)90323-4).

This exhausts the primitive types. In every excluded case the estimates have fixed constants. In particular $`\log M\gg n^{1/8}/(\log(3n))^C`$ with an absolute $`C`$ whenever there is a minimal nonsingleton block with an excluded action and $`n\ge3`$. Thus along a reduced sequence of growing degree and bounded measure, eventually **every** such block has natural alternating or symmetric action.

Finally, even on the surviving block, any pair of distinct labels has joint field degree at most $`4r(b-1)`$. The two-height inequality has exponent $`212`$ on the logarithm in the product of the two heights. Since $`r\le n`$,
```math
(\log M)^2\gg\frac{n}{b(\log(3n))^{212}} .
```
This proves the claimed block-size bound. Nonunit factors of positive measure already have measure at least two. Multiplicativity and norm descent finish the reduction for arbitrary integer polynomials. The field-independent gap on the surviving blocks remains unproved. [The fixed-tuple obstruction for products of Salem conjugates](mahler-gap-for-solvable-splitting-fields.md#exact-degrees-and-heights-of-salem-monomials-in-the-natural-alternating-action).
