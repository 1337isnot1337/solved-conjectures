# A quotient for three equal blocks

This note constructs a graded permutation representation with the intersection cohomology character for a thin complete bipartite quiver with three sinks. It is a step in [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). The proof assumes the graded stack character formula in [Mıhcı, Section 5](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex), including its rule for the action on the multiplicity spaces. We use complex coefficients and grade by half the cohomological degree.

Let $`L`$ be positive and even. Use $`N=3L`$ sources and three sinks, $`k\ge1`$ arrows per pair, dimension one everywhere, and slope equal to the proportion of sources. Put $`h=kL`$ and $`G=S_N\times S_3`$. A block is balanced if it has $`L`$ sources per sink. A *small block* has one sink and $`L`$ sources. Keep the scalar variable for the moment.

For every union of vertices $`V`$ that is balanced, use the polynomial ring on its source and sink variables $`x_i,y_j`$ modulo the products
```math
 \prod_{i\in I,\ j\notin J}(x_i-y_j)^k,
 \qquad |I|>L|J|.                                           \tag{1}
```
Here $`I,J`$ are sets of sources and sinks in $`V`$ and the product stays inside $`V`$. Denote this graded algebra by $`S_V`$. It is the equivariant cohomology of the semistable locus with all vertex scalars, by [Franzen and Reineke, Theorem 5.1](https://arxiv.org/pdf/1512.03748#page=6) and localization for the union of forbidden coordinate subspaces, as in the [two-block calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/equal-slopes.md). Use $`S`$ for the full algebra and write
```math
 S_{A|B}=S_A\otimes S_B,\qquad S_{A|B|C}=S_A\otimes S_B\otimes S_C .
```
These are quotient rings under restriction to a balanced partition. Indeed some block of the partition must have a strict excess in any forbidden set, and the product (1) includes its internal forbidden product.

For two disjoint blocks set
```math
 P_{AB}=\prod_{i\text{ source in } A,\ j\text{ sink in }B}
           (x_i-y_j)^k .
```
Multiplication by $`P_{AB}`$ gives a well-defined map $`S_{A|B}\to S_{A\cup B}`$, with the appropriate degree shift. For an internal forbidden set in $`A`$, use that set unchanged in the larger block. For one in $`B`$, adjoin all of $`A`$. In each case the larger forbidden product divides the original product times $`P_{AB}`$. The same observation applies to the reversed order.

Choose a primitive cube root of unity $`\zeta`$. For each small block $`A`$ put
```math
 q_A=P_{A,A^c}-\zeta P_{A^c,A}.
```

**Proposition.** The quotient
```math
 S/(q_A:\ A\text{ small})
```
has the graded $`G`$-character of intersection cohomology of the projective semistable moduli space tensored with one polynomial variable of degree one fixed by $`G`$. Setting the mean of the sink variables to zero removes that variable. We assert an equality of characters only.

## Relations among the generators

Consider the map
```math
 \Phi:\bigoplus_{A\text{ small}} S_{A|A^c}\longrightarrow S,
 \qquad (f_A)\longmapsto\sum_A q_A f_A,                     \tag{2}
```
with degree shift $`2h`$ on each summand. Its image is the ideal in the proposition. Each partition into three small blocks $`A,B,C`$ gives two families of relations, with coordinates in the summands indexed by $`A,B,C`$ in that order.
```math
 u=(P_{BC},\zeta P_{CA},\zeta^2 P_{AB}),\qquad
 v=(P_{CB},\zeta^2 P_{AC},\zeta P_{BA}).                    \tag{3}
```
They are multiplied by arbitrary elements of $`S_{A|B|C}`$, with degree shift $`3h`$ in (2). The multiplication maps are well-defined by the preceding observation. The six products in each relation cancel in pairs because $`\zeta^3=1`$. We show that these families form the direct sum of the entire kernel.

Fix one such partition and restrict to $`R=S_{A|B|C}`$. In a relation (2), any $`q_E`$ with $`E`$ outside these three blocks vanishes in $`R`$. Indeed some intersection of $`E`$ with a block has a strict excess and some has a strict deficit. The two directions of the cut therefore both contain an internal forbidden product. Likewise a family from a different three-block partition restricts to zero in the relevant coordinates. If there is a common small block, the two other blocks of that family cut across the two remaining blocks, giving an internal forbidden product in either orientation.

In $`R`$ write $`z_A,z_B,z_C`$ for the three sink variables. The ring is a polynomial ring in them over the finite-dimensional algebra on differences between each source and the sink of its block, with the $`k`$-th power of every such difference zero. Let $`\mathfrak n`$ be the ideal of these differences. Form the matrix with columns $`u,v`$. Its cross product is
```math
 u\times v=-\zeta(q_A,q_B,q_C).
```
Modulo $`\mathfrak n`$ the first minor, up to nonzero scalar, is
```math
 (z_A-z_B)^h(z_A-z_C)^h ,
```
and the others are the analogous products. Here $`P_{AB}`$ reduces to $`(z_A-z_B)^h`$, and $`h`$ is even. The three minors have no common irreducible factor in the polynomial ring on the sink variables.

It follows over that polynomial ring that every relation on the three minors is a unique linear combination of the two columns. Indeed over the fraction field the columns give a basis of the kernel. For each irreducible polynomial some minor is a unit after localization at the corresponding prime, so the two coefficients have no pole there by solving the corresponding two equations. Unique factorization makes both coefficients polynomials. This exactness lifts to $`R`$ by successive powers of $`\mathfrak n`$. In each quotient $`\mathfrak n^i/\mathfrak n^{i+1}`$ one has copies of the polynomial calculation. Subtract the resulting multiples of the columns and proceed to the next power. The same argument with the first nonzero power proves independence, since $`\mathfrak n`$ is nilpotent.

Thus for every three-block partition we may subtract the two families with the coefficients just found. These subtractions do not interfere with one another. They leave a relation in which each $`f_A`$ vanishes on every refinement of $`A|A^c`$ into three small blocks.

Restrict now to $`S_{A|A^c}`$ for a fixed $`A`$. A term with small block $`E\ne A`$ vanishes unless $`E`$ is contained in $`A^c`$, by the internal excess and deficit argument. In that remaining case put $`F=A^c\setminus E`$. The two terms of $`q_E`$ have factors $`P_{EF}`$ and $`P_{FE}`$ respectively. Since $`f_E`$ restricts to zero in $`S_{A|E|F}`$, both products vanish in $`S_{A|A^c}`$ by the multiplication observation. Thus $`q_A f_A=0`$ there.

The element $`q_A`$ is a non-zero-divisor in $`S_{A|A^c}`$. Translate all variables in $`A`$ relative to those of $`A^c`$, using the sink of $`A`$ as the free translation variable and the differences to it as the other variables in $`A`$. The internal relations involve only differences. As a polynomial in that free variable $`q_A`$ has degree $`2h`$ and leading coefficient $`1-\zeta`$, a unit. This proves $`f_A=0`$ and finishes the kernel calculation.

## Characters

For a fixed three-block partition the coefficient space of the two families (3) is the standard representation of permutations of the blocks. A cyclic permutation has the two nontrivial cube roots as eigenvalues, while a transposition interchanges the two lines. Internal source permutations preserve the formulas. Consequently the kernel contributes one copy of $`S_{A|B|C}`$ shifted by $`3h`$ tensored with this standard representation, for each partition, with $`G`$ permuting partitions.

Compare with the assumed decomposition of the full stack character. The summand for a partition is the product of the intersection cohomologies of the blocks and one polynomial variable per block, shifted by the sum of the numbers of arrows from the sources of one block to the sinks of the other over unordered block pairs. The same number occurs in either direction. There is no block interchange sign here since $`h`$ is even.

Apply this formula also to the source of (2). For a given small $`A`$ the single-block parts on $`A`$ and $`A^c`$ give exactly the contribution of $`A|A^c`$ in the full stack, with shift $`2h`$. The other terms of the source give, for each partition into three small blocks, three copies of $`S_{A|B|C}`$ with shift $`3h`$. The copies are permuted according to which block was chosen first. Subtracting the kernel removes the standard summand of that permutation representation. What remains is precisely one copy, as required for the full stack. Thus the image of (2) has exactly the character of all nonsingle partitions. This proves the proposition.
