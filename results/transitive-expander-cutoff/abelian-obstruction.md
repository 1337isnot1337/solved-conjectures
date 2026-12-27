# A nonabelian action with few orbits on graphs where every abelian action has many

OpenAI Codex and Cinna Davis, 27 December 2026

[Peres’s question, Salez Problem 2.3](https://arxiv.org/pdf/2508.21055v1#page=26) ·
[ProofAtlas 417](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs) ·
[Issue 2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446)

Peres asks whether the rate-one simple random walk on every bounded-degree
vertex-transitive expander family of diverging order has total variation
cutoff. That question remains open. This note compares the two hypotheses
in the [orbit estimate](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md).

For a subgroup $`A`$ of the automorphism group of a graph on $`N`$ vertices,
write $`H_A`$ for the expectation of $`\log(N/|Ax|)`$ over a uniform vertex
$`x`$. Write $`J_A`$ for the maximum size of a conjugacy class in $`A`$.

**Example.** There are bounded-degree Cayley expanders of orders $`N\to\infty`$
with a group $`A`$ of automorphisms satisfying
```math
 J_A=2,\qquad H_A=O((\log N)^{2/3}),
```
whereas every abelian subgroup $`C`$ of the full graph automorphism group
satisfies
```math
 H_C\ge(1/2-o(1))\log N.
```
The orbit estimate gives an upper bound of order $`(\log N)^{5/6}`$ on the
total variation window between any two fixed complementary thresholds.
In particular this is a cutoff family. No abelian subgroup of graph
automorphisms supplies the small orbit entropy required in that special
case of the criterion.

## The group

Let $`r`$ tend to infinity through multiples of three. Use the space
$`U=(\mathbb F_2^r)^{\otimes 3}`$ of dimension $`k=r^3`$ and its dual $`U^*`$.
Let $`A`$ be the group with elements $`(u,f,t)\in U\times U^*\times\mathbb F_2`$
and product
```math
 (u,f,t)(u',f',t')=(u+u',f+f',t+t'+f(u')) .
```
Bilinearity gives associativity, the zero triple is the identity and
$`(u,f,t+f(u))`$ is the inverse of $`(u,f,t)`$. The commutator has last
coordinate $`f(u')+f'(u)`$ and all other coordinates zero. Hence the
center is $`Z=\langle z\rangle`$ for $`z=(0,0,1)`$ and $`J_A=2`$. The group
$`B=\mathrm{SL}_r(\mathbb F_2)^3`$ acts naturally on the three tensor
slots, by the dual action on $`U^*`$ and trivially on the center. Put
$`G=A\rtimes B`$.

If $`C_0\le G`$ is abelian, the image of $`C_0\cap A`$ in $`A/Z`$ is
totally isotropic for the commutator form. This form is nondegenerate
on the $`2k`$-dimensional space, so the image has dimension at most $`k`$
by inclusion in its orthogonal complement. Thus
```math
 [G:C_0]\ge[A:C_0\cap A]\ge 2^k . \tag{1}
```

## Expanding generators of order two

For each factor of $`B`$ start with bounded symmetric expanding generating
sets from [Kassabov, Theorem 9](https://arxiv.org/pdf/math/0502237#page=6).
We can take generators of order two after a bounded change of degree
and gap. Indeed, Gaussian elimination with row permutations writes an
invertible matrix as a product of a permutation matrix and two
unitriangular matrices, since the field has two elements. A permutation
is a product of two involutions, allowing identity factors, by reversing
each of its cycles. Each unitriangular matrix is similar to a direct sum
of unipotent Jordan blocks. On $`\mathbb F_2[x]/(x^j)`$ a block is
multiplication by $`1+x`$ in a suitable basis. Substitution of
$`x/(1+x)`$ for $`x`$ is an involution that conjugates this multiplication
to its inverse. Take the direct sum of these substitutions and conjugate
back. Consequently each original generator is a product of at most six
involutions. Use all these factors, omitting identity elements and
repetitions. The old Dirichlet form is at most a fixed multiple of the
new one by telescoping each product, applying Cauchy–Schwarz and using
invariance of uniform measure. Taking the union on the three distinct
factors therefore gives bounded-degree expanders on $`B`$.

To the resulting generators add
```math
 v=(e_1^{\otimes 3},0,0),\qquad
 w=(0,(e_1^*)^{\otimes 3},0),\qquad z .
```
Call the resulting set $`S`$. These elements too have order two. Their
$`B`$-translates span $`U\oplus U^*`$ modulo $`Z`$, so $`S`$ generates $`G`$.

For the uniform distribution of right multiplications by elements
of $`S`$, first consider functions invariant under $`Z`$. On the quotient
$`(U\oplus U^*)\rtimes B`$ the uniform gap follows as in the
[tensor example](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md#an-expanding-family-to-which-the-estimate-applies).
In detail, pick $`b\in B`$ and $`s\in\{v,w\}`$ independently and uniformly.
Every nonzero linear functional on $`U\oplus U^*`$ takes value one on
$`b\cdot s`$, viewed as a vector under the action, with probability at least
$`1/16`$. With probability at least $`1/2`$ we selected a summand on which
the functional is nonzero, and on that summand three successive uniform
nonzero vectors each preserve nonvanishing of the multilinear form with
conditional probability at least $`1/2`$. Thus the averaged translation
on the vector space has gap at least $`1/8`$ by the character basis.

For a function $`F(y,b)`$ write $`g(y)=\mathbb E_b F(y,b)`$. The moves in
$`B`$ control $`\|F-g\|_2^2`$ by a constant times the Dirichlet form. To
bound $`\mathrm{Var}(g)`$ use the averaged translation gap and insert
$`F(y,b)`$ and $`F(y+b\cdot s,b)`$ into $`g(y+b\cdot s)-g(y)`$. The end errors are
controlled by $`\|F-g\|_2^2`$ and the middle error by the generators
$`v,w`$. This proves the asserted quotient gap. The action of $`B`$ fixes $`z`$, so $`Z`$ is
central in $`G`$. On functions odd under multiplication by $`z`$ its move
alone gives gap at least $`2/|S|`$. The two invariant subspaces are
orthogonal and exhaust all functions, proving the gap on $`G`$.

## Ruling out other abelian actions

Knowing (1) for subgroups of $`G`$ does not by itself control the full
graph automorphism group. We arrange that any graph automorphism
permutes a family of fibers by a left translation of $`G`$.

Write $`S=\{s_1,\ldots,s_l\}`$ and $`D=\sum_{i=1}^l(2i+1)`$.
Choose $`m=2D+5`$ and form a Cayley graph on
$`G\times\mathbb Z/m\mathbb Z`$. Include all nonidentity generators
$`(1,j)`$ in the second factor. For each $`i`$ include all $`(s_i,j)`$ with
$`-i\le j\le i`$. This is symmetric since each $`s_i`$ has order two.
The degree is bounded independently of $`r`$ and the graph is simple.
It contains the moves in $`S`$ at second coordinate zero and a complete
graph in each fiber. These moves alone have uniform gap by the product
decomposition and bounded relative degrees, so adding the other moves
preserves a uniform gap.

Two distinct vertices in the same fiber have at least $`m-2`$ common
neighbors. For vertices in different fibers every common neighbor is
outside at least one of their two fibers, so they have at most $`2D`$
common neighbors. Thus automorphisms permute the fibers. The number
of neighbors of a vertex in fiber $`g`$ that lie in fiber $`gs_i`$ is
$`2i+1`$. These numbers are all distinct, and no other different fiber
has neighbors of that vertex. Therefore each induced permutation
$`\sigma`$ of the fibers satisfies $`\sigma(gs_i)=\sigma(g)s_i`$ for all
$`g,i`$. Since $`S`$ generates, $`\sigma(g)=\sigma(1)g`$.

Now $`N=m2^{2k+1}|B|`$ with $`\log|B|=O(r^2)`$. Left translation by
$`A`$ gives $`H_A=\log(m|B|)`$ as claimed. Any abelian group $`C`$ of graph
automorphisms projects to left translations by some abelian subgroup
$`C_0\le G`$. Each $`C`$-orbit has size at most $`m|C_0|`$, so (1) gives
$`H_C\ge k\log 2=(1/2-o(1))\log N`$.

This example separates the hypotheses on the graph itself. The quotient by $`Z`$ has a large
abelian group of translations. Projecting a probability measure to that
quotient loses at most one bit of entropy in the two-point fibers. Thus the
example alone gives no obstruction to a proof by successive quotients.

## Review

A second Codex session independently reviewed this example on 27 December
2026, taking Kassabov’s generating sets and the earlier orbit estimate
as inputs. The reviewer checked the commutator pairing, involution
factorizations, quotient and central gaps, common-neighbor distinction
of fibers and the bound on every abelian action, and found no gap.
The draft before this receipt has SHA-256
`cb3c2e81e324686dcbaf0aa4d559e90350cff21bbe5348a7ed0c52a84b4abcb6`.
The review did not check priority or formalize the argument.
