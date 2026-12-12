# Integral boundary points of Salem trace permutohedra in alternating blocks

Let $`\lambda>1`$ be a Salem number of degree $`2n`$, $`H=\log\lambda`$, $`F=\mathbb Q(\lambda+\lambda^{-1})`$ and $`x=\lambda^k+\lambda^{-k}`$. Write $`P_k`$ for the permutation hull of the real embedding vector of $`x`$. Fix a ceiling on $`\lambda`$. For all sufficiently large $`n`$ there is a transitive system of $`q=n/b`$ blocks of trace embeddings with independent natural alternating groups on the blocks, and $`b\gg n/\log^{26}(3n)`$. This follows from the bounded-measure alternating-block theorem and its off-diagonal subdegree estimate. Each Salem power retains this embedding action: the distinguished conjugate of its trace is attained only at the distinguished place of $`F`$. [Independent alternating actions and subdegrees](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md#the-least-denominator-in-all-trace-degrees).

For **every positive power with $`kH\le b/1024`$**, the only integer of $`F`$ on the relative boundary of $`P_k`$ is the native point $`x`$. More generally the only integer on the relative boundary of $`mP_k`$ is $`mx`$ for every positive integer $`m`$ satisfying
```math
 8m\,\frac{n\log(4b)+2(b-1)\log(x+2)}
            {q(b-1)(b-2)}\ \lt\ 1. \tag{1}
```
Here $`x`$ in the logarithm denotes the distinguished real value. In particular at every critical power with $`kH=O(\log n)`$ this holds simultaneously for $`m\ll b/\log n`$ with sufficiently small implied constant. The case $`m=1`$ holds throughout the stated power range. The ambient order can be the maximal order or any intermediate order containing $`\mathbb Z[\lambda+\lambda^{-1}]`$.

Consequently each second native integer at these powers contributes a whole unit to the solid-angle sum. The vertex angle is $`1/n`$ in the Euclidean trace metric. Writing $`A`$ for the solid-angle sum and $`N`$ for the ordinary closed count gives $`A=N-1+1/n`$. Under double transitivity one has a stronger boundary theorem for all dilations and all powers. [Vertex angles and the two-homogeneous boundary result](the-solid-angle-and-volume-of-a-salem-trace-permutohedron.md).

## Compact coordinates in every block

The chosen block system corresponds to a subfield $`K\subseteq F`$ of degree $`q`$. The minimal polynomial of $`x`$ over $`K`$ is monic integral of degree $`b`$. Its discriminant is nonzero, so the product of the absolute discriminants at all $`q`$ embeddings of $`K`$ is at least one. They are the squared Vandermonde products within the blocks. Exactly one block contains the expanding site $`x>2`$; the other $`n-1`$ coordinates belong to $`(-2,2)`$.

For $`d`$ real numbers in $`[-2,2]`$, the squared Vandermonde is at most $`(4d)^d`$ by Hadamard in the monic Chebyshev basis $`1,C_1,\ldots,C_{d-1}`$. In an interval shortened to width $`4-\epsilon`$ the bound gains the factor $`(1-\epsilon/4)^{d(d-1)}`$ by rescaling. Removing the expanding site from its block costs at most $`(x+2)^{2(b-1)}`$ in the discriminant product.

Every block has a coordinate below $`-2+1/4`$ and a coordinate above $`2-1/4`$. If it failed either test, its compact sites would occupy an interval shortened by $`1/4`$. The resulting product bound is
```math
 (4b)^n(x+2)^{2(b-1)}(1-1/16)^{(b-1)(b-2)}.
```
Here $`n\log(4b)=o(b^2)`$ and $`\log(x+2)\le kH+\log4`$. For $`kH\le b/1024`$ this product is below one for large $`n`$, a contradiction.

A finer estimate controls the average lower endpoint. Write $`l_D`$ for the smallest compact coordinate in block $`D`$. Shorten the interval separately at each lower endpoint and use $`\log(1-u)\le-u`$. This gives
```math
 \frac1q\sum_D(l_D+2)\ \le
 \frac{4\big(n\log(4b)+2(b-1)\log(x+2)\big)}{q(b-1)(b-2)}. \tag{2}
```
The distinguished block also has **at least two compact sites** below $`-2+\epsilon`$ for $`\epsilon=\min(1/4,(x-2)/4)`$. Otherwise remove its expanding site and at most one low compact site, paying an additional factor at most $`4^{2b}`$ for the latter's differences from the other compact sites. The remaining discriminant bound gains $`(1-\epsilon/4)^{(b-2)(b-3)}`$. If $`kH\ge1`$ then $`\epsilon=1/4`$ and the same comparison works. If $`kH\le1`$, then $`x-2\ge(kH)^2\ge H^2`$ and $`H\gg\log^{-3}(3n)`$. Thus $`b^2\epsilon\gg n\log(4b)+b`$ as $`n\to\infty`$. This again makes the product strictly less than one. [Voutier's explicit lower bound](https://arxiv.org/abs/1211.3110).

## A tight subset sum determines the point up to a block constant

Write $`x_i,y_i`$ for corresponding embeddings and suppose a native field point $`y`$ is on the relative boundary of $`mP_k`$. Some proper subset $`I`$ satisfies
```math
 \sum_{i\in I}y_i=m\sum_{j\in J}x_j ,
```
where $`J`$ consists of the $`|I|`$ smallest source coordinates. The two points have equal total sums after scaling. Every Galois conjugate of the subset equation holds, replacing $`I,J`$ by their translates. The set $`J`$ cannot be a union of complete blocks: every block contains both a negative and a positive coordinate, whereas every point in a bottom subset is smaller than every point outside it.

Fix a block split by $`J`$ and vary just its alternating group in the subset equation. For a vector on this block a superscript zero denotes subtraction of its block mean. After subtracting the average equation we get, for all $`\pi\in A_b`$,
```math
 \langle\pi\mathbf1_I^0,y^0\rangle
       =m\langle\pi\mathbf1_J^0,x^0\rangle .
```
The indicators here are restricted to the fixed block. For any four centered vectors $`u,v,w,z`$, double transitivity gives
```math
 \mathbb E_\pi\langle\pi u,w\rangle\langle\pi v,z\rangle
       =\langle u,v\rangle\langle w,z\rangle/(b-1).
```
Indeed the averaged products of coordinates on the diagonal are $`\langle u,v\rangle/b`$ and on distinct indices they are $`-\langle u,v\rangle/(b(b-1))`$. Applying the identity to the square of the difference proves equality of the rank-one tensors $`\mathbf1_I^0\otimes y^0=m\mathbf1_J^0\otimes x^0`$. The right side is nonzero. Two proportional nonconstant centered indicators have the same two level sets, and hence are equal or negatives according as the underlying subsets agree or are complementary. Consequently $`y^0=mx^0`$ or $`y^0=-mx^0`$ on this block.

Coordinate differences on the block now give algebraic equalities. Galois conjugation transports the **same sign** to every block. Therefore $`y=mx+u`$ or $`y=-mx+u`$, where $`u\in K`$ since its embeddings are constant on every block. If $`y`$ is integral, so is $`u`$. This step uses the individual alternating factors and does not require the action between different blocks to be doubly transitive.

## Excluding both shifts

If $`y=mx+u`$ then $`\mathrm{Tr}_K u=0`$. At a site attaining $`l_D`$ the lower endpoint $`y_i\ge-2m`$ implies $`u_D\ge-m(l_D+2)`$. The mean absolute value of a zero-mean vector equals twice the mean of its negative part. By (1) and (2) the mean absolute value of $`u`$ is strictly below one. Any nonzero algebraic integer in $`K`$ has mean absolute value at least one by its norm, so $`u=0`$.

For the other sign, write $`\delta=x-2>0`$. At the expanding site $`y_i=-mx+u_D\ge-2m`$ forces $`u_D\ge m\delta`$. At each of the two compact sites of the same block below $`-2+\min(1/4,\delta/4)`$, the output exceeds $`2m+3m\delta/4`$. Their combined positive excess above $`2m`$ exceeds $`m\delta`$. But the convex function $`(v-2m)_+`$ has total exactly $`m\delta`$ on the scaled source, so its total at any point of the permutation hull is at most $`m\delta`$. This excludes the minus sign even for nonintegral $`u`$.

For $`m=1`$ the left-hand side of (1) is $`O(\log b/b)+16(b/1024+\log4)/(q(b-2))<1`$ for large $`n`$. This completes the promised boundary correction. It does not bound the number of powers with no interior point, the unresolved step toward a Salem gap.

The [exact verifier](verify_salem_trace_block_boundary.gp) checks the block action and the finite geometric tests in two imprimitive Salem fields of trace degrees eight and ten, including several dilations. The fields contain $`\mathbb Q(\sqrt5)`$, with two blocks of sizes four and five respectively. A squarefree reduction at 101 or 6481 has a single cubic factor and all other factors linear, giving a supported three-cycle. Within one block the conjugate triples form a connected hypergraph because the stabilizer acts transitively and no partition of four or five into equal sizes at least three is possible. The three-cycles on connected triples generate the alternating group: two triples with two common sites generate the alternating group on their union, and conjugating at a single common site supplies a two-site overlap if needed. This certifies the independent alternating factors in the examples. Sturm bounds then check the endpoints directly.
