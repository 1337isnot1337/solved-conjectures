# Ordered edges and square boundaries

Assume throughout that $`G`$ has parameters $`(99,14,1,2)`$. We use [connectivity of opposite edges](PROOF.md) and its sparse symmetric matrix consequence.

**Theorem.** Regard each edge as having two possible directions. Across a square $`xyzw`$ allow the move $`(x,y)\longleftrightarrow(w,z)`$. Then all 1,386 ordered edges communicate. The following consequences hold.

* Every real matrix supported on the edges and diagonal and commuting with the adjacency matrix $`A`$ is in the span of $`I,A`$. There is no symmetry assumption on the matrix.
* The signed boundaries of the squares span the real cycle space, of dimension 595. With unsigned vertex-edge incidence, the alternating square vectors span its real kernel, of dimension 594.

The ordered move preserves directions along opposite sides of the square. In particular it does not reverse an edge by definition. In [the cover argument](COVERS.md) we will also need to know that no parallel choice of directions can persist even after passing to certain graph covers.

## 1. A parallel orientation would have cyclic triangles

If the ordered move graph is disconnected, a component projects onto every edge by unordered connectivity. Reversal is an automorphism. If the component contains both orientations of one edge, then transporting them along paths gives both everywhere. Otherwise it chooses one orientation per edge. Opposite sides of every square would then have parallel orientations.

For such an orientation put $`s_{xy}=1`$ if $`x`$ points to $`y`$ and $`s_{xy}=-1`$ for the reverse. Set $`r_x=\sum_{y\sim x}s_{xy}`$. On each triangle $`T`$ put $`r_x^T=\sum_{y\in T\setminus\{x\}}s_{xy}`$ for $`x\in T`$. Matching the twelve edges outside $`T`$ shows that $`r_x-r_y=r_x^T-r_y^T`$ on $`T`$. Since the three local sums add to zero,

```math
((14I-A)r)_x=\sum_{T\ni x}3r_x^T=3r_x.
```

There is no adjacency eigenvalue 11, so $`r=0`$. On every triangle the three local sums are therefore equal and hence zero. Thus every triangle is cyclic and every vertex has seven outgoing and seven incoming edges.

## 2. Three-step walks contradict this orientation

Write $`B`$ for directed adjacency, with $`B_{xy}=1`$ when $`x`$ points to $`y`$. At a nonadjacent pair $`x,y`$ there are two length-two paths. If one is directed from $`x`$ to $`y`$, so is the other. Write $`C_{xy}=1`$ in this case. The reversed case is marked by $`C^t`$. In the remaining case there is one common out-neighbor and one common in-neighbor. Mark this case by $`D_{xy}=1`$. All entries of $`C,D`$ outside the specified cases are zero. Cyclic triangles and parallel squares give

```math
B^2=B^t+2C,\qquad U=BB^t=B^t B=7I+D.
```

The row sums of $`C,D`$ are 21 and 42. No square is directed, so $`\mathrm{tr}(B^4)=0`$.

At a nonadjacent ordered pair $`x,y`$, write $`a,b,c,d`$ for the respective entries of

```math
B^3,\quad B^2B^t,\quad B(B^t)^2,\quad (B^t)^3.
```

These count walks with three, two, one or zero forward steps **per prescribed order of the steps**, since $`B`$ and $`B^t`$ commute. The total is $`a+3b+3c+d=26`$ by $`A^3=13A-12I+26J`$. In particular

```math
(AD)_{xy}=(AU)_{xy}=b+c\le8. \tag{1}
```

### A local lower bound

Suppose $`C_{xy}=1`$. Of the seven out-neighbors of $`x`$, two are adjacent to $`y`$ and the rest are nonadjacent to $`y`$. All seven in-neighbors of $`x`$ are nonadjacent to $`y`$. Count the two-step completions according to the first step to obtain

```math
a+2b+c=12,\qquad b+2c+d=14.
```

Also $`c\ge1`$. Indeed if $`x\to p\to y`$ then the cyclic triangle on $`py`$ gives a walk $`x\to p\leftarrow q\leftarrow y`$.

Both $`a`$ and $`d`$ are either zero or at least six. To see this for $`a`$, take left vertices the out-neighbors of $`x`$ and right vertices the in-neighbors of $`y`$, using separate copies. Join a left vertex to a right vertex when it points to that right vertex. The degrees are zero or two. For example a left vertex $`p`$ adjacent to $`y`$ has $`p\to y`$ and no directed path of length two to $`y`$ by cyclicity. If $`p`$ is nonadjacent to $`y`$ it has zero or two such paths. The same reasoning applies on the right. A four-cycle would give two left vertices three common neighbors, the two on the right and $`x`$. Thus every nontrivial component is a cycle of length at least six. For $`d`$ reverse the direction of the journey, starting at $`y`$. The two common neighbors now belong to neither of the two parts used to count these walks, so the degree and cycle argument still applies.

If $`a=0`$ then $`c=12-2b\ge1`$ and $`d=3b-10\ge0`$, leaving $`b=4`$ or $`5`$. This gives $`d=2`$ or $`5`$, both impossible. Therefore **$`a\ge6`$ at every pair marked by $`C`$**.

### A global upper bound

Taking traces gives

```math
\begin{aligned}
4\sum_{x,y} C_{xy}(B^3)_{xy}
&=2\,\mathrm{tr}(((B^t)^2-B)B^3)
\\ &=2\,\mathrm{tr}(U^2 B)
\\ &=\mathrm{tr}(A U^2)=\mathrm{tr}(A D^2).
\end{aligned}
```

The mixed terms disappear because $`A`$ and $`D`$ have disjoint support and $`A`$ has zero diagonal. The left side is at least $`4\cdot99\cdot21\cdot6`$. The right side is at most $`99\cdot42\cdot8`$ by (1), a contradiction. This proves ordered connectivity.

## 3. Commuting matrices

Transpose preserves commutation with $`A`$. By the symmetric case it remains to exclude a nonzero skew-symmetric $`X`$ commuting with $`A`$ and supported on edges. Commutation on edges makes the entries constant in cyclic order on each triangle. On a square write $`u,v,w,z`$ for the four entries in cyclic order. Commutation at one diagonal gives $`u+w=v+z`$.

Sum $`(u+w)(v+z)`$ over all squares. Each product of consecutive entries can be assigned to its intervening vertex. At a fixed vertex $`x`$ the contribution is the negative sum of $`X_{xp}X_{xq}`$ over unordered neighbor pairs $`p,q`$ from different mate pairs. Each such choice gives exactly one square. The two entries at $`x`$ from each mate pair sum to zero by cyclicity. The total therefore vanishes.

But this was a sum of squares, so $`u=-w`$ and $`v=-z`$. The entries are invariant under the ordered move. Connectivity makes them all equal, and skew symmetry makes them zero.

## 4. Two real spans of square vectors

Fix an orientation of every edge for bookkeeping. Write a real edge vector as $`X_{xy}`$ on the chosen orientation and extend by $`X_{yx}=\epsilon X_{xy}`$, with $`\epsilon=-1`$ for directed incidence and $`\epsilon=1`$ for unsigned incidence. Membership in the corresponding kernel means $`\sum_{y\sim x}X_{xy}=0`$ at every vertex.

In the directed case take the signed square boundaries. In the unsigned case take the square vectors with alternating coefficients $`1,-1,1,-1`$. These belong to the respective kernels. Suppose $`X`$ is in the kernel and orthogonal to every one of the corresponding square vectors. In the same cyclic notation as before we have $`u+w=\epsilon(v+z)`$. Summing the consecutive products now gives

```math
\epsilon\sum_{\mathrm{squares}}(u+w)^2
=\epsilon\sum_x\sum_{\{p,q\}\ \mathrm{from\ different\ pairs}} X_{xp}X_{xq}
=-\frac{\epsilon}{2}\sum_x\sum_{\{p,p'\}\ \mathrm{mates}}(X_{xp}+X_{xp'})^2.
```

The last equality uses the zero row sums. After canceling $`\epsilon`$, both sums of squares must vanish. In the directed case this forces invariance under the ordered move and hence zero. In the unsigned case the values at each vertex on a triangle are opposite. Going around the three vertices forces zero. This proves both span assertions.

The directed incidence rank is 98 by connectedness. The unsigned incidence rank is 99 because a vertex labeling summing to zero on every edge vanishes on a triangle and then everywhere. Subtraction from 693 gives the stated dimensions. These rank statements are over the reals. In particular the argument with sums of squares does not establish an analogous assertion over the field of three elements.
