# How a common edge deletion constrains a Stanley counterexample

Suppose two trees $`T,T'`$ have the same ordinary chromatic symmetric function. Suppose deleting one edge in each gives the same unordered pair of **unrooted** trees $`A,B`$, of orders $`a,b`$. There is no identification of the former endpoints, and we assume no agreement of contractions. Write $`g=\gcd(a,b)`$.

**Theorem.** If $`g\le3`$ then $`T\cong T'`$. For any prime $`g=p`$, nonisomorphic trees require **both** $`A`$ and $`B`$ to admit a partition into connected sets of order $`p`$. For general $`g`$ the simultaneous divisor test below is necessary.

In particular no two members of a counterexample of prime order could have a common edge-deletion forest. This does not rule out counterexamples of prime order with disjoint deletion decks.

The theorem uses only counts of connected vertex sets by order and boundary. The argument identifies a limitation of those counts at order sixteen. This is a partial result toward [Stanley's question](https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/stanley.1995.pdf#page=5).

## A rational function of two rootings

Use the [connected-set notation and extraction](CENTROID-LAYERS.md). Write $`s=1-z`$, where $`z`$ marks boundary size and $`y`$ marks set order. Write $`C_A`$ for the counts over nonempty connected sets, $`S_{A,x}`$ for those containing $`x`$. We use [Burghart's rooted completeness theorem](https://arxiv.org/pdf/2302.08394#page=9). Define

```math
 M_{A,x}=\frac{S_{A,x}-s}{y-s}.
```

This is an integer polynomial because $`S_{A,x}(s,z)=s`$. It is monic of degree $`a-1`$ in $`y`$, has constant coefficient one in that variable, and has total degree $`a-1`$. Indeed a connected set and its outside neighbors use at most $`a`$ vertices. At $`z=0`$ it becomes $`1+y+\cdots+y^{a-1}`$.

For the join of $`x`$ to $`v`$ by an edge,

```math
 C_{A\mathbin{-}B}=C_A+C_B-s^2+(S_{A,x}-s)(S_{B,v}-s).
```

Sets meeting both sides contribute $`S_{A,x} S_{B,v}`$. Those meeting only one side acquire one extra boundary edge if they contain the endpoint. This proves the identity.

Let the two joins be $`xv'`$ and $`x'v`$ with $`x,x'\in A`$ and $`v,v'\in B`$. Equality of the ordinary invariants implies

```math
 \frac{M_{A,x}}{M_{A,x'}}=\frac{M_{B,v}}{M_{B,v'}}=\frac{F}{G}.
```

Choose relatively prime monic $`F,G`$ in $`\mathbb Z[z][y]`$, using unique factorization. The quotient one means corresponding rootings on each side are isomorphic, which suffices. Suppose it is nonconstant. Both reduced factors have the same positive $`y`$-degree $`r`$. Each has constant coefficient one, since it divides a polynomial with constant coefficient one and is monic, with the sign fixed at $`z=0`$ by the cyclotomic factors. Its total degree equals $`r`$ since both degrees are additive in products and equal on the full polynomial.

The specializations $`F(y,0)=G(y,0)`$ divide both geometric sums of lengths $`a,b`$. Each of these sums is squarefree. Hence for a nonempty set $`J`$ of divisors of $`g`$ greater than one,

```math
 F(y,0)=G(y,0)=\prod_{d\in J}\Phi_d(y),\qquad r\le g-1 ,
```

where $`\Phi_d`$ is the cyclotomic polynomial. For $`r=1`$ the monic polynomial with constant coefficient one is unique, contradicting reduction. This proves the assertion through $`g=2`$.

## The simultaneous divisor test

For a tree $`A`$ define $`N_e(A)`$ as one plus the number of edges for which both sides have order divisible by $`e`$, using only $`e\mid a`$. Thus $`N_1(A)=a`$. The same set $`J`$ must satisfy

```math
 \sum_{d\in J}\sum_{e\mid d} \mu(d/e)eN_e(A)=0,\qquad
 \sum_{d\in J}\sum_{e\mid d} \mu(d/e)eN_e(B)=0,
```

where $`\mu`$ is the arithmetic Möbius function.

To prove this, root $`A`$ at $`x`$ and let $`a_u`$ denote the number of descendants of $`u`$ including itself. In $`z+S_{A,x}`$ the coefficient of $`z`$ is

```math
 \sum_{u\in A}y^{a-a_u}.
```

The root contributes the initial $`z`$. Every other term cuts off the entire descendant tree at one nonroot vertex.

At $`z=0`$ each root $`\zeta`$ of $`F(y,0)`$ is simple. Continue it near zero as a root $`y_\zeta(z)`$ of $`F`$. It also solves $`z+S_{A,x}=1`$. Differentiating gives

```math
 \frac{y_\zeta'(0)}{\zeta}=-\frac1a\sum_{u\in A}\zeta^{-a_u}.
```

The left sides sum to zero because $`F`$ has constant leading and constant trailing coefficients. For primitive $`d`$-th roots the sum of $`\zeta^{-j}`$ equals $`\sum_{e\mid \gcd(d,j)}\mu(d/e)e`$, by inversion from all roots of unity of each order. Exactly $`N_e(A)`$ descendant orders are divisible by $`e`$. This proves the first condition. The same $`F`$ divides $`M_{B,v}`$, proving the second.

For prime $`g=p`$ this says $`pN_p(A)=a`$ and $`pN_p(B)=b`$. Cutting all edges counted in $`N_p(A)-1`$ leaves $`N_p(A)`$ connected pieces, each of positive order divisible by $`p`$. This follows by subtracting the cut-off descendant orders from the order at each piece's highest vertex. Thus each piece has order exactly $`p`$. The same holds on the other side. Conversely, in any partition into connected pieces of order $`p`$, the interpiece edges have both sides divisible by $`p`$ and the internal edges do not, since they split a single piece. So the partition, when it exists, is intrinsic.

## A path restriction for all prime common divisors

Suppose $`g=p`$ is prime and the reduced ratio is nonconstant. For the edges on the path from $`x`$ to $`x'`$ let $`I`$ be the set of orders on the $`x`$ side. These strictly increase in path order. Define

```math
 L_A(y)=\sum_{i\in I}(y^i-y^{a-i}).
```

By the one-boundary formula above this is the coefficient of $`z`$ in $`S_{A,x}-S_{A,x'}`$. Edges off the path contribute equally. Let $`L_B`$ use the orientation from $`v`$ to $`v'`$. Comparing the coefficients at $`z=0`$ in the rational function equality gives, for $`H(y)=[z](F-G)`$,

```math
 \frac{L_A(y)}{y^a-1}=\frac{L_B(y)}{y^b-1}
 =\frac{H(y)}{1+y+\cdots+y^{p-1}}.
```

Thus the signed path-size lists in both trees repeat the same length-$`p`$ pattern, given by the coefficients of $`(y-1)H(y)`$ in degrees zero through $`p-1`$. Indeed $`H`$ has degree at most $`p-2`$ and zero constant term.

If this pattern is nonzero, both paths must meet **all** the intrinsic pieces. For a residue $`j`$ with coefficient $`+1`$, all $`a/p`$ cuts of orders $`j,j+p,\ldots,a-p+j`$ occur on the first path. Such a residue exists by antisymmetry. Each is inside a piece. As the path traverses any one piece, the numbers of its vertices on the initial side of these internal cuts strictly increase between one and $`p-1`$. Other whole pieces add only multiples of $`p`$. Thus each visited piece supplies at most one such cut and all must supply one. The second path obeys the same restriction.

## Why three also suffices

For $`g=3`$ we have $`r=2`$. The top homogeneous part of $`M_{A,x}`$ is $`y^{a-\ell}(y+z)^{\ell-1}`$, where $`\ell`$ counts the vertices with no children. Indeed a rooted connected set with its boundary covers the entire tree exactly when it omits a subset of those leaves. This uses $`a\ge2`$. Divide the resulting top part of $`S_{A,x}`$ by $`y+z`$. The same description holds at $`x'`$.

Hence the top homogeneous part of either quadratic factor $`F,G`$ divides a product of powers of $`y`$ and $`y+z`$. Its constant coefficient in $`y`$ is one for the full factor, excluding $`(y+z)^2`$ as its top part. The only possibilities, using $`F(y,0)=G(y,0)=1+y+y^2`$, are

```math
 1+y+y^2,\qquad 1+y+y^2+yz .
```

As the two factors are distinct, interchange both pairs of roots if necessary so that $`H=-y`$. It follows that

```math
 L_A(y)=(y-y^2)\sum_{i=0}^{a/3-1}y^{3i}
```

and likewise for $`B`$. Every piece is visited. All internal path cuts have initial size one modulo three, since none with residue two occurs. There is exactly one internal path cut in each piece. The piece is a three-vertex path, entered at a leaf and exited at its middle vertex, because the initial part of the internal cut has one vertex. At the first and last pieces, entry and exit mean the chosen starting and ending roots where applicable.

Consequently each of $`A,B`$ is a chain of copies of the same oriented piece, with an edge from the middle of one to the selected leaf of the next. The join $`xv'`$ concatenates $`B`$ and $`A`$. The join $`x'v`$ concatenates $`A`$ and $`B`$. Either order gives precisely the same chain. This proves isomorphism even when the two ordered pairs of rootings have a nonconstant common ratio.

## Scope, sources and checks

The [marked contraction theorem](https://github.com/claude-make-no-mistakes/stanley-tree-counterexample-search/blob/a12caa2cbdc20e47c8dec7357078ca933911fde9/edge-reconstruction.tex) uses a deletion forest and a contraction with the merged vertex marked. The [two-site exchange argument](https://github.com/aliromman/math/blob/5823352be5b8dacf9f516211ce1638b66af9f6ff/conjectures/StanleyTreeCSF/README.md) switches two fixed decorations at two sites of a host. Here both selected endpoints in two unrooted pieces may change and the extra information comes from the ordinary connected-set counts. The [initial search](https://github.com/1337isnot1337/solved-conjectures/issues/315#issuecomment-7649210750) was supplemented with searches for common edge deletions, rooted joins, edge exchanges and coprime orders. I found no earlier statement of the divisor test. This was a bounded search.

Run the [integer checker](check_edge_rejoining.py) from the repository root.

```sh
python3 docs/research-results/stanley-tree-subdivisions/check_edge_rejoining.py
```

It checks the connected-set formula directly in 85 examples and compares 786 ordered changes of root, including all rooted types through order eight and two longer chains. A rational evaluation only groups potential matches. Every match is tested by exact polynomial multiplication. The check includes nonconstant common ratios at gcd three, where the joins are isomorphic. It also finds different joins of two eight-vertex trees with identical connected-set counts. Their ordinary forest counts for the partition $`(2,7,7)`$ are one and two, so equal connected-set counts alone are insufficient.

These are finite checks of a written partial result, without Lean verification or independent review.
