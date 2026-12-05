# How many physical pins can detect a three-flow by parity?

An alternating Hamilton path count from one [Euler word](ALTERNATING-HAMILTON-PATHS-IN-AN-EULER-WORD-FORCE-A-THREE-FLOW.md) tests for a three-flow in the original quintic graph. Changing the Euler tour cannot rescue this test if all endpoint pairs on the first tour give even counts. Prescribing **three** visits can succeed after every tour and every pair fails. More generally the parity on an arbitrary affine set of orientations is a low-degree polynomial in the requested signs on the perfect matching. The bound below quantifies how many sign prescriptions a single odd count realizes.

There is a limitation of unbounded order even on simple, triangle-free, four-edge-connected nonbipartite graphs. In a family on $`10k`$ vertices the first possible odd count requires exactly $`k+2`$ independent affine conditions, for the specified matching. Every compatible target is nevertheless realized, and the all-opposite target gives exponentially many three-flows on the base graph.

## The physical orientation space and the syndrome

Let $`G`$ be a connected loopless quintic multigraph on $`n=2m`$ vertices, $`M`$ a perfect matching, and $`H=G-M`$. Assume its $`c`$ components all have even order. Let $`V`$ be the ordinary orientations with odd outdegree everywhere, modulo independent reversal of each component. Difference of orientations lies in the binary cycle space of $`H`$, which has dimension $`2n-n+c`$. Reversing one component adds its all-edges vector. These $`c`$ vectors are independent. The odd orientations exist by the binary incidence equations, since each component has even order. Thus $`V`$ is an affine space of dimension $`n`$.

Choose an Euler word in each component. In an odd orientation exactly one visit to each site $`v`$ turns, meaning that both arrows at that visit point in or both point out. The indicator that a particular visit turns is one plus the two outgoing incidence bits at the visit, over $`\mathbb F_2`$. It is an affine function on $`V`$. Choosing the turning visit arbitrarily at all $`n`$ sites gives all of $`V`$ by alternating the directions relative to traversal around each circuit. In particular the $`n`$ visit bits give affine coordinates. Every change of tours, starting points or labels of the two visits is an invertible affine coordinate change on the **same** physical space.

In an actual odd orientation write $`h_v=0,1`$ at an ordinary outdegree one or three. Its matching syndrome has entries $`h_u+h_v`$ for $`uv\in M`$, with the bit one requiring opposite outdegrees. The total of the entries is $`m\pmod2`$, since exactly $`m`$ sites have ordinary outdegree three. Contract the ordinary components to the vertices of a connected multigraph $`D`$ and keep all matching edges, including its loops. Reversing some components adds their cut vector in $`D`$ to the syndrome. Every such cut vector has even weight because every component has even order. Two syndromes are in the same class when they differ by one of these cuts. The parity-compatible classes form an affine space $`W`$ of dimension

```math
                          r=m-c.                                      \tag{OD1}
```

Indeed the cuts have rank $`c-1`$ and the parity condition removes one further dimension. An individual member of a realizable class comes from exactly **two** choices of component directions for any given point of $`V`$ realizing the class, since $`D`$ is connected. For the all-opposite member, directing each matching edge from the ordinary-outdegree-three end to the other gives quintic outdegrees four and one.

The induced physical map $`q:V\to W`$ has binary coordinate polynomials of degree at most two. To see this without any tour, choose affine representatives of $`V`$ in the odd orientation space by fixing one reference edge direction per component. For the four ordinary outgoing-incidence bits at $`v`$, $`h_v`$ is their second elementary symmetric polynomial: its value is zero at weight one and one at weight three. Taking matched sums and then affine quotient coordinates does not increase the degree. This gives explicit coefficients from the graph even when the Euler words are changed.

## Parity on every affine section

Let $`P\subset V`$ be a nonempty affine subspace of codimension $`j`$. Fix any affine coordinates on $`W`$ and set $`b_P(z)=|P\cap q^{-1}(z)|\pmod2`$. As a multilinear polynomial on the binary syndrome space,

```math
   b_P=0\quad(j<2c),\qquad
   \deg b_P\le \min\!\left\{r,\left\lfloor\frac{j-2c}{2}\right\rfloor\right\}
                   \quad(j\ge2c).                                  \tag{OD2}
```

In fact the indicator of class $`z`$ at $`x`$ equals $`F_z(x)=\prod_{i=1}^{r}(1+q_i(x)+z_i)`$. In this product, the coefficient of a monomial in $`s`$ distinct syndrome bits has degree at most $`2(r-s)`$ in $`x`$. The same degree bound holds after parametrizing $`P`$ by $`n-j`$ free variables. A sum on the binary cube kills every monomial omitting a free variable. Thus that coefficient in $`b_P`$ vanishes whenever $`2(r-s)<n-j`$, proving (OD2).

In particular an odd count for *one* class on a section of codimension $`2c`$ or $`2c+1`$ proves that the *same* section works for every class, including the all-opposite class. For arbitrary $`j\ge2c`$, a nonzero $`b_P`$ realizes at least $`2^{r-d}`$ classes, where $`d`$ is the right side of (OD2). The binary minimum-weight bound used here is elementary. For a nonzero function of degree at most $`d`$ in $`r`$ variables, take a monomial of maximum degree $`e\le d`$. On each assignment outside its $`e`$ variables that top coefficient remains one, so at least one inside assignment is nonzero. This gives at least $`2^{r-e}`$ ones.

The same bound on $`V`$ shows that the existence of one compatible flow for a fixed syndrome implies at least $`2\cdot4^c`$ physical orientations realizing that syndrome. Moreover, if a class is missing then for every $`z`$ the indicator $`F_z`$ has degree at most $`2(r-1)`$: subtract the identically zero indicator of the missing class, which cancels the term using all $`r`$ quadratic factors. Hence any class with a positive number of points of $`V`$ strictly below $`4^{c+1}`$ certifies every class. When $`r=0`$ the sole class is automatic.

These tests can be evaluated without enumerating $`V`$. Fourier inversion on $`W`$ expresses the exact fiber count on $`P`$ as $`2^{-r}`$ times the sum over $`\lambda\in\mathbb F_2^r`$ of $`(-1)^{\lambda\cdot z}\sum_{x\in P}(-1)^{\lambda\cdot q(x)}`$. Each inner sum has polynomial cost: for a quadratic term $`ab`$ write the exponent as $`ab+aL+bK+R`$ with $`L,K`$ affine in the remaining bits. Summing over $`a,b`$ gives $`2(-1)^{LK+R}`$. Iterate until an affine exponent remains; its character sum vanishes unless it is constant. This gives an exact $`2^r\mathop{\mathrm{poly}}(n)`$ algorithm on prescribed affine sections. Repeatedly fixing one additional free bit recovers a physical witness for a nonempty fiber, followed by the component sign choices above.

## Eliminating the search over Euler tours

Take $`c=1`$ and $`n\ge4`$. On a chosen tour, (EW1) identifies the parity on a two-visit section at distinct matched pairs with an alternating Hamilton path count in the union of the matching and the interlacement graph. For two sites of the same matched pair the parity also vanishes: omit that pair's equation in the top-coefficient proof of (EW1). Every other block has degree two and allocating a separate cycle to the surviving factors contributes two choices. There is at least one such block.

If every alternating path count at eligible endpoints vanishes in this one tour, every coefficient of degree $`n-2`$ in every $`F_z`$ vanishes. Indeed it is the sum on the coordinate section setting the other two bits to zero, and $`\deg F_z\le n-2`$. Hence $`\deg F_z\le n-3`$. This is an affine-invariant statement, so every two-pin section has even cardinality in every fiber for **every** Euler tour. Conversely an odd path count establishes degree $`n-2`$ for every target; in every tour some coordinate pair must then detect it. This last assertion concerns existence of an endpoint pair, and the endpoints can change with the tour.

If all two-pin counts vanish, an odd count with a fixed triple of pins necessarily persists on **all eight** assignments of those three pins and on every syndrome. Independence of the target follows from (OD2). Translating any section parallel to that triple leaves its parity unchanged, since degree at most $`n-3`$ makes the parity equal its coefficient on all $`n-3`$ unpinned variables. Thus a successful third-order test gives at least sixteen physical compatible flows, even where the path certificate fails on every tour.

## Sharp unbounded order under physical splicing

Take $`G=K_{5,5}`$, with the even and odd residues modulo ten as its parts, ordinary edges of circular lengths one and three, and the matching below in the indicated order. Use this physical Euler word.

```
M = (4,9) (3,8) (2,7) (0,5) (1,6)
0 9 2 1 8 9 6 3 0 1 4 5 2 3 4 7 8 5 6 7
```

For syndrome $`z=4`$ in binary little-endian order, its Boolean indicator has degree seven. Its section sizes for the three visit bits at $`0,1,2`$, in order of the integer $`x_0+2x_1+4x_2`$, are $`9,7,9,11,7,9,7,13`$. For the all-opposite syndrome these are $`15,13,11,13,13,11,13,15`$. Both facts have short finite certificates: enumerate the $`2^{10}`$ turning choices, form the syndrome by the parity of the ranks of those choices along the given word, and apply the binary Möbius transform to the indicator of the first target. Equivalently all 45 endpoint path counts are even, and one entry in its three-pin table is odd. The preceding theorem then gives degree seven and odd three-pin counts at all eight offsets for every admissible syndrome. The [executable verification](verify_euler_orientation_degree.py) independently replays the path counts and both tables.

For $`k\ge1`$ take a chain of $`k`$ such pieces with the [physical Euler-word splice](ALTERNATING-HAMILTON-PATHS-IN-AN-EULER-WORD-FORCE-A-THREE-FLOW.md#an-exact-splice-on-four-ordinary-edges). In every piece use two different sites of its triple for its two joins, for instance $`0`$ on the left and $`2`$ on the right, wherever those joins exist. Select one occurrence at each such gate for the splice. Retain the matching inside every piece. For every resulting target $`z`$,

```math
            \deg F_z=10k-(k+2),                                      \tag{OD3}
```

so every affine section of codimension less than $`k+2`$ gives an even count, with arbitrary linear constraints and arbitrary Euler tours. Yet pinning the remaining $`k+2`$ physical sites of the original triples gives an odd count for each assignment, for every target.

To prove this, use the local turning selections as the $`10k`$ global coordinates. Indeed, interleaving the Euler words preserves both occurrences of every vertex, which identifies the global bit with the local bit, up to exchanging their names. By (EW2) the target uniquely determines a bit $`b_j`$ on each link and a compatible syndrome $`z_i'`$ on each piece. Denote the bits of its two displayed visits on link $`j`$ by $`\alpha_j,\beta_j`$. The global fiber indicator is exactly

```math
       \prod_{i=1}^k F^{(i)}_{z_i'}\;
       \prod_{j=1}^{k-1}(1+b_j+\alpha_j\beta_j).                     \tag{OD4}
```

This has degree at most $`7k+2(k-1)=10k-(k+2)`$. Fix the $`3k-2(k-1)=k+2`$ remaining pins. Each link independently admits three assignments to its two bits if $`b_j=0`$, one if $`b_j=1`$. Each completed local triple has an odd number of realizations for its required syndrome, so the sum of the products is odd. This proves equality in (OD3). For the all-opposite syndrome all link bits vanish and each local triple entry is at least eleven. This gives at least $`2^{k+3}\,3^{k-1}11^k`$ distinct directed three-flows, counting reversal.

The graphs are simple, triangle-free and four-edge-connected by the splice theorem. For $`k\ge2`$ they are nonbipartite. At the first join, the two new edges from its first gate $`p`$ through the second gate $`q`$ to $`l`$ connect the ends of the former ordinary edge $`pl`$ by a two-edge path. The first copy with its two gate edges removed is connected and bipartite, so it still has an odd-length $`p`$–$`l`$ path. The resulting odd cycle uses only the first copy and $`q`$, disjoint from every subsequent reattachment at the other gate of the second copy. The lower bound on the number of pins is specific to the displayed matching; changing the matching or using nonparity information is a different test.
