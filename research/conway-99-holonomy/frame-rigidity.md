# A triangle neighbourhood admits at most one projective frame

**Computer-assisted partial theorem for [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf).** Consider the labelled neighbourhoods of the 39 points on or adjacent to a fixed triangle. Among completions to a strongly regular graph with parameters $`(99,14,1,2)`$ having [projective cyclic transport](primitive.md), these data determine the graph uniquely. They even determine the projective coordinates on the neighbours of any point of the triangle up to postcomposition by a projectivity.

No mate pairings are given outside what the neighbourhoods already force. The hypothesis concerns the transport group, with no assumption about graph automorphisms. This theorem neither rules out the projective cases nor handles the alternating or symmetric case. It is an unreviewed research result.

By [alignment and reconstruction](cross-root.md) it suffices to show that two normalized projective coordinate systems cannot occur. The finite proof below uses visible transports at three different roots and contact sets forced by pairs of cross-edges. It enumerates no proposed full graphs.

## Moving the coordinates

Let $`c_0,c_1,c_2`$ be the cyclically ordered triangle, extended periodically. Call the neighbours off the triangle of each point its part. Write $`U`$ for the union of the three parts, $`C`$ for its induced graph, and $`W`$ for the other 60 vertices. Every $`w\in W`$ sees two vertices in each part. Each vertex of $`C`$ has a mate in its own part and one neighbour in each other part.

Use coordinates over the field of 13 elements. At $`c_0`$ put $`c_1,c_2`$ at zero and infinity and a specified further neighbour at one. Carry the chart around the triangle by the cyclic transports, in both directions as necessary, without resetting after a lap. At $`c_i`$ the next and previous points are again at zero and infinity. Denote the remaining neighbours by $`X_i(t)`$ for $`t`$ in the multiplicative group $`D`$ of the field.

The [absence of triangular prisms](primitive.md#6-a-consequence-for-prisms) implies that the return fixes only the two directions on the triangle. Therefore for a multiplier $`h\in D\setminus\{1\}`$,

```math
 X_{i+3}(t)=X_i(ht),\qquad X_i(t)\text{ is adjacent to }X_{i+1}(t).
```

The second relation follows from the square rule, so it describes the entire matching between consecutive parts. Write $`p_i`$ for the fixed-point-free mate involution on the labels of part $`i`$. Consecutive $`p_i`$ disagree at every label, since agreement gives a prism on the two lines through $`c_i`$ and $`c_{i+1}`$ using that matched pair. Also $`p_{i+3}(t)=h^{-1}p_i(ht)`$.

In a second completion with the same data, normalize at the same three vertices. The two coordinate assignments are related by a permutation $`f`$ of the projective line fixing zero, infinity and one. The same $`f`$ relates their charts at each step around the triangle since those steps are given. In particular $`f(ht)=k f(t)`$ for the second multiplier $`k`$. The orders of $`h,k`$ coincide. The check takes every $`h,k`$ of the same order greater than one and all nonidentity $`f`$ obtained by matching cycles with these three fixed labels.

## What is visible through an edge

Carry the chart from $`c_i`$ to $`X_i(t)`$. The following four labels point to known vertices.

| Label | Vertex |
|---|---|
| $`0`$ | $`X_{i+1}(t)`$ |
| $`\infty`$ | $`X_{i-1}(t)`$ |
| $`t`$ | $`X_i(p_i(t))`$ |
| $`p_i(t)`$ | $`c_i`$ |

Every other label $`j`$ points to a vertex of $`W`$ seeing both $`X_i(t)`$ and $`X_i(j)`$. Indeed this is their other common neighbour besides $`c_i`$. No vertex of $`U`$ can see two distinct vertices of one part. This whole chart is known as a map into the labelled vertices, since the starting neighbours have known neighbourhoods.

Across any edge of $`C`$, the transport at each of these four input labels is determined. One can find the third point of the edge by intersecting two known neighbourhoods, and for a square one uses the known neighbourhood of the input vertex. The same holds for the inverse at the four known target labels. Thus if the two projective maps across an edge are $`g,g'`$, then

```math
 g'(f(j))=f(g(j))
```

at every such input or preimage of such an output. The relation need not hold on any other input.

### Mate edges

For $`b=p_i(a)`$, the transport from $`X_i(a)`$ to $`X_i(b)`$ in the displayed charts is the return around $`c_i,X_i(a),X_i(b),c_i`$. It fixes $`a,b`$ and is nonidentity. Moreover

```math
 g(0)=\infty\ \Longleftrightarrow\ b=ha,\qquad
 g(\infty)=0\ \Longleftrightarrow\ a=hb .
```

For instance the first test asks whether $`X_{i+1}(a)`$ is adjacent to $`X_{i-1}(b)`$, using the cross matching and the one-lap shift. The second test reverses the roles of the parts. Check the two tests, and their counterparts with $`k,f(a),f(b)`$. Keep a pair only if the four entries $`g(0),g(\infty),g^{-1}(0),g^{-1}(\infty)`$ can simultaneously correspond under $`f`$ to those of a second projectivity. Enumerate perfect matchings of the surviving pairs. There must be at least two disjoint matchings.

### Cross-edges

For the edge $`X_i(t)X_{i+1}(t)`$, put $`a=p_i(t)`$, $`b=p_{i+1}(t)`$, $`s=h^{-1}t`$. Its third point is in $`W`$, since $`X_{i-1}(t)=X_{i+2}(s)`$ differs from $`X_{i+2}(t)`$. Consequently $`g(0),g^{-1}(\infty)`$ belong to $`D\setminus\{t\}`$. The four known labels give the following tests.

```math
 \begin{aligned}
 g(a)&=b,\qquad g(t)\ne t,
 \\ g(t)=0 &\ \Longleftrightarrow\ a=ht,
 \\ g(\infty)=t &\ \Longleftrightarrow\ b=s,
 \\ g(\infty)=0 &\ \Longleftrightarrow\ p_{i+2}(t)=s .
 \end{aligned}
```

The first equality transports $`c_i`$ to $`c_{i+1}`$. The inequality uses the unequal mates. The next two equivalences test adjacency to the opposite part by a cross matching. The last one tests the mate relation in that part. For each $`g`$ determine $`g'`$ on the triple with input labels $`f(0),f(\infty),f(t)`$ and check the other visible values and inverse values. Require at least one surviving map on each cross-edge for the same three matchings $`p_0,p_1,p_2`$, with their shifted copies as above.

## Comparing contact requirements

Every remaining map $`g`$ on this cross-edge requires a single exterior vertex containing the following set among its contacts, namely the third point of the edge.

```math
 \{X_i(t),X_i(g^{-1}(\infty)),X_{i+1}(t),X_{i+1}(g(0))\}.
```

For either input $`j=t,\infty`$ let $`u`$ be its vertex from the table. If $`g(j)\in D\setminus\{t,b\}`$ then the output is in $`W`$ and is adjacent to $`u`$ by the square rule. Thus another required contact subset is $`\{u,X_{i+1}(t),X_{i+1}(g(j))\}`$. We do not assume the witnesses of different requirements to be distinct.

For two distinct sites $`u,v\in U`$ the number of exterior vertices seeing both is

```math
 2-\mathbf1_{u\text{ adjacent to }v}
   -\mathbf1_{u,v\text{ in the same part}}-|N_C(u)\cap N_C(v)|.
```

This subtracts the known common neighbours and uses the full common-neighbour equation. Reject a requirement with a pair of nonpositive count or with more than two sites in one part. If two requirements share a pair of count one, their witnesses coincide, so reject them together if their union fails the same test.

In each remaining triple of matchings the check finds a cross-edge on which every possible map either fails itself or is incompatible with every map on some other cross-edge. The other edge may depend on the map. This rules out the triple.

## Exact replay

Run [the checker](frame-rigidity.py) under Python 3. It constructs the 2,184 distinct fractional linear maps from nonsingular two-by-two matrices. The first column of counts includes all choices of $`h`$ of the indicated order. The second counts frame comparisons admitting two disjoint matchings after the mate test. The third requires a triple passing the cross-edge tests. The last two count triples before and after the contact test.

| Order | Frame comparisons | Disjoint pair | Some triple | Triples | Surviving triples |
|---:|---:|---:|---:|---:|---:|
| 2 | 3839 | 366 | 2 | 8 | 0 |
| 3 | 646 | 94 | 0 | 0 | 0 |
| 4 | 126 | 44 | 12 | 240 | 0 |
| 6 | 22 | 8 | 4 | 16 | 0 |
| 12 | 12 | 4 | 0 | 0 | 0 |

The zero column is enforced by the assertion on each triple. This completes the finite argument. With the same starting frame, [cross-root reconstruction](cross-root.md) forces the same exterior adjacency.

The additional option `--control` checks the actual maps on all 480 normalized choices in the graph of directed edges of the complete graph on five points. These are 20 triangles, six orders and four choices of the label one. The true matchings and all 12 cross maps survive in every case over the field of five elements. This tests the chart conventions and contact exclusions. This smaller graph does not meet the 99-point conditions.

[Source comparison and limits](cross-root-sources.md)
