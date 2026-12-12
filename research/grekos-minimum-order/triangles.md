# An oriented graph for the short differences

We need a graph on exactly $`q+1`$ vertices for the [projective labels](labels.md), with $`q=t^2`$ for a large odd prime power $`t`$. Throughout, a triangle has a choice of two cyclic orientations. A parity condition on a triple of triangles prescribes the sum modulo two of their three orientation bits, in any fixed reference convention.

**Graph lemma.** There is a simple graph on $`t^2+1`$ vertices of maximum degree $`O(t)`$ whose edges are partitioned into $`\Theta(t^3)`$ triangles. These are all its triangles. Designate $`O(t\log t)`$ of them as special. The following holds for **any** collection of disjoint triples of nonspecial triangles, each with a prescribed parity. Disjoint here means that a triangle occurs at most once. Inside each triple the three triangles must also be vertex-disjoint.

There is a random orientation, obeying all the prescriptions, with these properties.

* Every triangle is cyclic. On every four-cycle the number of forward edges in a traversal is odd.
* On the nonspecial triangles the orientation bits are uniform subject only to the stated parities.
* With probability tending to one, each ordered pair of distinct vertices is joined by a directed path of length at most three.

All probability bounds are uniform over the prescriptions.

## The base graph

Use the orthogonal polarity graph of the projective plane over $`\mathbb F_t`$, keeping just the nonisotropic points for the dot product. For background on this graph and its connection to Sidon sets see [Tait and Timmons](https://doi.org/10.1002/jgt.21890). We give the needed properties directly.

Write $`Q(x)=x\cdot x`$ for a vector representative. There are $`t+1`$ isotropic points on the nonsingular conic $`Q=0`$, so there are $`t^2`$ vertices. The conic count follows by parametrization by lines through a point, which exists since the two sets of values of $`x^2`$ and $`-1-y^2`$ each have size $`(t+1)/2`$. Adjacency is orthogonality. Each vertex has $`t+O(1)`$ neighbors, since a line meets the conic at most twice. Two distinct vertices have at most one common neighbor, so there is no four-cycle. Every edge has exactly one common neighbor, since the plane spanned by two orthogonal nonisotropic vectors is nondegenerate. Thus every edge is in exactly one triangle.

For two distinct nonadjacent vertices $`u,v`$, there are $`t+O(1)`$ simple paths $`u,a,b,v`$ of length three. Indeed

```math
a\in u^\perp,\qquad b=a^\perp\cap v^\perp
```

gives a projectivity between the two lines because $`u\cdot v\ne0`$. At most four choices are lost to isotropic points. Remove also paths with two consecutive edges in the same triangle. Such paths require $`a`$ or $`b`$ to be a common neighbor, hence cost $`O(1)`$ choices. Any fixed edge is on only $`O(1)`$ of these paths, by the bijection.

## Adding the missing vertex

Let $`k=\lceil C\log t\rceil`$, where $`C`$ is a sufficiently large absolute constant. Choose $`k`$ pairs of vertices $`(u_i,v_i)`$ independently. For each pair take a uniform tangent line to the conic and two uniform ordered distinct nonisotropic points on it. Call the $`2k`$ points anchors. The marginal distribution of an anchor assigns probability $`O(t^{-2})`$ to each point, since at most two tangents pass through it.

The two points of a pair have no common neighbor and are not adjacent. Their span has an isotropic radical and its rank-one form is nonzero on both points. The unique common perpendicular is isotropic. Add a vertex $`*`$ and the triangles

```math
*\longrightarrow u_i\longrightarrow v_i\longrightarrow * .
```

Call a base triangle containing an anchor a star triangle. For each path $`u_i,a,b,v_i`$ in the base graph call the triangle on its middle edge an interior triangle for pair $`i`$. Its vertices are $`a,b,c`$, where $`c`$ is perpendicular to both $`a,b`$. It contains neither anchor of the pair. Only $`a`$ is perpendicular to $`u_i`$ and only $`b`$ to $`v_i`$. Indeed neither $`a`$ nor $`b`$ is a common neighbor, and if $`c`$ were perpendicular to $`u_i`$ the common perpendicular of $`a,c`$ would be $`u_i=b`$, impossible. Thus distinct paths of this pair have distinct interior triangles.

### Choosing the anchors

We record four properties that hold simultaneously with probability tending to one.

1. The anchors are distinct, no two are adjacent in the base graph and no three are collinear.
2. All interior triangles are different, none is a star triangle, and each vertex belongs to $`O(1)`$ interior triangles.
3. At an anchor $`a`$, the edges from $`a`$ to the common neighbors of $`a`$ and other anchors, whenever these neighbors exist, belong to distinct base triangles.
4. For any nonanchor $`w`$, there are $`O(1)`$ ordered pairs of anchors $`a,b`$ from different pairs for which

```math
w\in\langle a,b\rangle
\qquad\text{or}\qquad
Q(a)(w\cdot b)=(a\cdot w)(a\cdot b).
```
Here $`\langle a,b\rangle`$ denotes the projective line they span.

For property 1 use the marginal bound on points and lines, conditioning on a whole chosen pair when necessary. Each exceptional probability is $`O(1/t)`$ or smaller and there are only polynomially many in $`k`$.

For property 2, a fixed triangle is interior for a random pair with probability $`O(t^{-2})`$. Specify its middle edge in order as $`a,b`$. There are $`O(t)`$ choices of the first anchor on $`a^\perp`$. Each has at most two tangents, and each tangent meets $`b^\perp`$ in one point since $`b^\perp`$ is not tangent. There are $`\Theta(t^3)`$ possible ordered pairs. A union bound over the $`O(t)`$ interior triangles of one pair handles coincidences with any other pair. The same count and the marginal bound handle a star at an unrelated anchor. For a fixed vertex, membership in some interior triangle of a random pair has probability $`O(1/t)`$ by summing over the triangles through that vertex. With high probability no vertex has membership for four different pairs, by independence and a union bound over $`t^2`$ vertices. Within one pair, a vertex occurs at most once in each of the three roles $`a,b,c`$. In the last role it determines $`a`$ by common perpendicularity with $`u_i`$.

For property 3, two other anchors $`b,d`$ with common neighbors at $`a`$ must belong to pairs different from that of $`a`$. Coincidence of the two neighbors requires collinearity. Orthogonality of the neighbors requires

```math
Q(a)(b\cdot d)=(a\cdot b)(a\cdot d)
```

by the dot product of the two cross products. For fixed $`b,d`$ this is a nontrivial quadratic in $`a`$, since $`Q`$ has rank three whereas the product on the right has rank at most two. If $`b\cdot d=0`$ the product is still a nonzero polynomial. Its zero set has $`O(t)`$ points. Conditioning on $`b,d`$ and taking a union bound proves property 3.

For property 4 fix $`w`$, and put an edge between two pair indices if the event holds in either order for some choice of anchors from them, always excluding anchors equal to $`w`$. Given either pair, this edge has conditional probability $`O(1/t)`$. For the first condition use the line through $`w`$ and the fixed anchor. The second condition for fixed $`a`$ is a nontrivial linear equation on $`b`$ since $`w\ne a`$. For fixed $`b`$ it is a nontrivial quadratic as before. A star with four edges or a matching of four edges among pair indices has probability $`O(t^{-4})`$ for each specified choice, by conditional independence or independence respectively. Summing over $`O(k^8)`$ choices and over $`w`$ still gives a probability tending to zero. With neither such star nor matching there are only constantly many edges because the endpoints of a maximal matching cover all edges. This finishes the choice.

## The orientation bits

Fix the anchors as above. All star and interior triangles and the added triangles are special. Property 1 and the common-neighbor condition for a tangent pair show that the only new triangles are the ones added. Every four-cycle is of one of the following types.

* A cycle through $`*`$ uses a common neighbor of two anchors and the two edges to $`*`$. It cannot use another new edge, since there are no base edges between anchors and the new edges between them are a matching.
* A cycle avoiding $`*`$ uses one new matching edge and a base path of length three between its ends. Two matching edges would need base edges between anchors.

For the first type, impose odd forward parity by linking the two star bits involved, choosing uniformly one of the two assignments. These links are disjoint by properties 1 and 3. Choose all other star bits independently and uniformly. For the second type, set the interior triangle bit to give odd parity, using the two star bits on the outside edges of the path. These assignments are consistent by property 2. Each star bit is used for at most two interior assignments, since it contains just two edges at its anchor and a specified outside edge determines a path. All remaining triangles take independent fair bits except for the prescribed triples, each of which takes an independent uniform assignment of its required parity.

### Paths between base vertices

An adjacent pair is covered in both directions within its cyclic triangle. For any nonadjacent $`x,y`$ use the $`t+O(1)`$ paths above with three distinct triangles. Discard paths as follows.

* Discard those whose first or last triangle is interior or is a linked star. For an anchor endpoint there are $`O(k)`$ links there. At a nonanchor endpoint there are only $`O(1)`$ incident star triangles because its perpendicular line contains at most two anchors and each incident edge has one triangle. Discard all such incident star triangles at nonanchor endpoints.
* Discard paths whose middle triangle is a star. There are $`O(k)`$ of these. If a middle endpoint is an anchor use the projectivity. If the third vertex is an anchor $`a`$ distinct from $`x,y`$, the first inner vertex is perpendicular to both $`a,x`$, so is determined. An anchor equal to $`x`$ or $`y`$ in this role would repeat a consecutive triangle.
* Discard paths whose middle triangle is determined by any linked star bit. This costs $`O(k^2)`$ choices by the bound on uses of each bit.

For a remaining path with ordinary middle bit, its three required orientations have probability $`1/8`$. A prescribed triple cannot comprise all three because consecutive triangles share a vertex, and any two bits within a prescribed triple are independent. For an interior middle triangle its bit is the sum modulo two of two unlinked star bits and a constant. At least one of these independent bits is outside the two endpoint triangles. Otherwise the endpoints would be exactly the two anchors of its pair, which are now adjacent. The same success probability follows.

Each path uses constantly many independent random choices, and each such choice affects only constantly many paths for these endpoints, by the bounds on bit uses and edge occurrences. A greedy selection leaves $`\Omega(t)`$ independent trials. The failure probability is exponentially small in $`t`$.

### Paths at the added vertex

For a nonanchor $`w`$ try paths $`*,a,c,w`$ for $`a=u_i`$ and the reverse paths for $`a=v_i`$, with $`c`$ the common perpendicular of $`a,w`$. Only $`O(1)`$ trials in either direction are lost to the following exclusions.

* An anchor adjacent to $`w`$ is on its perpendicular line. A missing common neighbor puts the anchor on a tangent through $`w`$, of which there are at most two. Use property 1.
* If the star bit on $`a,c`$ is linked, $`c`$ is equal or perpendicular to the common neighbor of $`a`$ and another anchor $`b`$. These are the cases in property 4.
* Discard a last edge $`c,w`$ in a star or interior triangle. There are only constantly many such edges at $`w`$, and a given $`c`$ has at most two anchors on $`c^\perp`$.

The first edge at $`*`$ is already correct. The unlinked star and the last triangle are independent and fair. Each random choice again occurs in constantly many trials, since the last triangle has only two edges at $`w`$ and the prescriptions have size three. Thus the failure probability is at most $`\exp(-c_0 k)`$ for an absolute $`c_0\gt0`$. Choose $`C`$ sufficiently large and sum over all ordered pairs, including the earlier base pairs. This proves the lemma.
