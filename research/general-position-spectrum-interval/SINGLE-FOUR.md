# One internal contact

Use the [split formula](LOW-SPLIT.md#a-score-formula). In the traceable part $`A`$, suppose there is a unique contact $`z`$ and no Hamilton path can end there. Attach an extra sink adjacent only to $`z`$. A set in $`A`$ is compatible when it remains in general position on adding that sink. Write $`g,s,r`$ for the ordinary score, the largest compatible size and the largest size of a general position set unable to reach $`z`$.

**Lemma.** If $`|A|\ge4`$ there is an orientation with $`g\le3`$ and either $`s=3`$ or $`r\ge2`$.

Suppose otherwise. In any Hamilton order make one endpoint $`v`$ a sink and orient the remaining path geodesically in either direction, with its chords backwards. Each such orientation has score at most three. Since $`v`$ cannot reach $`z`$, every other vertex must reach $`z`$, or those two vertices would give $`r\ge2`$. Reversing the order of the remaining path reverses every arc there. It follows that the orientation on $`A-v`$ is strongly connected. In particular, deleting any Hamilton endpoint leaves minimum degree at least two. The two endpoints are nonadjacent, or the resulting spanning cycle could be opened at $`z`$.

In each test below we ask if $`v,x,y`$ are compatible, with $`v,x,y,z`$ distinct. A failure requires a shortest route from one of $`x,y`$ through the other to either $`v`$ or $`z`$. Indeed neither sink can occur internally, and the extra sink has $`z`$ as its only neighbour. Every test must fail under our assumption.

## At least two vertices on each side

Take a Hamilton order $`L=p_0,p_1,\ldots,p_n=R`$ with $`z=p_k`$ and $`2\le k\le n-2`$. Write $`p=p_1`$ and $`x=p_{k+1}`$.

1. Make $`L`$ a sink and follow the order backwards from $`R`$ to $`p`$. Test $`L,p,R`$. Since deletion of $`R`$ leaves $`L`$ with at least two neighbours, a chord into $`L`$ from beyond $`p`$ exists. Thus $`R`$ reaches $`L`$ sooner than via $`p`$, and reaches $`z`$ earlier on the geodesic. Also $`p`$ points directly to $`L`$. Hence a shortest path from $`p`$ to $`z`$ goes through $`R`$. It has length at least $`n-k+1`$. The vertex $`p_i`$ immediately before $`R`$ has $`i\lt k`$, since otherwise $`p_i`$ could go straight to $`z`$ along the path. Reverse the orientation on $`A-L`$. **Every route from $`z`$ to $`p`$ now has length at least $`n-k+1`$.**

2. Make $`R`$ a sink and follow the order forwards from $`L`$. Test $`R,L,x`$. The edge $`p_iR`$ and the earlier contact $`z`$ exclude routes from $`L`$ to $`R`$ or $`z`$ through $`x`$ on a shortest path. Thus a shortest path runs from $`x`$ through $`L`$ to $`R`$ or $`z`$. In the first case $`x`$ reaches $`L`$ within $`n-k-1`$ steps, since it can reach $`R`$ in that many. In the second, the last vertex $`p_j`$ before $`L`$ satisfies $`j\gt k`$, since otherwise $`p_j`$ could go straight to $`z`$ along the path. Then $`x`$ can follow the order to $`p_j`$ and take the edge to $`L`$ in $`j-k\le n-k-1`$ steps. Both routes to $`L`$ avoid $`R`$ and survive when $`L`$ is made a sink instead.

3. Make $`L`$ a sink and follow the order forwards from $`p`$. Test $`L,p,x`$. No shortest route from $`p`$ to $`L`$ or $`z`$ uses $`x`$. Every route from $`x`$ to $`p`$ takes at least $`n-k`$ steps by prepending $`z\to x`$ and using step 1. Thus no shortest route from $`x`$ to $`L`$ uses $`p`$, by step 2. A shortest path must run from $`x`$ through $`p`$ to $`z`$. It has length at least $`(n-k)+(k-1)=n-1`$ and lies in $`A-L`$, which has only $`n`$ vertices. It therefore visits them all, ending with $`p,p_2,\ldots,z`$. The remaining vertices have to occur in forward order, since no arc advances more than one position.

Consequently the following path is geodesic.

```math
 p_{k+1},\ldots,R,p_1,\ldots,z.
```

In particular $`Rp_1`$ is present. There is no other edge from ranks $`k+1,\ldots,n`$ to ranks $`1,\ldots,k`$ except the consecutive edge $`zx`$. Every other edge would point forward on this new path and shorten it.

Applying this conclusion to the reversed order gives $`Lp_{n-1}`$. Together the two forbidden-edge conditions show that $`z`$ has degree two. Rotate using $`Rp_1`$ to obtain $`L,p_1,R,\ldots,p_2`$. If $`k=2`$ this ends at $`z`$. If $`k=3`$ then deleting the endpoint $`p_2`$ leaves $`z`$ of degree one. If $`k\ge4`$ this rotated order again has at least two vertices on either side of $`z`$. The reverse conclusion forces $`Lp_3`$. Now $`p_2,p_1,L,p_3,\ldots,R`$ is a Hamilton order with the same spacing property. The reverse conclusion forces $`p_2p_{n-1}`$, contrary to the forbidden edges for the original order.

## The contact is always second or penultimate

Take $`z=p_{n-1}`$ and put $`u=p_{n-2}`$, $`w=p_{n-3}`$. Besides $`z`$, the vertex $`R`$ has another neighbour $`p_i`$ by the degree condition. This cannot be $`L`$, and $`i=n-2`$ would allow the order to end at $`z`$. For $`1\le i\le n-4`$ the rotated order $`L,\ldots,p_i,R,z,u,\ldots,p_{i+1}`$ has at least two vertices on either side of $`z`$. Therefore $`n\ge4`$ and $`R`$ has exactly the neighbours $`z,w`$. Swapping $`u`$ and $`R`$ gives a Hamilton order, so the same conclusion holds for $`u`$.

Make $`R`$ a sink and direct the geodesic $`z,u,w,\ldots,L`$. Test $`R,u,L`$. No shortest path from $`L`$ to $`z`$ or $`R`$ can use $`u`$, since the only way into $`u`$ is via $`z`$, which points directly to $`R`$. The path $`u,w,R`$ rules out $`L`$ on a shortest route from $`u`$ to $`R`$. If $`z`$ had a neighbour $`p_j`$ with $`1\le j\le n-3`$, then $`u`$ could reach $`z`$ via $`p_j`$ before going through $`L`$. Thus $`z`$ has no such neighbour. Deleting $`R`$ leaves $`z`$ of degree at least two, so $`z`$ sees $`L`$. Rotate by $`Lz`$ to get $`u,w,\ldots,p_1,L,z,R`$. The forced neighbours of $`R`$ in this order are $`z,p_1`$. Hence $`w=p_1`$ and $`n=4`$.

This is the complete bipartite graph with parts $`\{w,z\}`$ and $`\{L,u,R\}`$. Orient it by

```math
 R\to z\to u\to w\to L,\qquad R\to w,\qquad z\to L.
```

The vertices $`w,L`$ cannot reach $`z`$. Every four vertices contain one of the geodesic triples $`(R,z,u)`$, $`(z,u,w)`$, $`(u,w,L)`$ or $`(R,w,L)`$. This gives $`g\le3`$ and $`r\ge2`$, the final contradiction.

The Lean proof uses [endpoint tests](GPSingleDefs.lean), [the middle case](GPSingleMiddle.lean), [rotations](GPSingleRotate.lean) and [the last case](GPSingleOuter.lean). The theorem `single_good` in [GPFour.lean](GPFour.lean) supplies this lemma to the [proof of all scores from four](ALL-FOUR.md#filling-the-low-range).
