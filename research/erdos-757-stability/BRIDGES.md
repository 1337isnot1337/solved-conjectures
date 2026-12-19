# A matching bridge bound on the perfectly matched part

**Partial result on I11, 11 December 2026.** We use the [star identity](../erdos-757-sidon-transversals/pairing.md) and the [residual argument](../erdos-757-sidon-transversals/residual.md), with their notation below. The target is the [component-free 6/11 inequality](I11.md). This step needs only linearity and maximum degree three. No resolution of Erdős 757 or I11 is claimed.

## A graph lemma

Let $M$ be a perfect matching on $c$ vertices and let $L$ consist of additional links. If $M$ is the only perfect matching in $M\cup L$, and that graph has $t$ components, then $L$ has an independent set of size at least $c/2+t$.

Indeed, [Kotzig's theorem](https://arxiv.org/abs/1402.0949) supplies a matching edge which is a bridge in any nonempty connected component. Delete both its endpoints. The remaining matching is again unique since any alternative would extend. Repeat to obtain an order, and now insert the paired vertices in reverse order, with all their links to vertices already present.

If the two new vertices together meet $b$ old components, the component count rises by $1-b$. Each old component can touch only one endpoint of the new edge or the edge was not a bridge. Thus at most $b$ of the two new vertices have any old neighbor. Summing $b$ gives $c/2-t$. The remaining vertices form an independent set for $L$, as desired.

## Application to triples

Take a linear subcubic triple system $H$ on $n$ points with $m$ triples. Choose a minimum transversal and assign each triple to a chosen point in it. Maximize the number $h$ of three-triple groups over all optimal choices. Their centers form a set $I$ of cubic points on disjoint stars, meaning that no triple has two such centers. Delete those $3h$ triples and call the remainder $R$.

No minimum transversal of $R$ can contain a point cubic in $R$. Otherwise adjoining $I$ and assigning all three triples to that point increases $h$. In particular the minimum cover of $R$ groups its triples in pairs and singletons. Pairing intersecting triples is matching in the intersection graph of $R$, so every maximum matching there gives an optimum cover by the points of matched intersections and one arbitrary point in each unmatched triple.

Use the [Gallai–Edmonds decomposition](https://math.mit.edu/~goemans/18438F09/lec3.pdf). Let $D$ consist of the triples missed by some maximum matching, $A$ their other neighbors, and $C$ all remaining triples. Write $a,c$ for the sizes of $A,C$, and $q$ for the number of components on $D$. Every perfect matching on $C$ extends to a maximum matching on the full graph.

Let $N_C$ count distinct points in the $C$ triples, $g$ those appearing three times there and $u$ those appearing once. Fix any perfect matching $M$ of the triples of $C$. Make $L$ the set of all links between triples of $C$ sharing a point counted by $g$. Such a link is in **no** perfect matching of $C$, since its point would be used in a minimum transversal of $R$. Thus $M$ is unique in $M\cup L$. Write $t$ for its number of components, taking $t=0$ for the empty graph.

By the graph lemma, at least two occurrences of every point counted in $g$ lie among at most $c/2-t$ triples. Each such triple has room for at most two of these occurrences, since its matched point is not cubic. Therefore

```math
g\le c/2-t,\qquad
4N_C=6c+2u-2g\ge5c+2u+2t.
```

## Remaining costs

For a component $K$ of the graph on $D$ let $k_K$ be its number of triples and $j_K$ the number of points appearing just once among them. No point of a $D$ triple is cubic in $R$, since that triple may be exposed and its covering point chosen arbitrarily. Hence $K$ has $(3k_K+j_K)/2$ distinct points. Write $\Delta=n-m$ and let $z$ count points outside $I$ on no triple of $R$.

The unused incidences $3-\deg_R(x)$ summed over points outside $I$ give $6h+3\Delta$. Count them on the disjoint point sets supporting $K$, on the support of $C$ and at the $z$ points, subtracting at most $3a$ incidences from $A$. We find

```math
6h+3\Delta\ge\sum_K\frac32(k_K+j_K)+3N_C-3c+3z-3a.
```

As $m-2\tau=h-q+a$ and $m=3h+a+c+\sum_K k_K$, it follows that

```math
\begin{aligned}
2(3n+2m-11\tau)
&=8h+6\Delta-11q+10a-c-\sum_K k_K
\\ &\ge 2\Delta+6a+4z+4N_C-5c+\sum_K(k_K+2j_K-11)
\\ &\ge 2\Delta+6a+4z+2u+2t+\sum_K(k_K+2j_K-11).
\end{aligned}
```

In particular the entire matched-part term has the right sign at I11 weights. Each $k_K$ is odd and $j_K$ is positive and odd. For one or three triples there must be at least three singleton occurrences by linearity. The only negative summands are now

| $k_K$ | $j_K$ | Cost |
| --- | --- | --- |
| 1 | 3 | 4 |
| 3 | 3 | 2 |
| 5 | 1 | 4 |
| 7 | 1 | 2 |

Thus a violation in the sparse class needs a total cost from these four kinds strictly greater than $2\Delta+6a+4z+2u+2t$. Controlling this remainder is open here.
