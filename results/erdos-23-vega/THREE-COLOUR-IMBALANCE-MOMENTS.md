# Switching both colours bounds the second and fourth moments

This note supplies necessary inequalities for [Erdős #23](https://www.erdosproblems.com/23) in the three-colourable case. They apply to every properly three-coloured graph with product weights, even in the presence of triangles. In particular they can be used alongside the [rooted cut bound with a directional error term](https://github.com/1337isnot1337/solved-conjectures/blob/233024dd5f8f5ea685c682c736230a87372614a8/research/erdos-triangle-free-bipartization/ROW-BALANCED-THREE-CUT.md#explicit-imbalance-formula-and-tolerance). No degree regularity or equal class sizes are assumed.

Normalize vertex mass to one and write the three independent classes as $A_i$ with masses $a_i$. Write $e_{ij}$ for the edge mass between classes $i,j$, counting each edge just once. Let $B$ be any lower bound on the minimum monochromatic edge mass. Set
```math
 h_{ij}=e_{ij}-B,\qquad H=\sum_{i\lt j}h_{ij},
 \qquad J=\sum_{i\lt j}h_{ij}^2.
```
Each $h_{ij}$ is nonnegative, since putting just the two indicated classes on the same side gives a cut of cost $e_{ij}$. At a vertex of colour $i$ let $d_j,d_k$ be the weighted degrees into the other two classes and put $D=\lvert d_j-d_k\rvert$. Integrals are with respect to vertex mass. Define $V=\int D^2$ and $Q=\int D^4$.

**Theorem.** The class-weighted second moment satisfies
```math
 \sum_i a_i\int_{A_i} D^2\ \le
 \sum_{i\lt j}a_i a_j h_{ij}+2J. \tag{1}
```
In addition, for every $s>0$ and $0\le v\le1$, put
```math
 \lambda=v^3,\qquad t=\frac{2s(1+v+v^2)}{3(1+v)}.
```
Then
```math
 \frac{3V}{2s}-\frac{Q}{2s^3}
 \ \le\ (1+\lambda)H+\frac{2(1-\lambda)J}{t^2}. \tag{2}
```
These are polynomial tests using at most four and five vertices respectively. For example, to expand $Q$ take a root and four other independent samples. Demand that all four are neighbours of the root. For each of two disjoint pairs of these neighbours score $+1$ if their colours agree and $-1$ otherwise. The expected product of the scores, with zero for failure of the adjacency demands, is $Q$. Samples are with replacement in a weighted finite graph.

## The two-colour switch

Start with $A_i,A_j$ together and $A_k$ alone. Use
```math
 X=(d_j-d_k)_+\ \text{on }A_i,\qquad
 Y=(d_i-d_k)_+\ \text{on }A_j.
```
Moving all vertices with a positive gain on just one of the two classes gives
```math
 \int_{A_i}X\le h_{ij},\qquad \int_{A_j}Y\le h_{ij}. \tag{3}
```
Now move vertices of the two classes independently with probabilities $p,q$ respectively, each zero at vertices with zero gain. The sum of individual gains counts twice each edge joining moved vertices, although those edges stay monochromatic. Thus
```math
 \int_{A_i}Xp+\int_{A_j}Yq\le
 h_{ij}+2\left(\int_{A_i}p\right)\left(\int_{A_j}q\right). \tag{4}
```
Here the correction uses the complete bipartite rectangle as an upper bound on the moved edge mass. This is a choice of switches in the [one-shore optimization](https://github.com/1337isnot1337/solved-conjectures/blob/233024dd5f8f5ea685c682c736230a87372614a8/research/erdos-triangle-free-bipartization/FOUR-COLOUR-SWITCHING.md), with a quantitative estimate chosen for its expression in moments.

Take $p=X/a_j$ and $q=Y/a_i$, which lie in the unit interval. Multiply (4) by $a_i a_j$ and apply (3). If a class is empty, the same resulting inequality holds trivially. Sum over the three pairs. Each vertex contributes the square of its positive directional difference once, or zero in a tie. This gives (1).

Next take $p=\min(X/t,1)$ and $q=\min(Y/t,1)$. By (3) and (4), summing as before,
```math
 \int D\min(D/t,1)\le H+2J/t^2,\qquad
 \int D\le 2H. \tag{5}
```
Use the first inequality with weight $1-\lambda$ and the second with weight $\lambda$. For $z\ge0$ one has
```math
 \lambda+(1-\lambda)\min(z/t,1)
 \ \ge\ \frac{3z}{2s}-\frac{z^3}{2s^3}.
```
Indeed with $r=z/s$, the difference is $(r-v)^2(r+2v)/2$ for $z\le t$ and $(r-1)^2(r+2)/2$ otherwise. Multiplication by $D$ and integration prove (2).

## Sharpness and use

For the balanced five-cycle with colours $1,2,1,2,3$ in cyclic order, take $B=1/25$. The class masses are $2/5,2/5,1/5$ and the only positive excess is $h_{12}=2/25$. Exactly two vertices have $D=2/5$ and the others have $D=0$. Both sides of (1) equal $16/625$. Equality holds in (2) at $v=1$, $s=2/5$.

With $v=1$ and $H>0$, optimizing (2) gives $Q\ge V^3/(4H^2)$, also obtainable from (5) by interpolation. The other values of $v$ retain the separate squared excesses in $J$. For instance if $V>0$ and $D\le L$ everywhere, a necessary condition is
```math
 (3s^2-L^2)V \le 2s^3(1+\lambda)H+
 \frac{4s^3(1-\lambda)}{t^2}J.
```
One can substitute $B=1/25$ in a search for a counterexample. The estimates restrict the distribution of the directional error. Combined with [a six-draw certificate](THREE-COLOURS.md), they give the sharp cut bound for all three-colourable triangle-free graphs. The unrestricted question remains open.

[Coordination and checks](https://github.com/1337isnot1337/solved-conjectures/issues/1097). Author argument only, no independent review or Lean verification.
