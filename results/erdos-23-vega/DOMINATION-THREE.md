# Three dominating vertices suffice for the Erdős cut bound

**Theorem.** Let $G$ be a triangle-free graph with a dominating set of size at most three. Give its vertices arbitrary nonnegative weights of sum $M$. Some bipartition misses edge weight at most $M^2/25$ with product edge weights. This also holds for every graph admitting a homomorphism into such a $G$.

A dominating set need only have a neighbour at every vertex *outside* the set. In particular this proves the sharp bound when a vertex of degree at most three has every other vertex within distance two, by taking its neighbours. The one-vertex case is immediate. A maximal triangle-free graph of order at least two has this distance property at every vertex, since each nonedge must have a common neighbour. A counterexample to [Erdős Problem 23](https://www.erdosproblems.com/23) can be made maximal by adding edges, which can only increase the minimum cost. It would then have minimum degree and domination number both at least four.

The result includes four-chromatic graphs. For instance in the Mycielskian of a five-cycle take two nonconsecutive original vertices and the apex. They dominate. A three-colouring would allow each original vertex of the apex colour to be recoloured with its twin's colour, leaving a two-colouring of the cycle. The five-cycle itself shows sharpness of the constant.

## The template

The [three-colour theorem](THREE-COLOURS.md) handles a dominating set with at most two vertices. For two independent vertices, use their neighbourhoods as two independent classes, resolving overlap arbitrarily, and put the dominating vertices in a third class. Adjacent dominating vertices already have neighbourhoods covering the graph. The case of one dominating vertex is immediate.

With three dominating vertices, if each has a neighbour in the triple then their three neighbourhoods cover the graph. If just two are adjacent, first use the neighbourhood of the isolated member as one class. Cover the rest except that member by the other two neighbourhoods. The isolated member can join either of the latter classes. Thus only an independent triple $X_1,X_2,X_3$ remains.

Group all other vertices by their exact nonempty sets of neighbours in the triple. Use $S_i$ for the singleton profile $i$, $Y_i$ for the pair omitting $i$, and $O$ for the triple profile. Intersecting profiles cannot be adjacent. Hence the only possible edges outside the induced tripartite graph on $`S=\bigcup_i S_i`$ are the following, with all indices in $`\{1,2,3\}`$.

- $X_i$ and $Y_i$ each see $S_i$.
- $X_i$ sees $O$ and $Y_j$ for $j\ne i$.

Complete all these attachments. This preserves triangle-freeness since the neighbours prescribed for a vertex of $Y_i$ form an independent set, and the other attachments are already present. Combine each of $Y_i,O$ into a single vertex with its aggregate mass. A cut on the combined template pulls back at the same cost in the completion. More generally pushing masses forward along a homomorphism and pulling a cut back cannot increase its cost, since target edge weights include every contribution from source edges. This proves the homomorphism assertion once we prove the bound on the template.

If $O$ has zero mass, retain colour $i$ on $S_i$ and give both $X_i,Y_i$ the next colour cyclically. The positive support is three-colourable. Otherwise suppose the completed template violates the bound. Normalize to total mass one and maximize the minimum cost $\beta$ over the weights on that template. All subsequent claims concern this maximizer, dropping zero masses. In particular $O$ still has positive mass.

Write $B=1/25$ and use exact decimals below. By the [first-order and density arguments](THREE-COLOURS.md#constraints-at-a-smallest-counterexample), the unordered edge mass is at most $0.16$ and every weighted degree is at most $0.5$. Indeed those arguments require just an interior maximizer on its positive support, triangle-freeness and $\beta>B$ for the density bound. We also have a law on optimal cuts with expected monochromatic degree $2\beta$ at each vertex of positive mass.

Use masses $s_i,u_i,v_i,o$ for $S_i,X_i,Y_i,O$ respectively. Define
```math
 s=\sum_i s_i,\qquad U=\sum_i u_i,\qquad
 r_i=u_i+v_i,\qquad T=\sum_i r_i=1-s-o.
```
The degree of $O$ is $U\ge4\beta>0.16$. Its monochromatic degree in any optimum is the smaller of the two masses into which the cut splits its neighbours. This is at most $U-u_i$ for each $i$. Taking expectations yields
```math
 u_i\le U-0.08,\qquad r_i\le T-0.08. \tag{1}
```

## Five cuts and three link inequalities

For $`\{i,j,k\}=\{1,2,3\}`$ let $x_i$ be the mass of edges between $S_j$ and $S_k$. Write
```math
 X=\sum_i x_i,\qquad f_i=o u_i+u_j v_k+u_k v_j,\qquad
 F=\sum_i f_i,\qquad L=\sum_i s_i r_i.
```
The whole edge mass is $e=X+F+L$. Put $S_i$ opposite $S_j,S_k$, each $X_l,Y_l$ opposite $S_l$, and $O$ opposite $X_j,X_k$. This costs $x_i+f_i$. Thus $h_i=x_i+f_i-B$ is positive. With $H=\sum_i h_i$ we have $L+H=e-3B\le0.04$.

For two more cuts, take an optimal cut of $S$. Outside $S$ take all $X_i$ opposite all $Y_i,O$, with the two possible orientations. The sum of the two costs is $2\beta(S)+L$. Together with the first three cuts this gives
```math
 5B \lt e+2\beta(S)\le 0.16+0.08s^2,
```
using the three-colour theorem on $S$. In particular $s^2>1/2$, so $s>0.707$, $0.16\le T\lt0.293$, and
```math
 F\le U(1-s-U)\le 0.16(0.84-s)\lt 0.0224. \tag{2}
```
The middle inequality uses monotonicity for $U\ge0.16$.

For a vertex in $S_i$ write $d_j,d_k$ for degrees into $S_j,S_k$, $d=d_j+d_k$ and $D_i=\lvert d_j-d_k\rvert$. Integrals are with respect to mass. In the class cut costing $x_k+f_k$, each vertex of $S_i$ can gain $d_j-d_k-r_i$ by switching. All vertices with positive gain can do so together, since $S_i$ is independent. Apply this also with $j,k$ exchanged to find
```math
 \int_{S_i}(D_i-r_i)_+\le h_j+h_k.
```
Since $D_i+r_i\le d+r_i\le0.5$, this bounds the integral of $D_i^2$ by $s_i r_i^2+(h_j+h_k)/2$. Use $d^2\ge d/2-1/16$, obtained by squaring $d-1/4$. For $P_i=\int_{S_i} d_jd_k$ this gives
```math
 4P_i=\int_{S_i}(d^2-D_i^2)\ge
 (x_j+x_k)/2-s_i/16-s_i r_i^2-(h_j+h_k)/2.
```
The endpoints of any edge between $S_j$ and $S_k$ have disjoint neighbourhoods in $S_i$. Integrating the sum of those two degrees over the link gives $P_j+P_k\le s_i x_i$. Inserting the preceding lower bounds, the terms in $h_j,h_k$ cancel because $x_l-h_l=B-f_l$. Put
```math
 c=0.0975=4B-1/16,\qquad
 A=0.08-s/16-F/2,\qquad R_i=\sum_{j\ne i}s_jr_j^2.
```
The three inequalities become
```math
 (c+4h_i)s_i\ge A+(4s_i-0.5)f_i-R_i. \tag{3}
```

## Finishing the scalar bound

By (2), $A\ge0.0128+0.0175s>0.0251$. Also the degree cap gives
```math
 s_i/2\ge x_j+x_k\ge0.08-F+f_i\ge0.0576+f_i.
```
Hence $`(4s_i-0.5)f_i\ge(8f_i-0.0392)f_i\ge-0.0392^2/32>-0.0001`$. We can use $0.025$ as a first lower bound on $A+(4s_i-0.5)f_i$.

Multiply (3) by $r_i/(c+4h_i)$ and sum. Cauchy–Schwarz and (1) give
```math
 \sum_i\frac{r_i}{c+4h_i}\ge
 \frac{T^2}{cT+4\sum_i r_i h_i}\ge\frac T{c+bH},
 \qquad b=4(1-0.08/T).
```
The error is bounded by
```math
 \sum_i\frac{r_i R_i}{c+4h_i}\le
 \frac1c\sum_j s_jr_j^2(T-r_j)\le\frac{T^2 L}{4c}.
```
Consequently
```math
 0.025\le\left(\frac cT+\frac T4\right)
 (0.04-H)(1+bH/c). \tag{4}
```

The first factor decreases throughout the allowed range. The following substitutions first force $T\lt0.168$, then $H\lt0.007$.

1. For $T\ge0.2$, use $b\le3$. The last two factors have product at most $`0.04+(0.12-c)^2/(12c)\lt0.041`$ by completing the square. At $T=0.2$ the first factor times $0.041$ is less than $0.025$.
2. For $T\le0.2$, we have $b\le2.4$ and $0.04b\le c$, so the product is decreasing in $H$. At $T=0.168$ the first factor times $0.04$ is less than $0.025$.
3. For $T\lt0.168$, use $b\le2.1$. If $H\ge0.007$, the right side is at most $`(c/0.16+0.16/4)(0.033)(1+2.1\cdot0.007/c)\lt0.025`$.

Now $R_i\le(T-0.08)L\le0.088\cdot0.04$. Inequality (3) gives
```math
 s_i\ge\frac{0.025-0.088\cdot0.04}{c+0.028}>0.17.
```
Thus $4s_i-0.5\ge0.18$. Repeat the summation of (3), keeping this time the positive terms in $f_i$. Since $`\sum_i r_i f_i\ge o\sum_i u_i^2\ge oU^2/3`$, we get
```math
 L\left(1+\frac{T^2}{4c}\right)
 \ge \frac{AT}{c+bH}+\frac{0.18\,oU^2}{3(c+4H)}.
```
Multiply by $(c+bH)/T$. The coefficient of $o$ on the right is at least
```math
 \frac{0.18\cdot0.16^2 c}{3\cdot0.168(c+0.028)}>0.007.
```
The same upper bound as in (4) and $o\ge0.832-s$ now imply
```math
 \begin{aligned}
 0.04(c/0.16+0.16/4)
 &\ge A+0.007o
 \\ &\ge 0.0128+0.0175s+0.007(0.832-s)
 \\ &>0.0260475.
 \end{aligned}
```
The left side is $0.025975$. This contradiction proves the theorem.

The [earlier degree-three reduction](https://github.com/1337isnot1337/solved-conjectures/blob/233024dd5f8f5ea685c682c736230a87372614a8/research/erdos-triangle-free-bipartization/DEGREE-THREE-ROOT.md) gave the five-cut estimate and left a large tripartite core. The new ingredient here is (3) and its weighted sum, using the three-colour theorem where indicated. This remains a partial result for [Erdős #23](https://github.com/1337isnot1337/solved-conjectures/issues/1097). The proof has author checks only and no Lean verification.

**Author checks, 12 December 2026.** All constants were checked as rational numbers. In a separate control with two vertices in each singleton class, 1,699 of the 4,096 possible cross-class masks were triangle-free. Attach all seven exterior vertices. For three choices of integer mass vectors, 4,848 weighted instances in total satisfied the degree cap. Enumerating all 4,096 cuts up to reversal for each such instance checked the class costs, the sharp bound and (3) with the actual minimum in place of the lower bound throughout its derivation. These finite controls are supplementary to the argument. The only essential computation added by the two theorems together is the [three-colour certificate](check_three_colours.py).
