# Cyclic edge connectivity and edge bipartization in quintic graphs

Let $`G`$ be a connected loopless quintic graph. Write $`\lambda_c`$ for the smallest width of a cut whose two shores contain cycles, taking it to be infinite if there is no such cut. Let $`\tau`$ be the minimum number of edges whose deletion makes $`G`$ bipartite. Put $`M=\lfloor 4\tau/5\rfloor`$.

- If $`\lambda_c>3M-5`$, then $`G`$ has a nowhere-zero three-flow.
- If $`\lambda_c>3M`$, then $`G`$ has a strongly connected modulo-three orientation. Every edge lies on a directed cycle in this orientation.
- If deleting $`q`$ vertices makes the graph bipartite, the conclusions also hold with $`M=\lfloor 8q/5\rfloor`$.

In particular a quintic counterexample would satisfy $`12\tau\ge5(\lambda_c+5)`$. These bounds apply to arbitrarily many exceptional edges or vertices.

## Balancing a maximum cut

Choose a bipartition maximizing the number of crossing edges. Its two classes $`A,B`$ have $`a,b`$ internal edges with $`a+b=\tau`$. Each vertex has at most two neighbors in its own class, counting multiplicities, since moving a vertex with three such neighbors increases the cut. Take $`A`$ as the larger class. Degree sums give $`5(|A|-|B|)=2(a-b)`$. Write $`|A|-|B|=2r`$, so $`a-b=5r`$.

At least $`a`$ vertices of $`A`$ are incident with an internal edge because the internal maximum degree is two. Greedily choosing nonadjacent vertices from this set discards at most three vertices per choice. Since $`a\ge5r`$, we can move $`r`$ pairwise nonadjacent such vertices from $`A`$ to $`B`$. This gives a bisection. Each chosen vertex removes at least one distinct internal edge from $`A`$, leaving at most
```math
                       a-r=(4a+b)/5\le4\tau/5 .
```
The two classes now have equal internal edge counts by regularity. If deleting $`q`$ vertices makes the graph bipartite, start with a proper coloring on the remaining vertices and insert the deleted vertices in any order. Give each the color that creates fewer monochromatic edges to vertices already colored. Each insertion creates at most two, so $`\tau\le2q`$.

## Strict and weak cut conditions

For any bisection let $`m`$ be the common internal edge count. Put $`\Delta(X)=|A\cap X|-|B\cap X|`$, and write $`d(X)`$ for the cut width. An orientation of divergence $`+3`$ on $`A`$ and $`-3`$ on $`B`$ exists precisely when $`3|\Delta(X)|\le d(X)`$ on all shores. Indeed these are the integral endpoint-assignment conditions for outdegrees four and one. Strict inequalities on all nonempty proper shores imply strong connectivity since a directed cut gives equality. [The integral orientation criterion](SMALL-ODD-CYCLE-TRANSVERSALS-IN-QUINTIC-GRAPHS.md#orienting-a-bisection-with-few-monochromatic-edges).

The signed degree sum on a shore gives $`5|\Delta(X)|\le2m+d(X)`$. The internal monochromatic edges of either color contribute at most $`2m`$ to the corresponding difference and the cut contributes at most its width. A forest shore of $`v`$ vertices and $`c`$ components has width $`3v+2c>3|\Delta(X)|`$. A forest complementary shore gives the same strict inequality by bisection. On every remaining nontrivial cut, $`d(X)\ge\lambda_c`$.

If the weak criterion fails, parity gives $`d(X)\le3|\Delta(X)|-2`$, since $`d(X)`$ and $`\Delta(X)`$ have the parity of $`|X|`$. Substitution into the signed degree bound gives $`|\Delta(X)|\le m-1`$ and then $`d(X)\le3m-5`$. Conversely, if $`d(X)>3m`$, the signed degree bound gives $`3|\Delta(X)|<d(X)`$. This proves both assertions using the bisection above.

## Circular flows across two bipartite shores of arbitrary width

Let $`p`$ be the finite cyclic edge connectivity of a connected loopless quintic graph. For **any** bisection with $`s`$ monochromatic edges of each sign and $`s<2p`$, its circular flow number satisfies

```math
          F_c(G)\le
          \max\left\{\frac{5p}{2p-s},\frac{3s+5}{s+2}\right\}.       \tag{1}
```

In particular, suppose a minimum cyclic cut of width $`p`$ has two bipartite shores. If each shore has equally large color classes, the original graph has $`F_c(G)<3`$ for **every wiring** of those shores that satisfies the cut hypothesis. If all cut edges have distinct endpoints, the bound improves to $`F_c(G)\le20/7`$ uniformly in $`p`$. More generally, the two shores can have unequal color classes: a nowhere-zero three-flow still exists if each absolute class-size difference is at most $`p/9`$.

Write $`d`$ for a cut width and $`\Delta`$ for its signed shore order. A bisection with $`|\Delta|/d\le R<1`$ on every nontrivial cut gives a circular $`2/(1-R)`$-flow. To see this, first prescribe integer outdegree $`(5+\sigma_v)/2`$ at each vertex with sign $`\sigma_v\in\{-1,1\}`$. Assigning one tail to each edge is feasible by the integral endpoint-matching criterion, since $`|\Delta|\le d`$ on all cuts. In this orientation the two directed cut sizes are $`(d+\Delta)/2`$ and $`(d-\Delta)/2`$. Putting capacities $`[1,r-1]`$ on each arc gives a circulation exactly when each directed cut's lower demand can be met by its opposite upper capacity. These inequalities say $`|\Delta|/d\le1-2/r`$. Taking $`r=2/(1-R)`$ proves the assertion. A circular flow with $`r\le3`$ also gives an integer nowhere-zero three-flow by integral circulation with capacities $`[1,2]`$. [Jaeger's balanced valuations, Theorem 1.36](https://iris.unimore.it/retrieve/e31e124f-2ae2-987f-e053-3705fe0a095a/PhD_Thesis_Mattiolo.pdf#page=31).

If both shores contain cycles, the signed degree bound above gives $`|\Delta|/d\le(p+2s)/(5p)`$. If a shore is a forest it has at most $`(d-2)/3`$ vertices, by quintic regularity. Consequently

```math
     \frac{|\Delta|}{d}
       \le\min\left\{\frac{d-2}{3d},\frac{d+2s}{5d}\right\}
       \le \frac{s+1}{3s+5}.
```

The two terms agree at $`d=3s+5`$, with the first increasing and the second nonincreasing. Balanced total sign allows either shore in these bounds. Converting the two ratios to circular flow bounds proves (1).

Color each balanced bipartite shore by its own two classes. Reversing all signs in one shore preserves the bisection and complements the set of monochromatic cut edges. Choose the smaller set. There are at most $`p/2`$ monochromatic edges in all, and degree balance gives the same number of each sign. Thus $`s\le p/4`$. The cyclic term in (1) is at most $`20/7`$, and the forest term is strictly below three. If the cut edges have distinct endpoints, all monochromatic edges form a matching. In a connected forest shore with $`x`$ positive and $`y`$ negative sites, delete the negative vertices. This leaves at most $`1+4y`$ components, each with at most two vertices, so $`x\le2+8y`$. The same holds with signs reversed. With $`d=3(x+y)+2`$ this yields $`27|\Delta|\le7d`$. Summing over components treats a disconnected forest. The forest ratio $`7/27`$ and the cyclic ratio $`3/10`$ now prove the uniform $`20/7`$ bound.

For unequal shore classes let $`a,b`$ be their signed class-size differences in any initial pair of colorings. The two relative signings have respectively $`T`$ and $`p-T`$ monochromatic edges and signed orders $`a+b`$ and $`a-b`$. In one signing write $`S`$ for that order and $`t`$ for its monochromatic edge count. The majority class contains $`t/2+5|S|/4`$ internal edges by taking the difference of the two class degree sums. Move $`|S|/2`$ majority vertices to balance. Whenever a majority internal edge remains choose one of its endpoints; otherwise finish with arbitrary majority vertices. Moving each vertex removes at least one majority edge until none remain and adds no edges in that class. In the resulting bisection the common monochromatic edge count is at most $`t/2+3|S|/4`$. Take the cheaper of the two relative signings. Averaging the bounds gives

```math
        s\le \frac p4+\frac38\bigl(|a+b|+|a-b|\bigr)
          =\frac p4+\frac34\max\{|a|,|b|\}.
```

At class-size difference at most $`p/9`$ this is at most $`p/3`$. Formula (1) gives $`F_c(G)\le3`$, strictly below three when both differences are smaller.

The two-shore test also tolerates nonbipartite interiors and cuts wider than the minimum. Take **any** cut of width $`w`$, any signings on its two shores, let $`f`$ be the total number of monochromatic edges internal to those shores, and put $`b_0=\max\{|a|,|b|\}`$. The internal contribution $`f`$ is constant in both relative signings. Repeating the averaging and balancing proof gives $`s\le w/4+f/2+3b_0/4`$. Hence

```math
                 3w+6f+9b_0\le4p \quad\Longrightarrow\quad F_c(G)\le3 .
```

In particular a minimum cut tolerates $`6f+9b_0\le p`$, without any spacing hypothesis on the internal monochromatic edges. At unbounded width, both the permitted number of internal errors and the permitted class-size imbalance can grow. The unproved existence step is to force suitable signs and a cut satisfying the inequality, or to give another construction for the remaining graphs.

## Full support at separated sockets

Let $`H`$ be a connected loopless fragment, quintic when the $`p\ge1`$ sockets are included, with distinct owners. Write $`\tau`$ for the minimum edge bipartization number of its ordinary graph. Set $`C=2\tau+2p`$. Assume that every ordinary cut with two cyclic shores has width at least $`3C+4p`$ and that different socket owners have ordinary graph distance at least $`C+2p`$. Then **every** assignment of signs $`x_i\in\{1,-1\}`$ to the sockets with $`\sum_i x_i=0`$ modulo three extends to a nowhere-zero ternary flow.

Fix the socket signs and write $`t=\sum_i x_i/3`$ as an integer. Start with a two-coloring with $`\tau`$ monochromatic ordinary edges and assign its classes vertex signs $`\pm1`$. If the signed difference of their orders is $`d_0`$, the signed degree sum gives $`5|d_0|\le2\tau+p`$. The desired total vertex sign is $`t`$, which has the parity of the number of vertices since both have the parity of $`p`$. Also $`|t|\le p/3`$ and there are at least $`p`$ vertices. Change $`|d_0-t|/2`$ signs in the required class to obtain total $`t`$. At most five new monochromatic edges arise per change. Their resulting total is at most
```math
 \tau+\tfrac52(|d_0|+|t|)\le 2\tau+4p/3\le C .
```

For a shore $`X`$ let $`\Delta(X)`$ be its vertex sign sum, $`a(X)`$ its prescribed socket sign sum, $`h(X)`$ its number of sockets and $`d(X)`$ its ordinary cut width. The required ordinary divergence sum is $`b(X)=3\Delta(X)-a(X)`$. It has total zero on the whole graph and the correct degree parity at each vertex. The same integral endpoint assignment as above realizes the prescribed divergences once $`|b(X)|\le d(X)`$ holds on every shore. Summing the degrees with vertex signs on $`X`$ gives
```math
           5|\Delta(X)|\le2C+d(X)+h(X).
```
Since $`|a(X)|\le h(X)`$, every cut with $`d(X)\ge3C+4p`$ satisfies the required bound.

It suffices to test bonds. Any violating shore has a connected violating component, by additivity. The complementary shore also violates since the total divergence is zero. One of its connected components violates, and its complement is connected because every other component has a neighbor in the first connected shore. If a shore of such a bond is a tree on $`v`$ vertices with $`h`$ sockets, its ordinary width is $`3v+2-h`$. For $`h\le1`$, this is at least $`3v+h\ge|b(X)|`$. For $`h\ge2`$, the distance between two socket owners gives $`v\ge C+2p`$, so its width is at least $`3C+4p`$. Both cyclic shores are covered by assumption. This proves extension for every prescribed row without assumptions on its sign pattern beyond ternary balance.
