# Jandhyala’s fan gain with five colors per list

OpenAI Codex and Cinna Davis

For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain.

Let $`G`$ be a finite simple graph with an independent set $`S`$ meeting every triangle. Write $`H=G-S`$ and $`L_x=N_G(x)\cap S`$ for each vertex $`x`$ of $`H`$. Let $`H_2`$ consist of the edges $`xy`$ of $`H`$ with at least two colors in $`L_x\cap L_y`$.

**Theorem.** Suppose each vertex $`x`$ of $`H`$ satisfies at least one of

```math
|L_x|\le 5,\qquad d_{H_2}(x)\le 4.
```

Then $`\tau(G)\le 2\nu(G)`$, where $`\tau`$ is the minimum size of an edge set meeting every triangle and $`\nu`$ is the maximum number of edge-disjoint triangles. In particular this holds when $`|S|\le 5`$.

In fact, fix the set of base edges used by any maximum packing. There is a maximum packing on that same set of edges and a set $`T`$ achieving gain at least $`|D|`$ in (2) of Vamshi Jandhyala’s paper, https://hexagonmath.org/pdf/2612.03499v1#page=6 . His Theorem 1.1 assumes the corresponding bounds four and three. Section 7, https://hexagonmath.org/pdf/2612.03499v1#page=16 , describes the difficulty at five. We average over the colorings on the fixed edge set.

## The cover and its gain

We recall the setup of Sections 2 and 3 of the paper. Every triangle consists of an edge $`xy`$ of the triangle-free graph $`H`$ and a color in $`L_x\cap L_y`$. Thus a packing is a proper coloring of some edges of $`H`$ from their endpoint intersections. Fix an edge set $`P`$ of size $`\nu(G)`$ admitting such a coloring. For the moment fix one coloring $`j`$ of $`P`$.

At $`x`$ let $`U_x`$ be the colors of its list unused there. Let $`D`$ be the base edges whose endpoints miss a common color and put $`d_x=d_D(x)`$. Let $`R_x`$ start at $`U_x`$ and close it under the following rule, keeping the missing sets fixed. For $`xy\in P`$, insert $`j(xy)`$ if $`R_x\cap U_y`$ is nonempty. Call $`xy`$ active at $`x`$ when $`j(xy)\in R_x`$. The number active at $`x`$ is $`a_x=|R_x\setminus U_x|`$. Every edge of $`D`$ belongs to $`P`$ by maximality and is active at both ends. If $`d_x=0`$, no insertion can start at $`x`$, so $`a_x=0`$.

Every color in $`R_x`$ can be made missing by changing colors only on edges of $`P`$ incident with $`x`$. Indeed, trace the insertions back to a missing color. In forward order this gives distinct colors $`i_0,\ldots,i_r`$ with $`i_0\in U_x`$ and edges $`xy_t`$ colored $`i_t`$ with $`i_{t-1}\in U_{y_t}`$. Recolor each in order by $`i_{t-1}`$. The neighbors are distinct, so every step is legal. Consequently $`R_x\cap R_y`$ is empty on every edge $`xy`$ outside $`P`$. Otherwise the two recolorings coexist since $`H`$ is triangle-free and $`xy\notin P`$, and one can add $`xy`$.

The conflict graph $`B`$ on $`V_+=\{x:d_x>0\}`$ has the edges $`xy\in P`$ with $`R_x\cap R_y\ne\varnothing`$ that are inactive at both ends. Put $`b_x=d_B(x)`$ on $`V_+`$ and zero elsewhere. All active edges at $`x`$ belong to $`H_2`$, since insertion uses a color other than the edge’s own. Each conflict also belongs to $`H_2`$ by its common fan color. Therefore at $`x\in V_+`$,

```math
1\le d_x\le a_x,\qquad a_x+b_x\le\min\{|L_x|-1,d_{H_2}(x)\}\le4.
```

For $`T\subseteq V_+`$ define its gain by

```math
g(T)=\sum_{x\in T}d_x-|E(B[T])|.
```

For completeness, put $`W_x=R_x`$ on $`T`$ and $`W_x=U_x`$ elsewhere. Take all edges $`xi`$ for $`i\in L_x\setminus W_x`$ and every base edge whose two $`W`$ sets intersect. These edges meet every triangle. The first group has size $`2\nu-\sum_{x\in T}a_x`$. Every edge in the second group lies in $`D`$, is active at an end in $`T`$, or belongs to $`B[T]`$. Indeed, for an edge with just one end in $`T`$ this follows from the insertion rule, and with both ends in $`T`$ it follows from the definition of conflict. Counting $`D`$ first leaves at most $`\sum_{x\in T}(a_x-d_x)+|E(B[T])|`$ further edges. Thus $`\tau\le2\nu+|D|-g(T)`$.

## A lower bound from ordering the vertices

Choose a uniformly random order of $`V_+`$. Include $`x`$ in $`T`$ if it has fewer than $`d_x`$ earlier neighbors in $`B`$. Charge each edge in $`B[T]`$ to its later end. With $`s`$ earlier neighbors a vertex contributes at least $`\max(d_x-s,0)`$ after these charges. Its relative rank among its neighbors and itself is uniform. Hence

```math
2\max_T g(T)-2|D|\ \ge\ \sum_x F(d_x,b_x),\qquad
F(d,b)=\frac{2}{b+1}\sum_{s=0}^b\max(d-s,0)-d .
```

Here $`\sum_x d_x=2|D|`$. We have $`F(d,b)=d-b`$ for $`d\ge b`$, while $`F(1,2)=-1/3`$ and $`F(1,3)=-1/2`$.

## Recoloring one star

Now choose $`j`$ uniformly among all proper list colorings of $`P`$. Fix a vertex $`x`$ and condition on all colors except those on edges at $`x`$. For $`e=xy\in P`$ let $`S_e`$ be the colors of $`L_x\cap L_y`$ unused at $`y`$ on the other edges. These sets are fixed under the conditioning. We have the uniform distribution on all assignments of distinct representatives to these sets.

**The fan at the center is fixed.** Its colors are exactly those missing at $`x`$ in some such assignment. One inclusion is the recoloring argument above. For the other, in the current assignment each inactive edge $`e`$ has $`S_e`$ disjoint from $`R_x`$, since any intersection would have inserted its color. These edges use all colors of $`L_x\setminus R_x`$, so every assignment uses every one of those colors. This proves the assertion.

In particular the active edges are fixed too. An active edge has a representative in $`R_x`$, whereas an inactive edge has no available color there. The inactive edges always consume exactly the complement of $`R_x`$. Thus the assignments split into independent choices for the active edges from $`S_e\cap R_x`$ and the inactive edges from their original sets. Each active edge has at least two choices in $`R_x`$, by the insertion rule. An active edge is in $`D`$ exactly when its set of choices meets $`U_x`$.

Fix also the inactive assignments. Write $`a=a_x`$, $`d=d_x`$, $`b=b_x`$. If $`a=0`$ put $`c_x=0`$. Otherwise consider each inactive edge $`xy`$ at $`x`$. Form $`R_y^-`$ by the closure at $`y`$ omitting the insertion along $`yx`$ but leaving $`U_y`$ unchanged. This set is fixed. Indeed, $`xy`$ has fixed color and all other neighbors of $`y`$ are outside the star at $`x`$ by triangle-freeness. Mark the edge if

```math
I_{xy}=R_x\cap R_y^-\ne\varnothing .
```

Since $`R_x\cap U_y=\varnothing`$, a mark uses a color inserted at $`y`$, which implies $`d_y>0`$. The first insertion there used an edge of $`D`$ other than $`yx`$. The own color of $`xy`$ is absent from $`R_y^-`$ by properness. The marked edges split into exactly two kinds.

* If $`I_{xy}\cap U_x=\varnothing`$, the omitted insertion never fires. The edge is in $`B`$.
* If $`I_{xy}\cap U_x\ne\varnothing`$, the edge becomes active at $`y`$. It is outside $`D`$ because it is inactive at $`x`$. Count this edge in $`c_x`$.

An unmarked edge cannot fire the omitted rule or be a conflict, since $`U_x\subseteq R_x`$. Consequently the fixed number $`m`$ of marks is $`b+c_x`$. Each mark provides a second common list color on its edge, distinct from the assigned color. As with the earlier degree bound we get $`a+m\le4`$. Counting the second kind of mark at the other endpoint gives, for each coloring,

```math
\sum_x c_x\le\sum_y(a_y-d_y).
```

Each counted edge uses one active incidence outside $`D`$ at its other end, and no such incidence is used twice.

## The local estimate

Under the conditioning above, expectation over the active assignments satisfies

```math
\mathbb E\big[6F(d,b)+c_x-(a-d)\big]\ge0 .
```

For $`a=0`$ all terms vanish. For $`a=1`$ we have $`d=1`$ and $`b\le3`$, hence $`6F(1,b)\ge-b`$. For each mark choose a color in $`I_{xy}`$. It is missing at least half the time, because the single active edge takes one of at least two choices uniformly. Thus $`\mathbb E c_x\ge m/2\ge\mathbb E b`$. For $`a=4`$ we have $`b=0`$ and $`6d\ge a-d`$.

We give a count for $`a\ge2`$. Call an active assignment single if $`d=1`$. Denote its sole edge of $`D`$ at $`x`$ by $`e`$. The union of the choice sets $`S_f\cap R_x`$ over the other active edges $`f`$ consists of exactly the $`a`$ currently used active colors. It contains their own $`a-1`$ colors, and no missing color. It also contains the color of $`e`$ because the second insertion at $`x`$ must use the color supplied by the first, on $`e`$.

Change the color of $`e`$ to any one available missing color, choosing one such change per single assignment. The edge stays in $`D`$ and at least one other edge joins $`D`$ as the former color of $`e`$ becomes missing. A resulting assignment has at most $`d`$ preimages. The changed edge is one of its $`d`$ edges in $`D`$, and after choosing that edge its old color is the unique element of the union just described absent from the other $`a-1`$ representatives. Hence the number of single assignments is at most the sum of $`d`$ over the others.

If $`a=2`$ or $`3`$ and $`m\le1`$, then $`F(d,b)=d-b\ge d-1`$. Each single assignment contributes at least $`-2`$ to the local estimate before averaging, and each other assignment contributes at least $`6(d-1)-(3-d)\ge2d`$. The count proves the estimate.

Only $`a=m=2`$ remains. There are at most two single assignments. Indeed, in a single assignment the choice set of the edge outside $`D`$ must be exactly the two used colors, by the union observation. If only one set has size two there are at most two orders for that pair. If both have size two they are distinct, since otherwise neither could see a missing color. For either choice of the edge outside $`D`$ the other edge must use their unique common color, if it exists.

Each mark contributes to $`c_x`$ in at least one assignment, since a chosen color of $`I_{xy}`$ can be made missing while the inactive assignments stay fixed. Therefore $`\sum c_x\ge2\ge\sum(2-d)`$, with both sums over active assignments. It remains to see that $`\sum F(d,b)\ge0`$. When $`d=2`$ the contribution is $`2-b=c_x`$. If any such assignment has a hit, its contribution is at least one, enough for the at most two losses of $`1/3`$ each from single assignments. Otherwise at least two hits occur among at most two single assignments. Two hits in the same one give $`F(1,0)=1`$, enough even if the other loses $`1/3`$. With one hit in each, both contributions are $`F(1,1)=0`$. This proves the estimate.

## Conclusion

Remove the conditioning and sum over the vertices. Since $`\sum c_x\le\sum(a_x-d_x)`$ in every coloring, the local estimate gives $`\mathbb E\sum_x F(d_x,b_x)\ge0`$. Some coloring of the prescribed maximum edge set therefore has a set $`T`$ of gain at least $`|D|`$ by the ordering bound. The resulting cover has size at most $`2\nu`$, as claimed.
