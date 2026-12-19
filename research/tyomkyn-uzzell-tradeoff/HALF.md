# Exact twin count from one half through three quarters

This continues the [exact two-part result below one half](EXACT.md) to all fixed **$`1/2\le c\le3/4`$**. Use

```math
    L=\log_2 n,\quad m=\lfloor L\rfloor,\quad u=2^m,\quad
    D_*=\lfloor cnL\rfloor,\quad t(n)=\lfloor n^2/4\rfloor .
```

**Theorem.** For all sufficiently large $`n`$ the maximum possible number $`S`$ of single vertices in a maximal triangle-free graph with deficit at most $`D_*`$ is the largest of the following numbers.

1. Include $`x+2b`$ for $`b\in\{m,m+1\}`$, $`0\le j<b`$ and integers $`x`$ satisfying

```math
 \begin{aligned}
        n/3\le x&\le 2^{b-1}(1+2^{-j}),
 \\ t(n)-x(n-b-x)-b-j&\le D_*.
 \end{aligned}                                             \tag{1}
```

2. If (1) permits $`b=m,j=0,x=u`$, include $`u+2m+g`$ where $`g`$ is the largest index in the [list-sum formula](EXACT.md) satisfying

```math
               F(g)\le D_*-t(n)+u(n-m-u)+m.                 \tag{2}
```

Thus the **minimum** number of vertices with twins is $`n-S`$. In (1) the star size $`j`$ is an integer. For each $`b,j`$ only a quadratic inequality and the word capacity need checking.

## 1. Constructions

For (1) use the [matching and star construction](BINARY.md) with $`b`$ outside edges and $`j`$ edges of a star on their first endpoints. The first core part has order $`x`$, and the second has order $`n-2b-x`$. The deficit condition implies $`x=n/2+O(\sqrt{nL})`$, so both parts have linear size. There are $`2^{b-1}(1+2^{-j})`$ allowed words. Assign $`x`$ distinct words including the zero word and all one-coordinate changes of the zero word. The outside vertices and the first part are single after saturation, as in the construction proof. In particular $`b=m,j=0,x=\lceil n/2\rceil`$ is feasible, giving

```math
                     S\ge\lceil n/2\rceil+2m.              \tag{3}
```

For (2) use disjointness on $`m`$ coordinates, with the first side of size $`u`$ and all its words distinct. On the other side use every singleton and the $`g`$ larger words of smallest cost once each. Fill that side with empty words. Here $`u=n/2+O(\sqrt{nL})`$ by feasibility, and the budget on the right in (2) is at most $`O(nL)`$, so $`g=O(L)`$. The first side now has just one empty word. This still blocks nonedges within the other side and separates the vertices in the exceptional set from the core. The argument in [Section 1 of the exact count](EXACT.md) gives precisely the cost in (2) and $`u+2m+g`$ singles.

## 2. A large twin class and a sparse auxiliary graph

Work with a maximizing graph. The following reductions are along an arbitrary sequence of such graphs as $`n`$ tends to infinity. For brevity an error bounded by a fixed power of $`L`$ times a constant is called polylogarithmic.

Use the decomposition of [the two-part estimates](TWO.md), with $`s_A\ge s_B`$. As there, $`p_A\ge L-1-o(1)`$, $`s_B=O(\sqrt n)`$ and $`s_A\ge n/2-o(n)`$. We need the integer

```math
                         K=p_A+p_B+q+q_0 .
```

The first step is to prove the three restrictions

```math
 K\le m+1,\qquad K-p_A\le1,\qquad
                  P_B=1+o(1)\quad\text{if }p_B=1.          \tag{4}
```

At $`c=1/2`$ these follow from $`P_A+P_B+q+q_0\le L+o(1)`$ and the lower bound on $`p_A`$.

Suppose now $`1/2<c\le3/4`$. Let $`x_b`$ be the largest integer satisfying the deficit inequality of (1) at star size zero, temporarily ignoring the word limit. For $`b=m,m+1`$ this is the integer part of

```math
        \frac{n-b}2+\sqrt{D_*-t(n)+b+(n-b)^2/4}.
```

Take $`b_0=m`$ if $`x_m\le u`$, and $`b_0=m+1`$ otherwise. Then $`x_{b_0}`$ fits the word limit, and

```math
 S\ge x_{b_0}+2b_0,\qquad
 x_{b_0}=n/2+\sqrt{(c-1/2)nL}+O_c(\sqrt{n/L}).
```

We use a slightly tighter version of (6) of [the two-part estimates](TWO.md),

```math
                    D\ge n(P_A+P_B+q+q_0)/2+\Delta^2-o(n).
```

It follows from the same derivation since $`\ell|\Delta|+\ell^2=o(n)`$ by $`|\Delta|=O(\sqrt{nL})`$, and the coefficient of the missing cross pairs is positive.

First $`S\le n/2+\Delta+s_B+\ell`$ gives $`\Delta\ge\sqrt{(c-1/2)nL}-O_c(\sqrt n)`$. Thus $`K\le L+O_c(\sqrt L)`$ and by (7) of the two-part estimates $`s_B\le 2^{K-p_A}=n^{o(1)}`$. Using the resulting bound a second time gives $`\Delta\ge x_{b_0}-n/2-n^{o(1)}`$ and therefore $`\Delta^2\ge D_*-nb_0/2-o(n)`$. Consequently $`P_A+P_B+q+q_0\le b_0+o(1)`$. If $`b_0=m`$, then $`p_A\ge m-1`$. When $`b_0=m+1`$ we have $`n/2\le u<x_m=n/2+o(n)`$. In that case $`L=m+1-o(1)`$ and $`p_A\ge m`$. This proves the restrictions in (4).

A vertex of $`B`$ is therefore described by at most one bit once the neighbors of a minimizing vertex in $`Z_B`$ have been set aside, as in (7) of the two-part estimates. We will arrange a more specific description.

**Case $`p_B=0`$.** The set $`Z_B`$ is independent, seen in full by some vertex of $`B`$. Put $`A'=A\cup Z_B`$. Every vertex of $`B`$ avoiding $`M`$ sees exactly $`A'`$, by the profile rule in Section 2 of the two-part estimates. These are all but $`o(n)`$ vertices of $`B`$ by the support bound there. Any other vertices of $`B`$ form just one twin class since $`q\le1`$. They have degree at most $`|A'|`$, since they can gain only one neighbor in $`M`$ and must then miss some vertex of $`A`$.

**Case $`p_B=1`$.** Here $`q=q_0=0`$, so $`A,B`$ are completely joined. Each vertex of $`B`$ sees a maximal independent set of $`G[Z_B]`$. Indeed a miss in $`Z_B`$ must be witnessed there, since the missed vertex has no neighbors in $`A`$ and the core vertex has no neighbors in $`Z_A`$. By $`p_B=1`$, the graph on $`Z_B`$ is a star with at least one edge and possibly isolates. Take $`A'`$ to be $`A`$ together with the leaves and isolates. If the star is a single edge choose its orientation to make the leaves profile at least as frequent as the center profile. The vertices of $`B`$ seeing the leaves have neighborhood $`A'`$ and maximum degree within $`B`$. The vertices seeing the center form at most one other class. If the star has at least two edges then $`P_B-1=o(1)`$ by (4). Thus almost all vertices of $`B`$ see the leaves in that case.

In both cases there is a linear class in $`B`$ with neighborhood $`A'`$, where $`A'`$ is independent. If the other class has more than two members, replace all but two of them by copies of the first class. This preserves saturation. Removing extra copies leaves every common-neighbor witness available, and adding a twin of a positive-degree vertex preserves maximal triangle-freeness. No distinction between surviving vertices is lost since two copies of each formerly repeated neighborhood remain. No single vertex gains a twin. The edge count cannot decrease. We may therefore continue with this modified graph.

Put $`v=|A'|`$ and $`H=G-A'`$. We have

* $`v=n/2+O(\sqrt{nL})`$ and all but polylogarithmically many vertices of $`H`$ are isolates with identical neighborhoods $`A'`$ in $`G`$.
* $`H`$ has a vertex cover of size at most $`K`$ by adding to $`B`$ the $`Z_A`$-neighbors of a vertex minimizing the number of misses there. This enlarged $`B`$ is independent and the remaining vertices of $`H`$ number $`K`$. The replacement did not change $`A`$ or $`Z_A`$.
* Neighborhoods from $`A'`$ are maximal independent sets of $`H`$. Every vertex of $`H`$ belongs to at least one of them. For a nonisolated vertex this follows by blocking its nonedge to an isolate, and an isolate sees every vertex of $`A'`$.

## 3. The possible cover sizes

Write $`b`$ for the minimum vertex cover size of $`H`$. We claim that even an arbitrary partition of the modified graph into two independent sides and an exceptional set requires at least $`m`$ exceptions. With at most $`m-2`$ exceptions there are at most $`2^{m-1}+m-2`$ singles by the profile count, contradicting (3).

If there were a partition with $`m-1`$ exceptions, the isolates of $`H`$ outside the exceptional set would all be on one side, because they have the same neighborhood of linear size. Their side has a repeated profile. Both sides have size $`n/2+o(n)`$ by density. Since $`H`$ has all but polylogarithmically many vertices isolated, the other side must have $`n/2-o(n)`$ singles by (3). Thus $`2^{m-1}\ge n/2-o(n)`$ and $`L-m=o(1)`$. If $`c>1/2`$, we already have a contradiction. The construction with $`b_0`$ has $`S-n/2`$ of order $`\sqrt{nL}`$, and a side with only $`2^{m-1}\le n/2`$ possible profiles plus a side with only polylogarithmically many vertices outside one twin class cannot supply that many singles. We may assume $`c=1/2`$ in the rest of this paragraph.

Let $`a_1,a_2`$ be the two distinct profile counts. Since one side has repetitions,

```math
            S\le a_1+a_2-1+(m-1).
```

Therefore $`a_1+a_2-(2^{m-1}+m)\ge2`$. Apply [the profile cost argument](EXACT.md) in Sections 3–4 there with $`m-1`$ instead of $`m`$. It applies to any partition with the smallest possible number of exceptions and positive excess in the sum of profile counts. It gives

```math
             2(3\cdot 2^{m-1}/4-2)
                 \le D_*-t(n)+t(n-m+1)+m-1.
```

The two sides are asymptotic to $`3n/4`$ and $`n/2`$, respectively. This contradiction proves the claim. In particular $`b\in\{m,m+1\}`$.

Let $`a`$ be the number of distinct neighborhoods from $`A'`$. Write $`e=e(H)`$, $`z=e-b`$ and

```math
          V=\sum_{x\in A'} (|H|-b-\deg_G(x)).
```

All summands are nonnegative since $`|H|-b`$ is the independence number of $`H`$. Thus

```math
         D=t(n)-v(n-b-v)-e+V,\qquad
         a\ge S-L^{O(1)}\ge n/2-L^{O(1)}.             \tag{5}
```

## 4. When the word capacity binds

First suppose $`b=m`$ and the choice $`x=u,j=0`$ in (1) is feasible. We only need to treat $`S>u+2m`$. Take a minimum cover $`E`$ of $`H`$. Use the two sides $`A'`$ and $`H-E`$ with profiles on $`E`$. The number of distinct profiles on $`A'`$ is $`a`$, because the remaining neighbors are determined by disjointness. Write $`w`$ for the number on the other side. It is polylogarithmic because of the isolates. Define

```math
              g'=a+w-(u+m+1),\qquad h=u-a.
```

Since $`S\le a+w-1+m=u+2m+g'`$, we have $`g'>0`$ and $`h`$ is polylogarithmic. No edge lies in $`E`$, as that would exclude a quarter of the $`u`$ possible first-side profiles.

As in [the exact profile cost proof](EXACT.md), $`J`$ is bounded below by the cost of the distinct profiles alone. Complete the first family to the full cube of $`u`$ profiles. This increases the cost by at most $`wh`$ since each inserted profile contributes at most $`w`$ intersections. For the full first family and $`w=m+1+g'+h`$ distinct profiles on the second side, the least cost is $`-m+F(g'+h)`$. Indeed the marginal costs are $`2^m-2^{m-i}-i`$ at size $`i`$, nondecreasing even from size zero. Hence

```math
                  J\ge -m+F(g')+(3u/4-2-w)h.
```

We have $`v\ge u-h`$ and $`u\ge n/2`$. The possible increase of $`v(n-m-v)`$ over $`u(n-m-u)`$ is at most $`(2u+m-n)h`$ by concavity. This coefficient is $`o(n)`$ by feasibility. Thus $`D\ge t(n)-u(n-m-u)-m+F(g')`$. This is precisely the bound needed for (2).

## 5. The remaining case needs many maximum sets

Let $`N`$ count the maximum independent sets of $`H`$. We claim

```math
                   N\ge(1/2-o(1))2^b.                     \tag{6}
```

If $`b=m+1`$, then $`K=m+1`$ so $`2^b=(1+o(1))n`$. For $`c=1/2`$ this follows from $`K\le L+o(1)`$, and for $`c>1/2`$ it follows from $`K\le b_0`$ and the condition for $`b_0=m+1`$. In this case at $`c=1/2`$, $`D_*\le nb/2`$, so (5) gives $`V\le e+b^2/4+1`$, a polylogarithmic bound.

In all remaining cases let $`x_0`$ be the largest integer satisfying

```math
                       x_0(n-b-x_0)\ge t(n)-D_*-b .
```

If $`b=m`$, Section 4 has already handled the case when $`x=u`$ is feasible. Since $`\lceil n/2\rceil`$ is feasible we have $`x_0<u`$ in the remaining case. For $`b=m+1`$ we have $`c>1/2`$ in the cases now considered, so $`x_0`$ exists and is less than $`2^b`$. By (1) we have $`S\ge x_0+2b`$. Hence $`v\ge x_0-L^{O(1)}`$ by (5). The rightmost real solution of the corresponding equality is $`x_0+O(1)=n/2+O(\sqrt{nL})`$. Thus the excess of $`v(n-b-v)`$ over $`t(n)-D_*-b`$ is at most $`O(\sqrt{nL})`$ times a polylogarithmic factor. Indeed any $`v`$ farther right than the real solution has nonpositive excess. Equation (5) gives $`V=o(n)`$.

In all cases $`V=o(n)`$. We have $`N\ge a-V\ge n/2-o(n)\ge 2^{b-1}-o(2^b)`$ as claimed.

### How many vertices of H can be single?

Let $`U`$ be the union and $`I`$ the intersection of all maximum independent sets of $`H`$. At most one vertex is outside $`U`$. Otherwise a fixed minimum cover of size $`b`$ contains at least two vertices missed by every maximum independent set, and its trace would allow at most $`2^{b-2}`$ such sets. This contradicts (6).

By the union and intersection inequality proved in [Section 5 of the preceding result](EXACT.md), with $`d_0=|H|-|U|\le1`$,

```math
                    |H|-|I|\le 2b-d_0.
```

The vertices in $`I`$ have no neighbors in $`U`$. Thus if $`d_0=0`$ they are isolates. If $`d_0=1`$ the only possible nonisolates in $`I`$ are leaves with the same unique neighbor. All these leaves are twins even in $`G`$. Every maximal independent set in $`H`$ contains all of them or none, according as it omits or contains that common neighbor. Since the isolates already form a large twin class, at most $`d_0`$ vertices of $`I`$ can be single. **At most $`2b`$ vertices of $`H`$ are single.**

Consequently $`S\le a+2b`$ and $`v\ge a\ge\lceil n/2\rceil-2`$ by (3). In particular the function $`x(n-b-x)`$ is nonincreasing from $`a`$ to $`v`$ for large $`n`$.

## 6. Matching the edge budget with a star

It suffices to find an integer $`0\le j<b`$ such that

```math
            a\le 2^{b-1}(1+2^{-j}),\qquad j\ge z-V.        \tag{7}
```

Indeed (5) then makes $`x=a`$ feasible in (1), which gives at least $`S`$ singles.

First suppose $`z=e-b\le b-1`$. Use the [maximum-set bound](TWO.md) in Section 4 there. Since $`a\le N+V`$,

```math
                   a\le 2^{b-1}(1+2^{-z})+V.
```

If $`V\ge z`$, use $`j=0`$ and $`a\le2^b`$ from the elementary cover bound on all maximal sets. If $`V<z`$, use $`j=z-V`$. The increase in capacity from $`z`$ to $`j`$ is $`2^{b-z-1}(2^V-1)\ge V`$, as required.

Now suppose $`z\ge b`$. Let $`y`$ have maximum degree $`d`$ in $`H`$. If $`d\le2`$ then $`e\le2b`$, by summing degrees on a minimum cover. Equality must hold. Every vertex of that cover then has degree two and the cover is independent. Every nontrivial component is a path of even length with endpoints outside the cover or an even cycle. Each such path has a unique maximum independent set and each cycle has two. A path of length $`2l`$ uses $`l`$ cover vertices, and a cycle of length $`2l\ge4`$ also uses $`l`$. Multiplying shows $`N\le2^{b/2}`$, contradicting (6).

Thus $`d\ge3`$. Some maximum independent set omits $`y`$, since otherwise the inclusion branch alone gives $`N\le2^{b-d}`$. Deletion of $`y`$ therefore leaves cover number $`b-1`$, with $`z\ge d-1`$. Branching on $`y`$ as in the maximum-set bound gives

```math
                   N/2^b\le2^{-d}+\tfrac14(1+2^{d-1-z}).
```

For $`d=3`$ this is at most $`7/16`$ when $`z\ge4`$. For $`d\ge4`$ it is at most $`7/16`$ if $`z\ge d`$. By (6) and $`z\ge b\to\infty`$, we must have $`z=d-1`$. Thus $`H-y`$ has $`b-1`$ edges and cover number $`b-1`$, so consists of a matching and isolated vertices.

Let $`j`$ count the matching edges touched by $`y`$. It sees just one endpoint of each touched edge by triangle-freeness. Its other $`l=d-j`$ neighbors are leaves. Here $`l\ge1`$, since otherwise an independent set containing $`y`$ and one endpoint of every matching edge, together with the isolates of $`H`$, would exceed the maximum size in $`H-y`$. A maximal independent set missing $`y`$ has at most $`2^{b-1}`$ choices. A maximal independent set containing $`y`$ has at most $`2^{b-1-j}`$ choices, and its size is smaller than maximum by $`l-1`$. At least one neighborhood from $`A'`$ contains $`y`$. Thus $`V\ge l-1`$ and $`z-V\le d-l=j`$. This proves (7) also in the last case and completes the proof.
