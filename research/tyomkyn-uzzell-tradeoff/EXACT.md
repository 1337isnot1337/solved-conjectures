# Exact integer twin count for the triangle-free case below one half

This sharpens the first two regimes of [the two-part estimates](TWO.md). We determine the minimum in [Tyomkyn and Uzzell, Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) for **every fixed** $`r=2`$, $`0<c<1/2`$ and all sufficiently large $`n`$, including orders arbitrarily close to a change of integer parameters.

Write $`t(n)=\lfloor n^2/4\rfloor`$ and put

```math
     L=\log_2 n,\qquad D_*=\lfloor cnL\rfloor,\qquad
     m=\lfloor 2cL\rfloor,\qquad u=2^m,\qquad k=m+1.
```

For $`w=2,\ldots,m`$, list the number

```math
                        u-2^{m-w}-w
```

with multiplicity $`\binom mw`$. The numbers are nondecreasing in this order. Let $`F(g)`$ be the sum of the first $`g`$ entries for $`0\le g\le u-m-1`$, with $`F(0)=0`$. Define

```math
 \begin{aligned}
 g_*&=\max\{g:F(g)\le D_*-t(n)+t(n-m)+m\},
 \\ S_m&=u+2m-1+g_*,
 \\ j&=\max\{0,t(n)-t(n-k)-k-D_*\},
 \\ S_k&=\begin{cases}
             u(1+2^{-j})+2k-1 & j\le k-1,
             \\ 0 & j\ge k.
           \end{cases}
 \end{aligned}
```

The set defining $`g_*`$ is nonempty because $`t(n)-t(n-m)-m\le nm/2\le cnL`$.

**Theorem.** For all sufficiently large $`n`$, the minimum number of vertices with twins in a maximal triangle-free graph of order $`n`$ and deficit at most $`D_*`$ is

```math
                       n-\max\{S_m,S_k\}.
```

Only $`m-1`$ blocks of equal numbers are needed to evaluate $`F`$ and $`g_*`$. The proof counts **single** vertices, meaning those having no twin. All neighborhoods are open.

## 1. Realizing both candidates

For $`S_m`$ use the [disjointness construction](BINARY.md) with an independent set $`E`$ of $`m`$ vertices and two independent sides with balanced sizes totaling $`n-m`$. A vertex's profile is its set of neighbors in $`E`$. A cross pair is an edge exactly when the profiles are disjoint.

Use every nonempty profile once on the left. On the right use every singleton once and use $`g_*`$ larger profiles with lowest listed costs, each once. Fill both sides with empty profiles. There is room for repeated empty profiles since $`u=o(n)`$. The singleton profiles and the empty profiles give the saturation witnesses as in [the binary examples](BINARY.md). Each pair in $`E`$ also has a joint left neighbor. The vertices in $`E`$ are distinguished by their neighbors of singleton profile. They are the only vertices with no neighbor of empty profile. Thus the number of singles is $`S_m`$.

Before using any larger profiles on the right the edge count is $`t(n-m)+m`$. Indeed each nonempty left profile of size $`w`$ loses $`w`$ cross edges and gains $`w`$ edges to $`E`$, and the right singleton profiles give the remaining $`m`$ edges. Changing an empty profile on the right into one of size $`w`$ loses $`u-2^{m-w}`$ cross edges and adds $`w`$ edges to $`E`$. This gives the claimed costs.

For $`S_k>0`$ use [the matching with an added star](BINARY.md), taking $`k`$ edges on the first side, none on the second and a star of $`j`$ edges. Balance the factors in (1) there. The initial deficit is exactly $`t(n)-t(n-k)-k-j\le D_*`$. There are $`u(1+2^{-j})`$ allowed words on the first side. Use every word once, then repeat just one. The $`2k`$ outside vertices are all single, and all the distinctions persist through saturation. This gives at least $`S_k`$ singles.

## 2. The exceptional set

Take a maximizing graph. Write $`s`$ for its number of singles, so $`s\ge S_m`$. Use the decomposition $`A,B,Z_A,Z_B,M,Z_0`$ and the estimates (6)–(8) of [the two-part proof](TWO.md). Form two larger independent sides as follows.

* Add to $`A`$ the $`Z_B`$-neighbors of one vertex of $`B`$ that misses as few of $`Z_B`$ as possible.
* Add to $`B`$ the $`Z_A`$-neighbors of a vertex of $`A`$ chosen in the same way.

The added sets are independent by triangle-freeness, and have no neighbors in the sides they join. The remaining exceptional set has size

```math
               K=p_A+p_B+q+q_0\le 2cL+O(L^{12}/n).
```

Thus $`K\le k`$. Whenever the graph splits into two independent sides and an exceptional set $`E`$, adjacency across the sides is exactly disjointness of profiles on $`E`$. This follows since any witness blocking a missing cross pair must be in $`E`$. Vertices of identical profile on a side are twins. For $`|E|<m`$ this gives at most $`2\cdot 2^{m-1}+m-1<S_m`$ singles. Therefore $`K=m`$ or $`K=k`$, and **no** such partition uses fewer than $`m`$ exceptions.

## 3. An inequality for intersecting pairs

Let $`\mathcal U`$ be all subsets of an $`m`$-set of size at least two and $`U=|\mathcal U|=u-m-1`$. For subfamilies $`\mathcal A,\mathcal B`$ let $`I(\mathcal A,\mathcal B)`$ count ordered pairs with one member from each family and nonempty intersection. Write

```math
  X=\mathcal A\cap\mathcal B,\quad
  Y=\mathcal U\setminus(\mathcal A\cup\mathcal B),\quad
  x=|X|,\quad y=|Y|.
```

If $`x\ge y`$, then

```math
                    I(\mathcal A,\mathcal B)\ge F(x-y)+y/2.    \tag{1}
```

To prove this, let $`d(P)`$ count members of $`\mathcal U`$ meeting $`P`$, including $`P`$ itself. For $`|P|=w`$ this is $`u-2^{m-w}-w`$, the listed value. Its $`i`$-th smallest value $`d_i`$ satisfies $`d_i\ge(U+i)/2`$. Indeed take a set $`P`$ at position $`i`$, ordered by nondecreasing size, and fix $`p\in P`$. Each $`Q\in\mathcal U`$ disjoint from $`P`$ gives two different larger sets $`P\cup Q`$ and $`(P\setminus\{p\})\cup Q`$. These images are all distinct. Thus $`U-i\ge2(U-d_i)`$.

We have $`I(\mathcal A,\mathcal B)\ge\sum_{P\in X}d(P)-xy`$. In this sum, for a pair between $`X`$ and $`\mathcal A\setminus X`$, reverse the order to get the corresponding counted pair. Only the pairs to $`Y`$ can be missing. The $`y`$ largest terms among these $`x`$ row sums are each at least $`(U+x-y+1)/2\ge x+1/2`$, since $`U\ge x+y`$. They pay for $`xy`$ with $`y/2`$ to spare. This proves (1).

## 4. Exactly m exceptions

Let $`E`$ be the exceptional set of Section 2 with $`K=m`$. Both enlarged sides have size $`n/2+o(n)`$, so each has a repeated profile. Write $`a,b`$ for their numbers of distinct profiles, ordering the sides with $`a\ge b`$. We have $`s\le a+b-2+m`$. It suffices to consider

```math
                  g=a+b-(u+m+1)>0
```

since otherwise $`s\le S_m`$. We will show $`g\le g_*`$.

Define the profile cost as the number of intersecting cross pairs minus the sum of all profile sizes, with multiplicity. Denote it by $`J`$. If the side sizes are $`v_1,v_2`$, then

```math
         D=t(n)-v_1v_2+J-e(G[E]).
```

**Removing multiplicities cannot improve the bound.** For every profile $`P`$ on the first side, at least $`|P|`$ vertices of the second side have profiles meeting $`P`$. Otherwise move the vertices of $`P`$ out of $`E`$ into the second side, moving those neighbors into $`E`$. The set $`P`$ is independent, and this would give fewer than $`m`$ exceptions. Thus when computing a lower bound on $`J`$ we can discard all but one copy of each profile on the first side. For any nonempty $`Q`$ on the second side, at least $`a-u/2>m/2`$ of the distinct first-side profiles meet it. If $`|Q|\ge2`$ the stronger bound $`a-u/4>m`$ holds for large $`m`$. Thus in all cases at least $`|Q|`$ meet it. We can now discard repetitions on the second side too. These deletions are only for estimating $`J`$.

**Counting the remaining profiles.** Let $`\mu`$ count absent profiles of size zero or one, summed over the sides. Take $`\mathcal A,\mathcal B`$ to be the respective distinct profiles of size at least two, so $`x-y=g+\mu`$ in (1). Among singleton profiles alone the intersections minus their sizes contribute at least $`-m`$, by considering each coordinate. If all singleton profiles were present, their intersections with the larger profiles would exactly cancel those larger profiles' sizes. Each missing singleton can lose at most $`u/2-1`$ such pairs. Hence

```math
 \begin{aligned}
 J&\ge F(g+\mu)+y/2-m-\mu(u/2-1)
 \\ &\ge F(g)+y/2-m,
 \end{aligned}
```

since each listed value is at least $`3u/4-2`$. If $`G[E]`$ has any edge, every subset containing its two endpoints belongs to $`Y`$. Thus $`y\ge u/4`$ and $`y/2\ge e(G[E])`$ for large $`m`$. In all cases

```math
             D\ge t(n)-t(n-m)+F(g)-m.
```

This proves $`g\le g_*`$ and gives $`s\le S_m`$.

## 5. Exactly k exceptions

Now $`K=k=m+1`$, so $`2cL-m=1-o(1)`$. By (6) of [the two-part proof](TWO.md), the number $`C`$ of missing pairs between the original $`A,B`$ is $`O(L^{12})`$. Also

```math
                  g_*\ge\min\{u-m-1,\lfloor n/(3u)\rfloor\}.
```

Indeed the budget for $`F`$ is $`(1/2+o(1))n`$, and every listed entry is at most $`u`$. In particular $`g_*`$ exceeds every fixed power of $`L`$ eventually, since $`0<2c<1`$.

Order the original sides so $`s_A\ge s_B`$. Then $`s_A\ge u/3`$ for large $`n`$, so (7) of that proof gives $`p_A+q\ge m-1`$ and hence $`p_B\le2`$. At most $`C`$ vertices in $`B`$ touch $`M`$, since each misses some vertex of $`A`$. Those avoiding $`M`$ include at most $`2^{p_B}`$ singles. Thus $`s_B=O(L^{12})`$. Since $`s\ge S_m`$ we get $`s_A>u`$, and therefore $`p_A+q=k`$.

As in Section 4 of [the two-part proof](TWO.md), $`P_B=O(L^{12}/n)`$, $`A'=A\cup Z_B`$ is independent and $`H=G-A'`$ has $`e=O(L^{14})`$ edges. Each neighborhood from $`A'`$ is a maximal independent set of $`H`$. The argument of (10) there uses only $`s_A>u`$, $`p_A+q=k`$ and $`D_*<nk/2`$. It gives vertex cover number exactly $`k`$ for $`H`$, $`e\ge k+j`$ and at most $`O(L^{14})`$ vertices of $`A'`$ with neighborhoods smaller than maximum. All isolated vertices of $`H`$ are adjacent to every vertex of $`A'`$ by saturation. There are linearly many such isolates, so $`H`$ contributes at most $`2e`$ singles.

Put $`z=e-k\ge j`$. By the maximum-set counting lemma of [the same proof](TWO.md),

```math
                s\le u(1+2^{-z})+O(L^{14}).                  \tag{2}
```

Since $`s\ge u+2m-1+g_*`$, we have $`u2^{-z}`$ growing faster than any fixed power of $`L`$. In particular $`j\le z\le k-1`$. If $`z>j`$, the gain $`u(2^{-j}-2^{-z})`$ absorbs the error in (2), giving $`s\le S_k`$.

It remains to handle $`z=j`$ exactly. If $`j=0`$, $`H`$ is a matching and isolated vertices because $`e=k`$. Two edges sharing a vertex would give a smaller cover. Every maximal independent set is then maximum. If $`j>0`$, the bound (10) there, with $`e=k+j`$ and the exact formula for $`j`$, forces the sum of the degree shortfalls to vanish. Thus in either case **every** neighborhood from $`A'`$ is maximum.

Every vertex of $`H`$ occurs in some such neighborhood. For a nonisolated vertex take its nonedge to an isolate, which requires a common neighbor in $`A'`$. The graph $`H`$ then has at most $`2k`$ nonisolated vertices, as follows. For a family of maximum independent sets of size $`\alpha_H`$, its union and intersection have sizes summing to at least $`2\alpha_H`$. When adding a set $`T`$ to a nonempty family with union $`U'`$ and intersection $`I'`$, the set $`(T\cap U')\cup I'`$ is independent, so $`|I'\setminus T|\le|T\setminus U'|`$. This proves the inequality by induction. Apply it to our neighborhoods. Their union is all of $`H`$, so every vertex of the intersection is isolated. As $`\alpha_H=|H|-k`$, at least $`|H|-2k`$ vertices are isolated.

Finally $`|A'|`$ is linear whereas $`2^k=o(n)`$. At least one maximum neighborhood is repeated. The number of singles from $`A'`$ is at most $`u(1+2^{-j})-1`$, and at most $`2k`$ more come from $`H`$. This proves $`s\le S_k`$ and completes the proof.
