# Exact edge theorem and the forest of missing pairs

Fix $`k\ge2`$ and $`r\ge\lceil 3k/2\rceil`$. Throughout, $`n`$ is sufficiently large in terms of these fixed integers. Put

```math
 a=\max(0,2k-r),\qquad N=n-k.
```

Write $`t_r(m)`$ for the edge count of the balanced complete $`r`$-partite graph on $`m`$ vertices. We prove that the largest number of edges in a $`K_{r+1}`$-free graph on $`n`$ vertices requiring at least $`r+k`$ colors is

```math
 \boxed{t_r(n+k)-kn+k-\binom{k}{2}-2a.}
```

The same analysis identifies the building blocks of every adjacency spectral maximizer. The [spectral proof](SPECTRAL.md) determines their sizes and proves uniqueness up to isomorphism.

## 1. Three building blocks

A join takes disjoint graphs and adds every edge between different graphs. Both clique numbers and chromatic numbers add under joins. We use the following blocks with independent parts $`U_i`$ of sizes $`p_i`$. A vertex of a part is ordinary if it is not singled out as a mark. Assume there is an ordinary vertex in each part.

- **Single part.** Use just one independent set.
- **Pentagon.** Use two parts, mark one vertex in each, and insert every cross-edge except the one between marks. Add a vertex adjacent exactly to the two marks. This is a blow-up of a pentagon with clique number two and chromatic number three.
- **Three parts.** Use the construction below with two additional vertices.

For the three-part block mark $`b_1`$ in part one, $`a_2,b_2,c_2`$ in part two and $`a_3,b_3`$ in part three. Start with all cross-edges and remove the seven edges in

```math
 \{a_2,b_2\}\times\{a_3,b_3\},\qquad
 \{b_1\}\times\{b_2,c_2\},\qquad
 \{b_1b_3\}.
```

Add adjacent vertices $`x,y`$ with neighborhoods in the parts given by

```math
 N_U(x)=U_1\cup\{a_2,b_2,a_3,b_3\},\qquad
 N_U(y)=(U_3\setminus\{a_3\})\cup\{b_1,b_2,c_2\}.
```

This block has clique number three. A four-clique using just one of $`x,y`$ would need a deleted edge, and their three common neighbors in the parts are independent. Its chromatic number is five. In a putative four-coloring the three ordinary representatives have distinct colors. Label them by their parts. Each vertex in part $`i`$ can only use color $`i`$ or the fourth color. If one of $`x,y`$ takes the fourth color and the other color $`i`$, then $`b_i`$ has no color available. Otherwise their ordered colors must be $`(2,1),(3,1)`$ or $`(3,2)`$. These force both ends of $`a_2b_1,a_3b_1`$ or $`b_3c_2`$, respectively, to take the fourth color. Five colors suffice by giving $`x,y`$ fresh colors.

Take the join of

```math
 a\text{ three-part blocks},\qquad
 k-2a\text{ pentagons},\qquad r-2k+a\text{ single parts}.
```

These counts are nonnegative in the stated range. The join has $`r`$ parts, $`k`$ additional vertices, clique number $`r`$ and chromatic number $`r+k`$. Call this the proposed join.

## 2. Why exactly two missing parts per exception

Use the [structure theorem](STRUCTURE.md) with $`s=r+k`$, for any spectral maximizer or the selected edge maximizer. Take the clique of representatives $`C`$, the parts $`U_i`$ and the remaining set $`F`$ as there. Since the parts are independent,

```math
 r+k\le\chi(G)\le r+\chi(G[F])\le r+|F|.
```

Every vertex in $`F`$ misses at least two representatives. Thus $`L\ge k`$ and $`W\ge k(2r-3)`$ in the notation of that theorem. The proposed join attains both costs with one ordinary representative per part. The minimum-cost conclusion forces equality in the appropriate bound. Hence $`F`$ is a clique of size $`k`$ and every $`h\in F`$ misses exactly two parts of $`C`$. Denote the pair of indices by $`D_h`$.

View the parts as vertices and put an edge $`h`$ on $`D_h`$ for each $`h\in F`$. For an endpoint $`i`$ of $`h`$ put

```math
 X_{hi}=N(h)\cap U_i,\qquad z_{hi}=|X_{hi}|.
```

Every incident part $`i`$ has a vertex adjacent to **all** of $`F`$. Indeed, choose an incident $`h`$, color $`U_j`$ by color $`j`$ for every $`j`$, give $`h`$ color $`i`$, and give all other exceptional vertices distinct fresh colors. If every vertex of $`X_{hi}`$ missed another exceptional vertex, each could take the color of one it misses. That would use only $`r+k-1`$ colors.

Choose such a common neighbor $`b_i`$ in each incident part. The graph of pairs is a **forest**. A cycle of length $`d`$ (including a repeated pair as length two) gives a clique of its $`d`$ exceptions, the $`r-d`$ representatives outside the cycle, and one $`b_i`$ on the cycle. This is forbidden.

## 3. Necessary missing edges and lost adjacencies

Let $`d_i`$ now denote the degree of part $`i`$ in the forest. Define

```math
 A=\sum_i\binom{d_i}{2},\qquad
 B=\sum_T\binom{|E(T)|}{2},
```

where the sum is over the components. Thus $`A`$ counts pairs of incident edges and $`B`$ counts pairs of edges in the same component. If $`v`$ parts are incident to edges, then

```math
 B\ge A\ge \sum_{d_i\gt0}(d_i-1)=2k-v\ge a.
```

Write $`M`$ for the number of missing cross-edges between parts, $`w_i=k-d_i`$ for the number of exceptions seeing the representative of $`U_i`$, and $`R`$ for the number of missing adjacencies from an exception $`h`$ to a vertex in a part outside $`D_h`$. Define the net change from the representative neighborhoods by

```math
 J=e(F,U)-\sum_i w_i p_i=\sum_{h,i\in D_h}z_{hi}-R.
```

Here and below a sum over incidences takes both endpoints of each forest edge once.

For $`h=ij`$, all edges between $`X_{hi}`$ and $`X_{hj}`$ are missing. Otherwise those endpoints, $`h`$ and the other $`r-2`$ representatives form a forbidden clique. Furthermore $`b_i b_j`$ is missing for any nonadjacent parts of the same tree. Use the exceptions along the path, both common neighbors and all representatives outside the path. A tree with $`q`$ edges has $`\binom q2`$ nonadjacent vertex pairs. Thus

```math
 M\ge B+\sum_{h=ij} z_{hi}z_{hj}.
```

Consider a two-edge path $`i,j,l`$ with edges $`h=ij`$ and $`g=jl`$. There must be an edge between $`X_{hi}`$ and $`X_{gl}`$. Otherwise color $`h,g`$ by $`i,l`$, the other exceptions with fresh distinct colors, and move $`X_{hi}\cup X_{gl}`$ to one more fresh color. Again only $`r+k-1`$ colors would suffice. For such an edge, at least one endpoint misses the opposite exception $`g`$ or $`h`$, since otherwise both exceptions, both endpoints and the representatives outside the path form a forbidden clique. This costs one loss in $`R`$. Losses used for different paths are distinct. The part of the endpoint and the opposite edge determine the path uniquely in a forest. Hence $`R\ge A`$.

We need a further restriction on sizes. For each incidence $`h=ij,i`$ set $`\epsilon_{hi}=1`$ if some vertex of $`X_{hi}`$ misses an exception $`g\ne h`$ incident at the **other** end $`j`$. Otherwise set it to zero. At each $`j`$ at most one incident edge can have zero indicator at its opposite end, by the preceding path argument. Thus

```math
 E=\sum_{h,i\in D_h}\epsilon_{hi}\ge 2k-v\ge a.
```

At the middle part $`j`$ of the path above, some vertex sees exactly $`F\setminus\{g\}`$ among the exceptions. To prove this, give $`h,g`$ colors $`j,l`$ and the other exceptions fresh distinct colors. Move each vertex of $`X_{hj}`$ that misses one of the other $`k-2`$ exceptions to a color of such an exception. If all remaining vertices of $`X_{hj}`$ see $`g`$, they can share one more fresh color with $`X_{gl}`$, since the two sets then have no edges between them. This would again be a forbidden coloring.

Consequently the set $`X_{hi}`$ contains $`b_i`$ and a distinct vertex missing just $`g`$ for every $`g\ne h`$ incident at $`i`$. A vertex witnessing $`\epsilon_{hi}=1`$ is different from all these, since a second edge at $`j`$ cannot also meet $`i`$. It follows that

```math
 z_{hi}\ge d_i+\epsilon_{hi}.
```

Put $`P=\sum_{h=ij}(z_{hi}-1)(z_{hj}-1)`$. Expanding this last lower bound gives

```math
 P\ge\sum_{h=ij}\big(\epsilon_{hi}(d_j-1)+\epsilon_{hj}(d_i-1)\big)\ge A.
```

The last inequality counts each adjacent edge pair at least once, as the two opposite indicators cannot both be zero. Also $`\sum_{h,i\in D_h}z_{hi}\ge 2k+2A+E`$.

## 4. Joint optimization

For $`0\lt t\le1`$ the preceding counts give

```math
 \begin{aligned}
 tJ-M &\le k-B-P-tR-(1-t)\sum_{h,i\in D_h}z_{hi}
 \\ &\le (2t-1)k-B-(3-t)A-(1-t)E.
 \end{aligned}
```

In the proposed join $`A=B=E=P=R=a`$ and every inequality is sharp. A pentagon has $`J=2,M=1`$, and the three-part block has $`J=6,M=7`$. So its join value is $`(2t-1)k-(5-2t)a`$.

For edges the exact count is

```math
 e=N^2/2-\frac12\sum_i p_i^2+\sum_i w_i p_i+\binom{k}{2}+J-M.
```

Set $`q_i=p_i-w_i+k=p_i+d_i`$. Then $`\sum q_i=n+k`$ and $`\sum d_i^2=2k+2A`$. Completing the square yields

```math
 e=\frac{(n+k)^2-\sum_i q_i^2}{2}-kn-\binom{k}{2}+A+J-M.
```

The first term is at most $`t_r(n+k)`$. The bound with $`t=1`$ gives $`A+J-M\le k-B-A\le k-2a`$. Take balanced $`q_i`$ in the proposed join and put $`p_i=q_i-d_i`$. For large $`n`$ all ordinary sets are nonempty. This proves the formula.

## 5. Rigidity for the spectral problem

For use in the next proof, suppose $`0\lt t\lt1`$, $`A=B=a`$, and $`tJ-M`$ attains the proposed join value. We claim the graph must be that join for some sizes.

Equality in $`A\ge2k-v\ge a`$ forces all degrees to be at most two. Equality $`A=B`$ excludes a path of three edges. Hence there are $`a`$ two-edge paths, $`k-2a`$ isolated edges and the remaining isolated vertices. We have $`R=E=a`$, $`z_{hi}=d_i+\epsilon_{hi}`$ for every incidence, and the lower bound on $`M`$ is exact.

Each path costs precisely one loss and there are no others. Orient it as $`1,2,3`$ with exceptions $`x=23`$, $`y=12`$, so the loss is at a vertex $`a_3`$ of $`X_{x3}`$ missing $`y`$. There must be such an orientation by the path argument. At the middle part the two required sets have size two and contain the common vertex $`b_2`$ and respectively a vertex $`a_2`$ missing just $`y`$ and a vertex $`c_2`$ missing just $`x`$. The outer sets are $`\{b_1\}`$ and $`\{a_3,b_3\}`$. The required missing cross-edges now give the seven deletions of Section 1. Each isolated edge gives just the two singleton sets and one deleted edge of a pentagon. Exactness of the counts leaves all other cross-edges and all adjacencies between blocks present, proving the claim.
