# The exact minimum and all extremal graphs for odd cycles near the threshold

Write $`k_\ell(G)`$ for the maximum size of a family of edges in a simple graph $`G`$ such that every two distinct members lie on a common simple cycle of length $`\ell`$. The cycle may depend on the pair. Let $`\chi_\ell(G)`$ be the minimum number of colors making every such cycle rainbow. Thus $`k_\ell(G)\le\chi_\ell(G)`$.

**Theorem.** There is an absolute constant $`c>0`$ such that the following holds for all sufficiently large $`n`$. Take integers

```math
7\le\ell\le cn,\qquad \ell\text{ odd},\qquad
1\le j\le cn,\qquad E=\lfloor n^2/4\rfloor+j.
```

Choose $`p\ge q\ge0`$ with $`p+q=n-1`$ and $`p`$ as small as possible subject to

```math
C=\binom{p+1}{2}+\binom{q+1}{2}\ge E.
```

Over graphs on $`n`$ vertices with at least $`E`$ edges, the two minima are

```math
\boxed{\min_G k_\ell(G)=\min_G\chi_\ell(G)
= E-\binom{q+1}{2}.}
```

For either minimum the extremal graphs are exactly the following. Take two cliques of orders $`p+1,q+1`$ meeting in one vertex. Delete any $`C-E`$ edges of the larger clique. No other edges are present.

For instance, at one edge above the threshold the answer for every length in the theorem is

```math
\begin{cases}
\binom{m+2}{2}-1 & n=2m,
\\ \binom{m+2}{2}   & n=2m+1 .
\end{cases}
```

This gives the exact term in [Plasma AI's Question 4](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=11) and a uniform extension in both parameters. The [source review](REVIEW.md) distinguishes the earlier leading asymptotics.

## 1. The structure behind the formula

We prove the following statement along arbitrary sequences as $`n\to\infty`$. Take an odd $`\ell\ge7`$ with $`\ell=o(n)`$. Suppose

```math
e(G)>\lfloor n^2/4\rfloor,\qquad
k_\ell(G)\le n^2/8+O(ns),\qquad 1\le s=o(\sqrt n).
```

**Cut vertex assertion.** Eventually there is a vertex $`v`$ such that the other vertices split into two sets of sizes $`n/2+O(s)`$ with no edges between them. In each set together with $`v`$, every vertex misses just $`o(n)`$ other vertices of that set, uniformly. All edges in each of the two resulting subgraphs form a compatible family for length $`\ell`$.

Here and below compatibility refers to length $`\ell`$. We first explain why the assertion suffices. Work along any sequence with the edge parameter $`j=o(n)`$, $`j\ge1`$, and $`\ell=o(n)`$ as above. Use $`s=\sqrt j`$. The capacity computation is

| Order | $`p,q`$ | Choose the least $`t\ge0`$ satisfying | $`C-E`$ |
| --- | --- | --- | --- |
| $`2m`$ | $`m+t,m-1-t`$ | $`t(t+1)\ge j`$ | $`t(t+1)-j`$ |
| $`2m+1`$ | $`m+t,m-t`$ | $`t^2\ge j`$ | $`t^2-j`$ |

Thus $`t=O(s)`$ and $`0\le C-E\lt 2t`$. After the deletions in the theorem the larger block still has more edges than the smaller. Indeed their initial difference is $`n(p-q)/2`$. Every cycle is confined to a block. Use distinct colors within each, reusing the palette across the two blocks. This gives the claimed upper bound, which is $`n^2/8+O(ns)`$.

Conversely, consider any host with $`k_\ell(G)`$ at most that bound. Apply the cut vertex assertion, writing $`p'\ge q'`$ for the orders after removing $`v`$. By capacity $`p'\ge p`$, so $`q'\le q`$. The edges on the larger side together with $`v`$ give

```math
k_\ell(G)\ge e(G)-\binom{q'+1}{2}\ge E-\binom{q+1}{2}.
```

Equality requires $`e(G)=E`$, $`q'=q`$ and a full smaller block. This proves both claims along every such sequence. If there were no uniform $`c`$ and starting order, for each $`i`$ we could take a failure at $`n\ge i`$ with $`j,\ell\le n/i`$. That would contradict the sequence result.

## 2. Beginning with two dense parts

For the cut vertex assertion, we may initially suppose $`e(G)\le\lfloor n^2/4\rfloor+\lfloor ns\rfloor`$. Otherwise first take a spanning subgraph at this upper limit, which preserves the bound on $`k_\ell`$. A split as in the assertion has capacity $`n^2/4+O(s^2)`$ by the table above. Since $`s^2=o(ns)`$, the truncated case cannot occur infinitely often.

Let $`D`$ be the minimum number of edits to two disjoint cliques, with orders free. We need

```math
D=O(ns),\qquad |A_0|,|B_0|=n/2+O(s)
\tag{1}
```

for a minimizing partition $`A_0,B_0`$. For $`\ell=7`$ the first estimate follows by applying the [threshold theorem](PROOF.md) after removing all but one of the extra edges, then restoring them. The second follows from the larger-part estimate in Section 3 of that proof. We give the details permitting variable lengths next.

### Keeping the two specified edges

Suppose $`\ell\ge9`$. Call an edge bad if some set of at most five other vertices blocks every simple path of length $`\ell-6`$ between its ends. There are $`o(n^2)`$ bad edges. In fact, fix one blocking set per bad edge. Sample each vertex independently with probability $`1/2`$. Keep the bad edges with both ends sampled and all blockers unsampled. The expected number kept is at least $`2^{-7}`$ times the number of bad edges. They form a graph without a cycle of length $`\ell-5`$, since omitting any edge of that cycle would give the forbidden path.

To justify the density bound, any graph with $`\Omega(n^2)`$ edges has a bipartite subgraph of minimum degree $`\Omega(n)`$. Take a cut retaining at least half the edges, then successively discard vertices of degree less than the initial number of retained edges divided by $`2n`$. In this bipartite subgraph fix a vertex $`w`$. Retain on the opposite side only its neighbors, and remove $`w`$. There are still $`\Omega(n^2)`$ edges by the degree bound. Pass again to minimum degree $`\Omega(n)`$. Greedily take a path of even length $`\ell-7=o(n)`$ starting on the neighbor side. Both ends see $`w`$. Closing through it gives the required even cycle.

In the subgraph left after deleting all bad edges, a seven-cycle through two specified edges gives an $`\ell`$-cycle through those edges in the original graph. Replace any unmarked edge by a path of length $`\ell-6`$ avoiding the other five vertices. For $`\ell=7`$ no deletion is needed.

### Transfer of the stability estimate

Here are the modifications to [Sections 1–5 of the threshold proof](PROOF.md). Use a graph with exactly $`\lfloor n^2/4\rfloor+1`$ edges and $`k_\ell\le n^2/8+O(ns)`$.

1. **Nearly bipartite case.** In Section 1 choose every auxiliary cross-path vertex typical whenever it is taken from a common neighborhood of typical vertices. In the first case each displayed cycle has an unmarked cross edge between typical vertices, on the segment through $`t`$ or $`c`$, or next to $`s`$. In the second case use the cross path between the two remaining ends, or the edge $`st`$ for adjacent marks. Replace that edge by a cross path of length $`\ell-6`$. Alternate sides through fresh typical vertices up to the last two steps, then use a common neighbor. This retains the same gap.
2. **Variance.** In Section 2 apply [spectral cleaning](CLEANING.md) to the graph with the bad edges deleted. A common closed seven-walk in the final graph yields a seven-cycle before spectral cleaning, then a common $`\ell`$-cycle in the original graph by the preceding replacement. The total number of deletions is $`o(n^2)`$. Thus the variance argument with the [weighted walk inequality](WALKS.md) applies unchanged.
3. **Minimum degree and the split.** Return to the original threshold graph before the low-degree deletion in Section 2. Require the three-edge path there to avoid any set of at most $`\ell`$ other vertices. For disjoint edges the path through $`p`$ together with the two edges has length four. Extend greedily to length $`\ell-3`$, then close by the three-edge path avoiding all internal vertices. For incident edges extend their two-edge path in the same way. The minimum degree is linear. If the path condition fails, the obstructing set still has size $`o(n)`$. Both neighborhood estimates and the split in Section 2 therefore still hold.
4. **Dense parts.** In Section 3 common neighborhoods are linear in the retained part. The closure path of length three or five can grow by $`\ell-7`$ steps. In Sections 4 and 5 keep the same thresholds and retained families. Any core path of length two to five allowed by the path observation there can grow by $`\ell-7`$ steps. For a length of at least four choose fresh core neighbors at both terminals first, then fill the remaining length of at least two between these neighbors by a greedy prefix and a common neighbor. The two new neighbors can be reserved while avoiding only a bounded number of vertices, since $`\tau n\to\infty`$. For each cycle choose the short pieces first and lengthen just one piece. In Section 4 take the longer of the two paths for edges of one family, the path of length three or five for two crossing edges, and the core path after the fresh crossing step for a mixed pair. In the three cases of Section 5 one may lengthen the path following $`az`$ whenever that segment is used, and the three-edge path from $`y`$ to $`a`$ otherwise. In particular the required common neighbor $`t`$ in the last case is reserved first. The only paths that must avoid a growing set during construction have both ends inside a core with linear common neighborhoods.

For clarity, if the threshold edit bound $`D=O(ns)`$ failed, pass to $`D/(ns)\to\infty`$. Parts 1–3 above give $`D=o(n^2)`$. Writing the part orders as $`n/2\pm d`$, the larger-part bound gives $`nd=O(D)`$. Hence $`n=o(D)`$, $`d^2=o(D)`$ and $`k_\ell\le e/2+o(D)`$. These are precisely the estimates used in Sections 3–5 for the matching and the contradiction to minimality, now valid by part 4. This proves the threshold edit bound. Restore the removed extra edges to get $`D=O(ns)`$ for $`G`$ itself. The same larger-part bound for $`G`$ gives $`d=O(s)`$. This proves (1).

## 3. Removing exceptional vertices

We will distinguish errors of order $`n`$ in the edge count. A fixed degree cutoff in (1) may leave too many errors. Instead stop when the largest remaining discrepancy is small relative to the remaining number of edits.

Keep the partition $`A_0,B_0`$ fixed. For any remaining vertex let $`h`$ count the missing neighbors among the **other** remaining vertices of its own part, and $`b`$ count its neighbors in the remaining opposite part. Use the score $`\max\{h,b-\sqrt n\}`$. Put

```math
\varepsilon=(s/\sqrt n)^{1/3},\qquad
r_*=\lfloor\varepsilon\sqrt n\rfloor .
```

After $`i`$ removals write $`T_i`$ for $`n`$ plus the number of missing internal pairs and present crossing pairs on the remaining vertices. Remove a vertex of maximum score $`t_i`$ at step $`i`$ if

```math
s t_i>\varepsilon T_{i-1}
```

and stop otherwise, with a cap of $`r_*`$ removals. Denote the removed set by $`R`$, its size by $`r`$, and the two remaining cores by $`A,B`$. Let $`\Delta`$ be the maximum remaining score. Write $`H_A,H_B`$ for the numbers of missing pairs within the two cores, $`H=H_A+H_B`$, $`X=e(A,B)`$ and $`T=T_r=n+H+X`$.

The scores are nonincreasing, and $`T_{i-1}-T_i\ge t_i`$. We have $`r=o(\sqrt n)`$, $`r\Delta\le D`$ and $`\Delta=o(n)`$. Indeed, at the cap $`\Delta\le D/r_*=o(n)`$, and at an earlier stop $`s\Delta\le\varepsilon(n+D)`$. The core orders are $`n/2+O(r+s)`$. Each core vertex misses at most $`\Delta`$ others in its core and has at most $`\Delta+\sqrt n`$ neighbors in the opposite core.

For each $`z\in R`$, let $`\eta_z`$ be its original crossing degree minus its original number of missing internal neighbors. Counting relative to the two disjoint cliques gives

```math
e(G)=n^2/4-n/2+d^2+X-H+\sum_{z\in R}\eta_z+O(r^2).
\tag{2}
```

Only pairs in $`R`$ can be counted twice. Let $`L`$ consist of the vertices in $`R`$ whose crossing degree **at removal** was at least $`\Delta+\sqrt n`$. Put $`P=R\setminus L`$. A vertex of $`L`$ has more than $`\Delta+10`$ neighbors in each core. Indeed moving a vertex to the other part cannot reduce $`D`$, so its original internal degree is at least its original crossing degree minus $`d+1`$. Now $`d+r=o(\sqrt n)`$. For a vertex of $`P`$ removed at step $`i`$, the missing internal count at removal was $`t_i\ge\Delta`$, since the other score term was strictly below $`\Delta`$. Thus

```math
\eta_z\le\sqrt n+r\quad(z\in P),\qquad
\eta_z\le-\Delta+r+2\quad(z\in P_0),
\tag{3}
```

where $`P_0`$ consists of those in $`P`$ having at most two neighbors in the opposite core.

### A matching on the two parts

Take $`F_A`$ to consist of the internal edges of $`A`$ and all edges from $`A`$ to vertices of $`R\cap A_0`$ having more than $`\Delta+10`$ neighbors in $`A`$. Define $`F_B`$ symmetrically. Both sizes are $`n^2/8+O(ns)`$ by (1). Within an original part the edges omitted cost at most $`O(r^2+r(\Delta+10))=O(ns)`$.

Each family is compatible. For disjoint edges join two core ends by a two-edge path, and the remaining ends by a path of length $`\ell-4\ge3`$ through the core. For incident edges join the unshared ends by a path of length $`\ell-2`$. In the length-three case pick a fresh neighbor of the first end in the core, then a neighbor of that vertex and the other end, possible since at most $`\Delta`$ others are missed. For a longer path reserve neighbors at both ends first, then connect within the core. The same rule will be used below. Between core vertices we can construct any required path of length at least two and at most $`\ell`$, avoiding $`o(n)`$ prescribed other vertices, by using a greedy prefix and a final common neighbor.

Form a bipartite graph on $`F_A,F_B`$ joining edges that are incompatible. A maximum matching leaves only $`O(ns)`$ vertices unmatched. Indeed by Kőnig's theorem the matching size is at least $`|F_A|+|F_B|-k_\ell(G)`$, since the complement of a minimum vertex cover is a compatible family. Call matched edges **mates**. All but $`O(n(s+r))`$ of the pairs within each core are present edges having mates internal to the other core, allowing for missing edges, unmatched edges and mates meeting $`R`$.

## 4. How much can the exceptional vertices contribute?

For any subset $`U\subseteq L`$, put $`u=|U|`$ and $`S_a=N(a)\cap U`$ for each core vertex $`a`$. We will use

```math
\sum_{z\in U}\eta_z\ \le
\ \frac n4\max\{0,3-u\}+o(n).
\tag{4}
```

The error is uniform in $`U`$. For internal mates $`aa',bb'`$ in $`A,B`$ respectively, we have the implication

```math
x\in S_a\cap S_b\quad\Longrightarrow\quad
S_{a'}\cup S_{b'}\subseteq\{x\}.
\tag{5}
```

Indeed if a different $`y\in U`$ sees $`a'`$, use the cycle $`a,x,b,b',t,y,a',a`$. There is a common neighbor $`t\ne b`$ of $`b',y`$ in $`B`$ since $`y`$ has more than $`\Delta+10`$ neighbors there. For longer lengths replace the edge $`b't`$ by a path of length $`\ell-6`$ in $`B`$ avoiding the other vertices. The case of $`y`$ seeing $`b'`$ follows by exchanging the parts. The argument permits either orientation of each edge.

The sum of the four label counts is at most $`2u+\max\{0,3-u\}`$. If $`|S_a|+|S_b|`$ and $`|S_{a'}|+|S_{b'}|`$ are both at most $`u`$ this is immediate. If either is at least $`u+2`$, its two sets have at least two common elements and (5) makes the other two sets empty. For a sum of $`u+1`$ the opposite sum is at most two.

Put $`\alpha_z=|N(z)\cap A|/|A|`$ and $`\beta_z=|N(z)\cap B|/|B|`$. Averaging the four counts over internal mates gives

```math
2\sum_{z\in U}(\alpha_z+\beta_z)
\le 2u+\max\{0,3-u\}+o(1).
```

Indeed averaging over all pairs within each core instead changes the result by $`O(u(s+r)/n)=o(1)`$ by Section 3. Also $`\eta_z=(n/2)(\alpha_z+\beta_z-1)+O(r+s+1)`$. This proves (4). Apply it just to the positive contributions in $`L`$, and use (3) on $`P`$. The sum of all positive contributions in $`R`$ is $`O(n)`$. By (2) and the strict edge excess,

```math
\sum_{z\in R}\max\{-\eta_z,0\}=O(T),\qquad |P_0|\Delta=O(T).
\tag{6}
```

### The removal cap is never needed

We claim

```math
s(\Delta+\sqrt n)=o(T).
\tag{7}
```

This follows at an early stop since $`s\sqrt n=o(n)`$. Suppose along a subsequence that $`r=r_*`$. For $`i\lt j\le r`$ we have

```math
t_i>\frac{\varepsilon}{s}T_{i-1}
\ge\frac{\varepsilon}{s}\max\{T,(j-i)t_j,(r-i)\Delta\}.
```

Here $`\varepsilon r/s\to\infty`$ and $`\varepsilon n/s`$ grows faster than $`\sqrt n`$. Consider the three intervals of removal indices

```math
[r/7,2r/7],\qquad [3r/7,4r/7],\qquad [5r/7,6r/7].
```

Throughout these intervals $`t_i\le 7D/r=o(n)`$, $`\Delta+\sqrt n=o(t_i)`$, and every score in a later interval is little-oh of every score in an earlier one. By (6), at most $`O(s/\varepsilon)=o(r)`$ indices have $`\eta_z\lt -t_i/2`$. Every remaining vertex of these intervals belongs to $`L`$, since in $`P`$ its original crossing degree would be at most $`\Delta+\sqrt n+r=o(t_i)`$ and it would miss at least $`t_i`$ vertices of its own part.

Choose one remaining vertex in each interval. Two were in the same original part, say $`A_0`$. Call them $`x,y`$ at indices $`i\lt j`$. Then $`x`$ has at least $`t_i/2-r`$ neighbors in $`B`$. This follows directly if its crossing degree gave the score, and otherwise from $`\eta_x\ge-t_i/2`$. They miss at most $`t_i,t_j`$ vertices of $`A`$, respectively.

There are $`\Omega(nt_i)`$ internal edges of $`B`$ touching a neighbor of $`x`$, by the core minimum degree. All but $`O(n(s+r))`$ have mates internal to $`A`$. By (5) such a mate has both ends missing $`x`$, or at least one end missing $`y`$. The number available is at most $`t_i^2+n t_j`$. But

```math
t_i^2+n t_j+O(n(s+r))=o(nt_i),
```

a contradiction. This proves (7).

## 5. Paying for edges between the cores

We show that the crossing edges can be paid for by the missing pairs and by half the loss at $`P_0`$. We work along subsequences with either $`T=O(n)`$ or $`T/n\to\infty`$. The estimate is

```math
X\ \le\ \frac{\gamma}{2}H+\frac12|P_0|\Delta+o(T),
\qquad
\gamma=\begin{cases}
2 & T=O(n),
\\ 3/2 & T/n\to\infty.
\end{cases}
\tag{8}
```

The strict saving in the second case will rule out that case. We prove the one-sided bound

```math
X\le\gamma H_B+|P_0\cap B_0|\Delta+o(T)
\tag{9}
```

and then average it with its counterpart.

For $`b\in B`$ let $`h(b)`$ count its missing neighbors in $`B`$, excluding itself. Call $`b`$ active if it has at least three neighbors in $`A`$. For each $`a\in A`$ let $`Z_a`$ be its neighbors in $`B`$, restricted to active vertices when $`T/n\to\infty`$. Write $`p_a=|Z_a|`$, $`M=\max_{a\in A}p_a`$. The restriction loses at most $`2|B|=o(T)`$ edges in the case where it is used. Thus

```math
\sum_{aa'\in E(A)}(p_a+p_{a'})
=\sum_{a\in A}p_a d_A(a)
=(n/2)X+o(nT).
\tag{10}
```

Unmatched edges contribute $`O(nsM)=o(nT)`$ by (7). When estimating the remaining terms by unions, the total cost of overlaps is negligible since

```math
\sum_{aa'\in E(A)}|Z_a\cap Z_{a'}|
\le\sum_{b\in B}\binom{d_A(b)}2
\le(\Delta+\sqrt n)X=o(nT).
\tag{11}
```

### Cycle tests for a mate

Consider an internal matched edge $`aa'`$ of $`A`$ and a mate $`bb'`$ internal to $`B`$. A useful test is whether for every $`z\in Z_a`$ we can find a crossing edge $`xy`$, $`x\in A,y\in B`$, disjoint from $`a,a',b,b',z`$, with $`a'x,b'y`$ present. In that event **every** $`z\in Z_a`$ is a missing neighbor of $`b`$.

Indeed, if $`z\notin\{b,b'\}`$ sees $`b`$, use the cycle

```math
a,z,b,b',y,x,a',a.
```

Lengthen $`xa'`$ inside $`A`$ by $`\ell-7`$ steps if necessary. If $`z`$ equals one end of the mate, call its other end $`w`$. Use the path $`a',a,z,w`$, a path of length $`\ell-5\ge2`$ within $`B`$ from $`w`$ to $`y`$ avoiding $`z`$, and then $`y,x,a'`$. This last case only needs $`a'x,xy`$.

Here is a second test. If $`b'`$ is active and $`z\notin\{b,b'\}`$ sees $`b`$, use $`a',a,z,b,b',t`$ for a neighbor $`t\in A\setminus\{a,a'\}`$ of $`b'`$, then an internal path of length $`\ell-5`$ back to $`a'`$ avoiding $`a`$. If $`z=b`$ use the shorter path $`a',a,b,b',t`$ with one extra step on the return. For $`z=b'`$ we may use the preceding endpoint construction whenever the edges $`a'x,xy`$ are available with $`x,y`$ fresh. In particular the two tests together show that $`Z_a`$ consists of missing neighbors of $`b`$ if

- there is a fixed $`x\in A\setminus\{a,a'\}`$ adjacent to $`a'`$ with at least three neighbors in $`B`$, and
- either $`b'`$ is active or it has at least three neighbors in $`Z_x`$.

In the second alternative choose $`y`$ in this intersection avoiding $`b,z`$. When $`b'`$ is active the endpoint construction just takes any neighbor of $`x`$ in $`B`$ outside $`\{b,b'\}`$.

Lastly, if the mate is $`bu`$ with $`b\in B`$ and $`u\in R\cap B_0`$ having at least three neighbors in $`A`$, the second test works with $`u`$ in place of $`b'`$. The case $`z=u`$ is impossible. Thus $`Z_a\cup Z_{a'}`$ consists of missing neighbors of $`b`$, without a condition on $`x`$.

### Bounded maximum relative to the mean scale

Pass to a further subsequence with either $`M=O(T/n)`$ or $`Mn/T\to\infty`$. In the former case, if there are no six disjoint edges between $`A,B`$, at most ten vertices cover them all by a maximal matching. Then $`X\le10(\Delta+\sqrt n)=o(n)`$ and (9) follows.

Otherwise fix six disjoint crossing edges $`x_i y_i`$. Exclude the vertices in $`A`$ equal to or nonadjacent to some $`x_i`$ and those in $`B`$ equal to or nonadjacent to some $`y_i`$. There are $`O(\Delta+1)`$ excluded vertices. Discard from (10) the terms with either edge of the matched pair touching an excluded vertex or $`R`$. Their cost is at most $`O(n(\Delta+1+r)M)=o(nT)`$. For the remaining terms every orientation passes the first cycle test since at most five vertices must be avoided. Hence $`Z_a\cup Z_{a'}`$ consists of missing neighbors of both $`b`$ and $`b'`$. By (11) we may charge the term to $`(h(b)+h(b'))/2`$ up to negligible total error. The mates are distinct, so the total is at most $`|B|H_B+o(nT)`$. This proves (9) in the first case.

### Large maximum

Suppose $`Mn/T\to\infty`$, so in particular $`M\to\infty`$. Fix $`x`$ with $`p_x=M`$ and put $`Y=Z_x`$. Call $`b\in B`$ deficient if it is inactive and has at most two neighbors in $`Y`$. Write $`W`$ for these vertices and $`h_Y(b)`$ for the number of other vertices of $`Y`$ missed by $`b`$. Then

```math
h_Y(b)\ge M-3\quad(b\in W),\qquad |W|=O(T/M).
```

Also $`|P_0|M=O(T)`$ by (6) and $`r\sqrt n=o(n)`$.

First treat the terms whose mates touch $`W`$ or $`P_0`$, giving priority to $`P_0`$ when both are touched. There are $`O(nT/M)`$ such terms. Their smaller summands $`\min(p_a,p_{a'})`$ total $`o(nT)`$. Indeed, put $`K=\sqrt{MT/n}`$. Terms with smaller summand at most $`K`$ cost $`O(KnT/M)`$. When both summands exceed $`K`$, at most $`X/K`$ vertices have such large counts, so the cost is at most $`X^2/K`$ by summing one count over the possible other ends. Both bounds are $`o(nT)`$.

For a mate touching $`P_0`$ charge the larger summand at most $`M`$ to the endpoint in $`P_0\cap B_0`$. These charges total at most

```math
|B||P_0\cap B_0|M
\le (n/2)|P_0\cap B_0|\Delta+o(nT).
```

For the other mates touching $`W`$, charge at most $`h_Y(b)+3`$ to one such endpoint $`b`$. The additive threes cost $`o(nT)`$.

Among the remaining terms, mates meeting $`R`$ have the form $`bu`$ in the last cycle test. Indeed every vertex of $`R\cap B_0`$ outside $`P_0`$ has at least three neighbors in $`A`$. The charges to $`h(b)`$ in this case total at most $`2rH_B=o(nT)`$, up to (11).

The remaining mates are internal and have both ends outside $`W`$. Ignore terms with $`x`$ on the edge in $`A`$, at cost $`O(nM)=o(nT)`$. Ignore the individual summand $`p_a`$ if $`a'`$ misses $`x`$, and likewise on exchanging the ends. This costs at most $`\Delta X=o(nT)`$ in total, by summing $`p_a`$ against the number of choices of $`a'`$. For each summand still counted, the two cycle tests above apply for either ordering of $`b,b'`$. The union of the sets still counted is therefore missing at both $`b,b'`$. Use (11) again to charge at most $`(h(b)+h(b'))/2`$ per such mate.

After the $`P_0`$ term, the total charge in (10) is at most

```math
|B_0|\left(\frac12\sum_{b\in B\setminus W}h(b)
+\sum_{b\in W}h_Y(b)\right)+o(nT).
```

Here each endpoint occurs in at most $`|B_0|`$ distinct mates. Each missing pair inside $`B`$ contributes at most two to the parentheses. If $`T/n\to\infty`$, $`Y`$ consists of active vertices and is disjoint from $`W`$. A missing pair inside $`W`$ then contributes zero, a pair outside contributes one, and a pair with just one endpoint there contributes at most $`3/2`$. This proves (9) by (10) and $`|B_0|=n/2+O(s)`$. The argument on the other side is identical. This proves (8), since any subsequence violating the estimate would have a further subsequence in the cases treated.

## 6. A single cut vertex

If $`T/n\to\infty`$ along a subsequence, (2), (3), (4) and (8), with $`d^2+r^2=o(n)`$, give

```math
0\le e(G)-n^2/4
\le O(n)-\tfrac14 H-\tfrac12 |P_0|\Delta+o(T).
```

Consequently $`H+|P_0|\Delta=o(T)`$, and (8) gives $`X=o(T)`$, contradicting $`T=n+H+X`$. Therefore $`T=O(n)`$.

Now the other case of (8) gives, by (2) and (3),

```math
\sum_{z\in L}\eta_z\ \ge\ n/2+\tfrac12 |P_0|\Delta-o(n).
```

The set $`L`$ is nonempty. By (4) it has exactly one member $`v`$, with $`\eta_v=n/2+o(n)`$ and $`|P_0|\Delta=o(n)`$. Thus $`v`$ sees all but $`o(n)`$ vertices of both parts. Also $`X-H\le o(n)`$ by (8). Equation (2) now gives $`\sum_{z\in P}\eta_z\ge-o(n)`$. Since the sum of the positive terms here is $`o(n)`$, every vertex of $`P`$ has $`\eta_z\ge-o(n)`$ uniformly. Its crossing degree is at most $`\Delta+\sqrt n+r=o(n)`$, so it misses just $`o(n)`$ vertices within its part.

It follows that in each of $`A'=A_0\setminus\{v\}`$ and $`B'=B_0\setminus\{v\}`$, every vertex misses $`o(n)`$ others. If a crossing edge $`cd`$ remains, $`c\in A',d\in B'`$, take all edges in $`A'`$ whose ends both see $`c,v`$, and all edges in $`B'`$ whose ends both see $`d,v`$. Together they number $`n^2/4-o(n^2)`$. Within one side any two are compatible by dense paths. Across the two sides, for edges $`aa',bb'`$ use

```math
a,a',c,d,b',b,v,a,
```

lengthening $`a'c`$ inside $`A'`$ when necessary. This contradicts the assumed upper bound on $`k_\ell(G)`$. Thus no crossing edge remains. In each side together with $`v`$, every vertex misses $`o(n)`$ others, so the dense paths of Section 3 give compatibility for all pairs of edges within it. This proves the cut vertex assertion and the theorem.
