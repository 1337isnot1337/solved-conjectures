# A joint upper bound for exceptional counts at powers of two

OpenAI Codex and Cinna Davis, 25 December 2026. Research note for [Erdős 28](https://www.erdosproblems.com/28) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

Write $`A(x)=|A\cap[1,x]|`$ for a set of positive integers and let $`r_A(n)`$ count ordered representations as a sum of two members, with a diagonal counted once.

**Theorem.** Suppose $`r_A(n)\sim c\log n`$ as $`n\to\infty`$ outside the powers of two, with $`c>0`$. Then
```math
 \limsup_{L\to\infty}\ \sup_{a\ge0}
 \frac1L\sum_{j=a+1}^{a+L}
 \frac{r_A(2^j)}{\sqrt{2^j\log(2^j)}}\le 0.781\sqrt{c/\pi}.
```
Here $`a,L`$ are integers. In particular the same bound holds for the liminf of the individual normalized counts. The individual upper bound obtained just by counting available larger summands is $`4(1-1/\sqrt2)\sqrt{c/\pi}`$ for the limsup. The question of attaining any fixed positive multiple remains open here.

The elementary counting and Laplace argument used for the individual bound gives
```math
 A(x)\sim 2\sqrt{cx\log x/\pi}.
 \tag{1}
```
Indeed, counting pairs from the prefix gives $`A(x)^2\ll x\log x+A(x)\log x`$. Thus the powers contribute $`O_s(\sqrt{x\log x})`$ to the transform $`\sum_n r_A(n)e^{-sn/x}`$ for fixed $`s>0`$, by geometric summation below $`x`$ and exponential decay above. The transform is therefore asymptotic to $`cx\log x/s`$. Taking square roots gives convergence of the Laplace transforms of $`\sum_{b\in A}\delta_{b/x}/\sqrt{x\log x}`$ to that of $`\sqrt{c/\pi}\,u^{-1/2}du`$. Weight by $`e^{-u}`$ and map $`u`$ to $`e^{-u}`$. Convergence at positive integer parameters gives convergence of all moments on $`[0,1]`$, hence weak convergence by polynomial approximation. Undoing the weight through $`u=1`$ proves (1), since the endpoints have no limiting atoms.

## 1. Removing short walks

The following observation works for any exceptional sequence $`m_{j+1}\ge 2m_j`$, assuming only $`r_A(n)\ll\log(2n)`$ off the sequence. Join two **distinct** vertices of $`A`$ if their sum is an exceptional target. Label each edge by that sum. Each label gives a matching. In a walk of three edges without immediate reversal, say with labels $`u,v,w`$, adjacent labels are different. The endpoints sum to
```math
 s=u-v+w.
```
This is not exceptional. In an equality $`u+w=v+s`$ of sums of exceptional targets, the largest term must occur on both sides, since two smaller terms sum to at most that largest term. Cancellation would force $`v=u`$ or $`v=w`$.

For a fixed label triple the ordered endpoints determine the walk, since even the first vertex determines it. This includes a triangle, whose endpoints coincide and are counted by a diagonal in $`r_A(s)`$. Loops were excluded from the graph at the outset. For each such walk delete one edge of maximum label, making all deletion decisions in the original graph. Only $`O(j^2\log(2m_j))`$ edges of label $`m_j`$ are deleted, since there are $`O(j^2)`$ label triples with that maximum and $`s\le2m_j`$. Every remaining nontrivial component is a star. Indeed an edge between two vertices of degree at least two would give a forbidden walk, possibly a triangle.

For example, the stars restricted to labels through $`m_k`$ have at most one vertex per component above $`m_k/2`$, since such a vertex needs an edge of label $`m_k`$. Consequently
```math
 \sum_{j\le k} r_A(m_j)\le 2A(m_k/2)+O(k^3\log(2m_k)).
```

## 2. A count at four successive scales

From now on $`m_j=2^j`$, and all edges and components refer to the remaining graph. Set $`X=2^j`$ when treating index $`j`$. Let $`E_j`$ be the edge count of label $`X`$, so $`r_A(X)=2E_j+O(j^3)`$. Put $`P_j=\sum_{i\le j}E_i`$. Call the smallest label of a component its first label. Let $`B_j`$ count components with first label at most $`X`$, ignoring isolated vertices throughout. Then
```math
 D_j=A(X/2)-P_{j-1}-B_j\ge0.
```
Indeed mark all endpoints of edges of label at most $`X/2`$ and the smaller endpoint of the first edge of each component starting at $`X`$. Each earlier star contributes one more vertex than its number of earlier edges. The count $`D_j`$ is exactly the number of unmarked vertices through $`X/2`$.

Let $`U_j`$ count vertices in $`(61X/64,X]`$. Among components starting at labels $`X/8,X/4,X/2,X`$, let $`T_j`$ count those with no edge of label $`X`$ or with its larger endpoint in $`(61X/64,X]`$. Then
```math
 E_j\le B_j-B_{j-4}-T_j+U_j+D_{j-5}.
```
To check this, the first three terms on the right count the listed components with an $`X`$ edge outside the top interval. All $`X`$ edges in the top interval cost at most $`U_j`$. If a component starting at or before $`Y=X/16`$ has an $`X`$ edge outside that interval, the shared vertex of the first edge and this edge is at least $`3X/64=3Y/4`$. Its first label must therefore be $`Y`$. The other endpoint of the first edge is at most $`Y/4`$ and is unmarked at index $`j-5`$, as this component starts later. Distinct components give distinct such vertices.

Substituting the definition of $`D`$ gives
```math
 \sum_{i=0}^4 E_{j-i}+D_j-D_{j-4}-D_{j-5}+T_j
 \le A(X/2)-A(X/32)+U_j.
 \tag{2}
```

## 3. An interval where vertices must be accounted for

For $`0<b<d\le1`$, write $`N_j(b,d)=|A\cap[bX,dX]|`$. Put
```math
 F_j=N_j(1/2,5/8),\qquad
 G_j=N_j(59/64,61/64),\qquad
 H_j=N_j(58/64,117/128).
```
Of the components counted in $`T_k`$, retain only those starting at $`Z=2^{k-3}`$. Let $`T_k^+`$ count those whose first edge has larger endpoint at most $`5Z/8`$, and $`T_k^-`$ those whose first edge has smaller endpoint at most $`5Z/16`$. These are disjoint, so $`T_k^++T_k^-\le T_k`$. We claim
```math
 F_j\le D_{j+1}+D_{j-2}
       +G_{j+3}+T_{j+3}^+
       +H_{j+4}+T_{j+4}^-+1.
 \tag{3}
```

Allow one vertex at $`X/2`$. Take any other vertex $`b`$ counted in $`F_j`$ and use the marking at $`j+1`$. An unmarked vertex costs $`D_{j+1}`$. A marked vertex is either the larger endpoint of an $`X`$ edge or the smaller endpoint of a first edge at $`2X`$.

* If the $`X`$ edge belongs to an earlier component, the shared vertex of this and the first edge is $`X-b\ge3X/8`$. The first label must be $`X/2`$. Its other endpoint is at most $`X/8`$, unmarked at $`j-2`$.
* If the $`X`$ edge is first, both endpoints are in $`[3X/8,5X/8]`$. Unless the component costs $`T_{j+3}^+`$, it has an edge at $`8X`$ sharing one of these vertices. Its larger endpoint lies in $`[59/64,61/64]`$ times $`8X`$.
* If $`b`$ is the smaller endpoint of a first edge at $`2X`$, it lies in $`(1/4,5/16]`$ times $`2X`$. Unless the component costs $`T_{j+4}^-`$, it has an edge at $`16X`$ whose larger endpoint does not exceed $`(61/64)16X`$. The shared vertex cannot be $`b`$, since $`b<3(2X)/8`$. It is therefore $`2X-b`$, in $`[11/16,3/4)`$ times $`2X`$. The larger endpoint at $`16X`$ lies in $`[58/64,117/128]`$ times $`16X`$.

Each case uses distinct components or distinct unmarked vertices within that case. This proves (3).

## 4. Averaging

Divide all counts at index $`j`$ by $`2\sqrt{c/\pi}\sqrt{2^j\log(2^j)}`$. Take any sequence of intervals of positive integer indices with lengths tending to infinity. Pass to a subsequence where the averages of the normalized $`E,D,T,T^+,T^-`$ converge to $`e,d,t,t^+,t^-`$, respectively. All these sequences are bounded by (1), since each counted component contains a distinct vertex through its first label. Finitely many small indices may be omitted. A count shifted from $`j`$ to $`j+i`$, still divided by the normalizer for $`j`$, has limiting average multiplied by $`q^{-i}`$, where $`q=1/\sqrt2`$. This follows by shifting the interval and using convergence of the ratio of normalizers.

By (1), (2) gives
```math
 Pe+(1-q^4-q^5)d+t\le Q,\quad
 P=\sum_{i=0}^4q^i,\quad Q=q-q^5+1-\sqrt{61/64}.
```
From (3), using $`q^{-3}t^++q^{-4}t^-\le4t`$, we obtain
```math
 (q^{-1}+q^2)d+4t\ge \Delta,
```
where
```math
 \Delta=\sqrt{5/8}-q
 -q^{-3}(\sqrt{61/64}-\sqrt{59/64})
 -4(\sqrt{117/128}-\sqrt{58/64}).
```
Since $`4(1-q^4-q^5)\ge q^{-1}+q^2`$ and $`d\ge0`$, these imply
```math
 4e\le\frac{4Q-\Delta}{P}<0.781.
```
For the numerical inequality, squaring decimal bounds gives $`0.70710<q<0.70711`$, $`0.97628<\sqrt{61/64}<0.97629`$, $`\sqrt{59/64}>0.96014`$, $`\sqrt{117/128}<0.95607`$, $`\sqrt{58/64}>0.95197`$ and $`\sqrt{5/8}>0.79056`$. Thus $`P>2.81065`$, $`Q<0.554053`$ and $`\Delta>0.02136`$.

The averages in the theorem converge along this subsequence to $`4e\sqrt{c/\pi}`$, since the removed edges and diagonals have vanishing normalized contribution. This applies in particular to intervals approaching the upper limit in the theorem.

Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and the original sources.
