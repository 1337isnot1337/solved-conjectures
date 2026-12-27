# Two signed levels in the intersecting shadow problem

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3383)

This is an unreviewed partial result for [the question after Theorem 1.10 of Li and Wu](https://arxiv.org/pdf/2612.34910v1#page=5). Let $`r\ge3`$, $`2\le k\lt r`$, $`n\ge 2r+3`$ and put
```math
 b=r-k+1,\qquad t=n-2r-1,\qquad a=t+r.
```
For intersecting families $`\mathcal G`$ of $`(r+1)`$-sets on $`[n]`$, let $`g`$ be the largest difference between their size and the size of the family of all $`b`$-sets contained in them.

**Theorem 1.** If $`(t-1)(k-1)\ge 2r`$, then
```math
 g=\binom{n-1}{r}-\binom{n}{b}.
```
The full stars are the only optimizers.

We give a bound for every parameter below. It is sharp more generally when the sequence of complete intersection scores first increases and then decreases, in the weak sense in both directions. The main step is an adaptation of the last-coordinate argument in the [Ahlswede–Khachatrian theorem](https://doi.org/10.1006/eujc.1995.0092). See also [Filmus on the biased measure](https://yuvalfilmus.cs.technion.ac.il/Papers/AK1.pdf). The two levels have opposite signs. An inequality between binomial differences allows the elimination of all changes off the middle layer at each step.

## 1. The two levels

Call an increasing family $`\mathcal F\subseteq 2^{[n]}`$ admissible if any two members meet in at least $`t`$ elements, including a member taken twice. Write $`\mathcal F_j`$ for its level of size $`j`$. Then
```math
 g=\max_{\mathcal F} W(\mathcal F),\qquad
 W(\mathcal F)=|\mathcal F_a|-|\mathcal F_{a+k}| .
 \tag{1}
```
Indeed, the complements of the members of $`\mathcal G`$ have size $`a`$ and pairwise intersections of size at least $`t`$. Close upward. Their level $`a+k=n-b`$ consists of the complements of the shadow. Conversely, take complements at level $`a`$ of any admissible family. Closing just that level upward can only improve the score.

For $`0\le i\le r`$, let
```math
 \mathcal C_i=\{S: |S\cap[t+2i]|\ge t+i\},\qquad c_i=W(\mathcal C_i).
```
These are admissible. They give
```math
 c_i=\sum_{j=t+i}^{t+2i}\binom{t+2i}{j}
 \left(\binom{2r+1-2i}{a-j}-\binom{2r+1-2i}{a+k-j}\right),
```
where binomial coefficients outside their usual range of lower indices vanish. On taking complements the first family gives the clique on $`2r+1`$ points, the second gives the construction of [Yang and Zhang](https://arxiv.org/abs/2607.03026), and the last gives a full star.

**Theorem 2.** For all the parameters above,
```math
 \max_{0\le i\le r}c_i\ \le\ g\ \le\
 c_0+\sum_{i=1}^r\max\{0,c_i-c_{i-1}\}.
 \tag{2}
```
In particular the two sides coincide for a weakly unimodal sequence.

## 2. Eliminating one coordinate

We use ordinary left shifts. For $`p\lt q`$, replace a set containing $`q`$ but missing $`p`$ by its mate with $`p`$ in place of $`q`$ if that mate is absent. This acts on all sizes at once. In the two sections with exactly one of $`p,q`$ it replaces the pair of families by their union and intersection, with the union on the $`p`$ side. This preserves increasingness. It also preserves the intersection condition. A violating pair would have to consist of a moved set and an unmoved set containing $`q`$ but missing $`p`$. The mate of the latter was present before the shift, giving a violation with the original of the moved set. The sum of all labels in all members decreases under any nontrivial shift, so a shifted family is reached.

Say a family depends on $`[m]`$ if membership is determined by intersection with $`[m]`$. Take any shifted admissible family depending on $`[m]`$ with $`m\gt t`$. Regard it as the increasing family of its allowed traces on $`[m]`$, which themselves belong to the original family. Define
```math
 D=\{X\subseteq[m-1]: X\notin\mathcal F,\ X\cup\{m\}\in\mathcal F\}.
```
If this is empty, we can forget coordinate $`m`$. For $`X\in D`$, adding any element of $`[m-1]\setminus X`$ puts $`X`$ in the family by shifting. Also $`X\cup\{m\}`$ is minimal, since replacing $`m`$ by a deleted element would put $`X`$ in the family. Thus $`D`$ is an antichain.

We can make $`X`$ present without requiring $`m`$, or drop the trace $`X\cup\{m\}`$. All extensions outside $`[m]`$ change together. These operations, on disjoint selections from $`D`$, preserve increasingness. For the intersection condition call $`X,Y\in D`$ conflicting if $`|X\cap Y|=t-1`$. A conflicting pair must have
```math
 X\cup Y=[m-1],\qquad |X|+|Y|=m+t-2.
 \tag{3}
```
Otherwise shifting $`m`$ to a point outside their union in one trace violates the original intersection condition. This argument excludes self-conflicts as $`m\gt t`$. We may make any mutually nonconflicting subfamily present provided we drop the conflicting traces on the other side. A conflict with an old member that contains $`m`$ must involve a trace from $`D`$, since removing $`m`$ from a trace that stays present would already have given a violation.

For $`N=n-m`$ put $`B(j)=\binom Nj`$. Write $`j=a-|X|`$. Making $`X`$ present gives a gain $`v_j`$, and dropping its trace costs $`u_j`$, where
```math
 v_j=B(j)-B(j+k),\qquad u_j=B(j-1)-B(j-1+k).
 \tag{4}
```
These are signed quantities. The indices of a conflicting pair sum to $`N+1`$ by (3). After any edit we may shift again within $`[m]`$. This does not increase $`|D|`$, since the number of allowed traces containing $`m`$ cannot increase and twice that number minus the total number of allowed traces equals $`|D|`$.

First drop any trace with $`u_j\le0`$. If it has zero cost this does not increase $`|\mathcal F_a|`$. After shifting, repeat until all remaining costs are positive, so $`1\le j\le N+1`$. For these indices $`v_j\ge0`$ by binomial symmetry and unimodality, with equality possible only for $`j=N+1`$. If $`N+1-j`$ is absent, make the whole class with index $`j`$ present. This has nonnegative gain, and a tie leaves $`|\mathcal F_a|`$ unchanged.

Now consider two distinct indices $`j,j'=N+1-j`$ that both occur. Both lie in $`[1,N]`$. We have
```math
 v_jv_{j'}\ge u_ju_{j'} .
 \tag{5}
```
Indeed put $`p_s=B(s+k)/B(s)`$ and $`q_s=B(s-k)/B(s)`$ for $`0\le s\le N`$. The first is decreasing and the second increasing, strictly wherever consecutive values are not both zero, by successive binomial ratios. On dividing (5) by $`B(j)B(j-1)`$ the inequality is
```math
 (1-p_j)(1-q_{j-1})\ge(1-p_{j-1})(1-q_j),
```
with both factors on the right positive. Equality requires all four ratios to vanish.

If the two class sizes are $`d_j,d_{j'}`$, one of
```math
 d_jv_j-d_{j'}u_{j'},\qquad d_{j'}v_{j'}-d_ju_j
```
is nonnegative by (5). Choose the larger. These operations make one class present and drop the other, and (3) ensures admissibility. If the best gain is zero, (5) is an equality. The changed traces make no contribution at level $`a+k`$, so $`|\mathcal F_a|`$ does not change.

Each step strictly decreases $`|D|`$ even with the subsequent shifts, so the procedure ends. The score never decreases, and on a tie the size at level $`a`$ never increases. Now either $`D`$ is empty or all of it lies on the central layer $`2j=N+1`$.

## 3. The middle layer

When a central class remains, $`m=t+2i`$ for $`1\le i\le r`$. Write $`h=r-i`$, so $`N=2h+1`$, $`j=h+1`$ and every $`X\in D`$ has size $`t+i-1`$. Write $`u=u_j`$ and $`v=v_j`$.

For any $`p\in[m-1]`$ make all $`X\in D`$ missing $`p`$ present, and drop the remaining traces from $`D`$. By (3) no two of the first group conflict. The result is independent of $`m`$. With a uniform choice of $`p`$ the expected loss is
```math
 \frac{|D|}{m-1}\left((t+i-1)u-iv\right).
 \tag{6}
```
For $`\mathcal C_i`$, the set $`D`$ is the whole middle layer of $`[m-1]`$, and the result is a copy of $`\mathcal C_{i-1}`$ on the coordinates other than $`p,m`$ of $`[m]`$. Thus (6) is precisely
```math
 \frac{|D|}{\binom{m-1}{i}}\,(c_i-c_{i-1}).
 \tag{7}
```
Choose a point with loss no greater than the average and shift on $`[m-1]`$. Starting at $`n`$ we can descend to $`t`$, paying at most the positive increments in (2). An admissible family depending on $`[t]`$ is empty or $`\mathcal C_0`$, whose score $`\binom{2r+1}{r}-\binom{2r+1}{r+k}`$ is positive. This proves (2).

## 4. When the full star wins

For $`\ell\ge1`$ set
```math
 d_\ell=B(h+\ell)-B(h+\ell+1)
       =\frac{2\ell}{h+\ell+1}B(h+\ell).
```
Then $`u=\sum_{\ell=1}^{k-1}d_\ell\gt0`$ and $`v-u=d_k`$. The sequence $`d_\ell/\ell`$ is decreasing up to its first zero and stays zero afterwards. Consequently
```math
 \frac{v-u}{u}\lt\frac{2}{k-1}.
```
The loss in (6) for the full middle layer is positive if $`t-1\ge2r/(k-1)`$, since $`i\le r`$. So all the increments in (2) are strictly positive. This proves the numerical assertion of Theorem 1.

For equality, start from any maximizing family in (1). Every step before the central operation at $`m=n-1=t+2r`$ must have had zero gain, since the total possible loss is exactly $`c_r-c_0`$. Formula (7) forces $`D`$ at this step to be the whole middle layer. An increasing family with this property is exactly $`\mathcal C_r`$ on these coordinates. By the tie rule of Section 2, the starting family therefore has at least $`\binom{n-1}r`$ members on level $`a`$. The Erdős–Ko–Rado theorem with its equality case applies to their complements since $`n\gt 2(r+1)`$. This gives the asserted uniqueness. ∎

For small $`t`$ it can happen that some increments are negative and later ones positive. In that case (2) need not be conclusive. The next argument controls this gap for fixed parameters.

## 5. The fixed-parameter answer

The two sides of (2) can differ because the sequence can fall and then rise. We now solve the large-order problem for **every fixed** $`t,k\ge2`$, even with that behavior.

**Theorem 3.** Fix integers $`t,k\ge2`$ and put
```math
 I=\left\lfloor\frac{(t-1)(k-1)}2\right\rfloor,\qquad m_0=t+2I.
```
For $`n=2r+t+1`$ and all sufficiently large $`r`$,
```math
 g(n,r,k)=c_I.
 \tag{8}
```
The extremal families $`\mathcal G`$ consist of all $`(r+1)`$-sets meeting a fixed $`m_0`$-set in at most $`I`$ points.

Thus for these orders the maximum size of a $`t`$-intersecting family containing no chain of $`k+1`$ distinct sets is
```math
 \sum_{j=1}^k\binom{n}{a+j}+c_I,
```
by [Li and Wu, Theorem 1.8](https://arxiv.org/pdf/2612.34910v1#page=4) and complementation. This gives the eventual value in the odd case of [Balogh, Linz and Patkós, Section 1](https://arxiv.org/pdf/2209.01656#page=3). Their Conjecture 1.8 predicted the candidate with index zero. [Yang and Zhang](https://arxiv.org/pdf/2607.03026#page=4) showed that index one beats it when $`(t-1)(k-1)\ge2`$. The optimizer can be farther along the sequence.

All constants in Sections 5–8 may depend on $`t,k`$. We write $`M=\binom na`$. The point of the argument is to compare **gain in score with the number of changes on level $`a`$**. The first few eliminations together lose at most $`O(M/n^2)`$. After those, we will gain at least a constant times $`1/n`$ per change until only $`m_0`$ coordinates remain. A shadow estimate will then remove the residual error completely.

## 6. Quantitative edits

At a stage with $`m\gt m_0`$ take a shifted family depending on $`[m]`$. Use $`N,B,D,j`$ as in Section 2. We now edit all of $`D`$ at once, then shift on $`[m-1]`$. Decisions on distinct pairs of indices $`\{j,N+1-j\}`$ are independent by (3). For an edit let $`L`$ count the sets on level $`a`$ added or removed, before the new shifts. The symmetric difference between the initial and final levels has size at most $`L`$. In fact each left shift moves a set to a position which is present in the initial shifted level if its source was present there, so the overlap cannot decrease.

**Off the middle.** There are choices with nonnegative gain. For $`N`$ sufficiently large these choices can ensure gain at least $`\eta L/N`$ for a constant $`\eta\gt0`$, where $`L`$ here counts the changes off the middle. Write $`d_s`$ for the number of traces of index $`s`$, using zero for a missing index.

For $`j\le0`$ drop that class and make the opposite class present. This has nonnegative gain and makes no changes at level $`a`$. For $`1\le j\lt j'=N+1-j\le N`$ define
```math
 p_s=\frac{B(s+k)}{B(s)}\quad(0\le s\le N).
```
The gains from making first one class and then, as an alternative, the other class present are
```math
 \begin{aligned}
 G_1&=B(j)\bigl[d_j(1-p_j)-d_{j'}(1-p_{j'-1})\bigr],
 \\ G_2&=B(j-1)\bigl[d_{j'}(1-p_{j'})-d_j(1-p_{j-1})\bigr].
 \end{aligned}
```
The respective numbers of changes are $`L_1=B(j)(d_j+d_{j'})`$ and $`L_2=B(j-1)(d_j+d_{j'})`$. In particular
```math
 \frac{G_1}{B(j)}+\frac{G_2}{B(j-1)}
 =d_j(p_{j-1}-p_j)+d_{j'}(p_{j'-1}-p_{j'}).
 \tag{9}
```
The right side is nonnegative. These choices apply even when only one class occurs.

For large $`N`$, if $`j\le N/3`$, then $`p_{j-1}\ge2`$ and $`p_{j'}\le1/2`$ by the product of the $`k`$ binomial ratios. So $`G_2\ge L_2/2`$. In the remaining range both $`j,j'`$ lie between $`N/3`$ and $`2N/3+1`$. For $`s=j,j'`$ we have $`p_s`$ bounded below by a positive constant and
```math
 p_{s-1}-p_s=p_s\frac{k(N+1)}{s(N-s-k+1)} .
```
Indeed $`p_{s-1}/p_s=(N-s+1)(s+k)/(s(N-s-k+1))`$. The right side of (9) is therefore at least a constant times $`(d_j+d_{j'})/N`$. One of the two choices gives the required gain.

**On the middle.** With $`m=t+2i`$, $`N=2h+1`$, let $`D_*`$ denote this class alone. Its number of changes is $`L_*=|D_*|B(h)`$ for every choice of $`p`$ in Section 3. By (6) some choice has gain at least
```math
 \frac{i d_k-(t-1)u}{(m-1)B(h)}L_* ,
 \tag{10}
```
where $`d_k`$ now denotes the binomial difference of Section 4. In particular the loss is at most $`(t-1)L_* /(m-1)`$. For large $`h`$,
```math
 \frac{h d_k}{B(h)}\longrightarrow2k,\qquad
 \frac{h u}{B(h)}\longrightarrow k(k-1)
```
by the formula in Section 4. For $`i\ge I+1`$, the quantity $`2k-(t-1)k(k-1)/i`$ has a fixed positive lower bound. Since $`i/(m-1)`$ is also bounded below, (10) gives gain at least $`\eta L_*/N`$ for all large $`N`$, decreasing $`\eta`$ if necessary.

In summary, fix $`N_0`$ so that for $`N\ge N_0`$ these combined edits have gain at least $`\eta L/N`$. For $`N\lt N_0`$ we use the nonnegative off-middle gain and the bound on the loss from (10).

## 7. The last few variables and the first few variables

We start the descent at $`m=n`$ with any shifted maximizer in (1). First consider a stage $`N\lt N_0`$ at which $`W(\mathcal F)\gt0`$. Put $`\mu_s=|\mathcal F_s|/\binom ns`$. These densities are nondecreasing by counting inclusions between consecutive levels. Since $`t,k`$ are fixed,
```math
 0\le\mu_{a+1}-\mu_a
 \le\mu_{a+k}-\mu_a
 \le 1-\frac{\binom n{a+k}}{M}=O(1/n).
 \tag{11}
```
Count the pairs $`(S,q)`$ with $`|S|=a`$, $`q\notin S`$, $`S\notin\mathcal F`$ and $`S\cup\{q\}\in\mathcal F`$. Their number is
```math
 (n-a)M(\mu_{a+1}-\mu_a)=O(M).
```
Among $`q\in[m]`$, the last coordinate $`m`$ has the fewest such pairs. Indeed its count is the number of members on level $`a+1`$ containing $`m`$, minus the number on level $`a`$ missing $`m`$. The first is smallest and the second largest by shifting. Hence the count for $`m`$ is $`O(M/n)`$. This count is precisely
```math
 \sum_{X\in D} B(a-|X|).
```
Every change on level $`a`$ in Section 6 has index $`1\le j\le N`$ and costs at most $`B(j)+B(j-1)\le (1+N_0)B(j)`$ changes for that trace. So $`L=O(M/n)`$, and by (10) the potential loss is $`O(M/n^2)`$ at this stage.

There are only $`N_0`$ such stages, and the initial score is at least $`c_0=\Omega(M/n)`$. For the latter, $`\binom{2r+1}r/M`$ tends to $`2^{-t}`$ and $`r(1-\binom{2r+1}{r+k}/\binom{2r+1}r)`$ tends to $`k(k-1)`$. Thus the positive-score hypothesis persists for large $`r`$.

For the rest of the descent to $`m_0`$ the gain is at least $`\eta L/n`$ per stage. The total gain on this part is at most $`O(M/n^2)`$, since the initial family was optimal and the earlier loss was at most that much. By the triangle inequality, for the final shifted family $`\mathcal H`$ depending on $`[m_0]`$ and the initial family $`\mathcal F`$,
```math
 |\mathcal F_a\mathbin{\triangle}\mathcal H_a|=O(M/n).
 \tag{12}
```

## 8. Exactness and equality

For a fixed trace $`X\subseteq[m_0]`$, put $`s=n-m_0`$ and $`d=a-|X|`$. On the remaining coordinates we compare the levels of sizes $`d,d+k`$. We have $`d=s/2+O(1)`$, and $`\binom sd/M`$ tends to $`2^{-m_0}`$. The family $`\mathcal H`$ is either full or empty at this trace. By (12) the fraction of discrepancies at the lower level tends to zero.

Here is the form of Kruskal–Katona we need. For fixed $`k`$, with $`j=s/2+O(1)`$, any nonempty family of $`o(\binom sj)`$ sets of size $`j`$ has strictly more sets in its shadow at $`j-k`$ than in the family, for all sufficiently large $`s`$. Indeed fix a positive integer $`D_0`$ large enough that $`s-D_0\lt 2j-k`$. Since $`\binom{s-D_0}j/\binom sj\to2^{-D_0}`$, the initial colex segment of the same size fits on $`s-D_0`$ points. There the ratio $`\binom{s-D_0}{j-k}/\binom{s-D_0}j`$ exceeds one, so counting inclusions proves the strict assertion for the colex segment. Its shadow is minimum by Kruskal–Katona.

* If $`\mathcal H`$ is empty at $`X`$, the lower part of $`\mathcal F`$ there is sparse. By complementation in the $`s`$ coordinates and the shadow fact, its upper shadow at $`d+k`$ is strictly larger if the lower part is nonempty. Hence this trace contributes at most zero, strictly less for any discrepancy at level $`d`$.
* If $`\mathcal H`$ is full at $`X`$, the missing upper sets in $`\mathcal F`$ are sparse too, by monotonicity of the missing fractions. Their lower shadow is missing. If there are any missing upper sets, there are strictly more missing lower sets by the shadow fact. If only lower sets are missing, the loss is immediate.

Summing over $`X`$ gives $`W(\mathcal F)\le W(\mathcal H)`$, with equality only when the lower levels coincide. Thus $`\mathcal H`$ is a maximizer and $`\mathcal F_a=\mathcal H_a`$.

By Section 4 all the increments through $`I`$ are strictly positive, since $`2i\le(t-1)(k-1)`$ for $`i\le I`$. Applying the descent of Sections 2–3 starting at $`m_0`$ therefore gives $`W(\mathcal H)\le c_I`$, proving (8). If $`I=0`$, the only positive-score choice on $`[t]`$ is $`\mathcal C_0`$. Otherwise, at $`m=m_0`$ all trace indices are in $`[1,N]`$ for large $`r`$. Any noncentral trace in $`D`$ would give strictly positive gain from the off-middle edits of Section 6 alone, keeping the middle unchanged. This contradicts optimality. Thus all of $`D`$ is central, and (7) forces the full middle layer for equality, as in Section 4. This proves $`\mathcal H=\mathcal C_I`$.

It remains to reverse the initial shifts. Suppose that on level $`a`$ one shift $`p\gets q`$ gives the family of sets having at least $`t+I`$ points of an $`m_0`$-set $`B`$. Work with a maximizing increasing family throughout. Its level $`a+k`$ is exactly the upper shadow from level $`a`$, since otherwise closing that level upward would improve the score. This applies before and after the shift.

If $`p,q`$ have the same membership in $`B`$, the level is invariant under the transposition and no change was possible. The case $`q\in B,\ p\notin B`$ is impossible since the output is shifted for this pair and the two roles are asymmetric. Let $`p\in B,\ q\notin B`$. The only pairs for which an orientation must be chosen in the input are
```math
 Z\cup Y\cup\{p\},\qquad Z\cup Y\cup\{q\},
```
where $`Z\subseteq B\setminus\{p\}`$ has size $`t+I-1`$ and $`Y\subseteq[n]\setminus(B\cup\{q\})`$ has size $`h=r-I`$. Exactly one member of each pair occurs. The ground set for $`Y`$ has size $`2h`$.

For fixed $`Z`$ this orientation is constant in $`Y`$. Two adjacent $`h`$-sets, differing by one exchange, fit in a common $`(h+k)`$-set as $`h\ge k`$ for large $`r`$. If their orientations differed, both corresponding upper sets with that common extension would occur. Both would survive shifting, whereas only the $`p`$ orientation occurs in the upper shadow of the output. This proves constancy by successive exchanges.

Finally let the complements of $`Z,Z'`$ in $`B\setminus\{p\}`$ be disjoint $`I`$-sets. Then $`|Z\cap Z'|=t-1`$. Opposite orientations, with complementary choices for $`Y`$, violate $`t`$-intersection. For $`I\gt0`$ the graph of disjointness on $`I`$-sets of $`t+2I-1\ge2I+1`$ points is connected, since any two sets differing by one exchange have a common disjoint set. For $`I=0`$ there is only one $`Z`$. Hence all orientations agree. The input differs at most by exchanging $`p,q`$ in $`B`$. Reversing all shifts proves the equality assertion of Theorem 3. ∎

This establishes the exact eventual answer for each fixed pair and the star range of Theorem 1. It still leaves orders that can depend on both parameters.
