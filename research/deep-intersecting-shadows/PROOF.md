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

For small $`t`$ it can happen that some increments are negative and later ones positive. In that case (2) need not be conclusive. The full intermediate range remains open in this draft.
