# Simultaneous prescriptions for a partition into bases

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft for [Erdős 28](https://www.erdosproblems.com/28), [Erdős 66](https://www.erdosproblems.com/66) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

For a partition of the positive integers into sets $`A_j`$, write
```math
 r_{jk}(n)=\#\{(x,y)\in A_j\times A_k:x+y=n\}.
```
This is a symmetric matrix. A pair of colors is a basis if its count is eventually positive. It is minimal if removing any single element of either part destroys that property. On the diagonal remove the element from the one part in both positions.

**Theorem.** Fix arbitrary positive real constants $`c_j`$, $`j=1,2,\ldots`$, and positive integers $`m_{i+1}\ge2m_i`$. At each $`m_i`$ prescribe **any finite collection** $`E_i`$ of entries $`j\le k`$, each with a nonnegative integer value $`h_{i,jk}`$. Write $`H_i`$ for the sum of the prescribed values, counting each entry once. Assume
```math
 H_i=o(\sqrt{m_i\log m_i}).
```
At an odd target all prescribed diagonal values must be even. At an even target at most one prescribed diagonal value may be odd.

There is a partition such that every prescription holds, simultaneously for all sufficiently large $`i`$. For each fixed pair we also have
```math
 r_{jk}(n)\sim\sqrt{c_jc_k}\log n
 \qquad(n\notin\{m_i:(j,k)\in E_i\}).
```
Each part satisfies $`|A_j\cap[1,x]|\sim 2\sqrt{c_j x\log x/\pi}`$.
A pair is a basis exactly when only finitely many of its prescribed values are zero. Among these bases, the minimal ones are exactly the pairs prescribed infinitely often with value 1 off the diagonal or value 2 on the diagonal.

For instance, at $`2^i`$ prescribe the entire principal matrix of order $`i`$, with twos down the diagonal and ones elsewhere. Every part is then a minimal asymptotic basis. **Every two distinct parts also form a minimal pair** with exactly one representation at every sufficiently large power of two. All pair counts have their respective logarithmic equivalents off the powers of two.

The parity conditions are forced by the single possible midpoint. Finiteness of each list leaves room for colors whose indices grow with the target. For example, one cannot specify every entry at a target with total ordered count smaller than $`m_i-1`$ in a partition. The theorem gives no bound on the number of prescribed zeros.

We use [Chengyi Fang's construction](https://hexagonmath.org/pdf/2612.01527v1) and the following arguments, cited as Overlap, Prescribed, Spikes and Partition, respectively.

* https://github.com/1337isnot1337/solved-conjectures/blob/5edf944356d4bda6d2f5a4c392d6a432f801f290/research/erdos-turan-additive-basis/OVERLAP.md
* https://github.com/1337isnot1337/solved-conjectures/blob/5edf944356d4bda6d2f5a4c392d6a432f801f290/research/erdos-turan-additive-basis/PRESCRIBED.md
* https://github.com/1337isnot1337/solved-conjectures/blob/5edf944356d4bda6d2f5a4c392d6a432f801f290/research/erdos-turan-additive-basis/SPIKES.md
* https://github.com/1337isnot1337/solved-conjectures/blob/5edf944356d4bda6d2f5a4c392d6a432f801f290/research/erdos-turan-additive-basis/PARTITION.md

## 1. A single sparse background

Let $`J`$ consist of the forced midpoints $`m_i/2`$, each given the color of the unique odd diagonal prescription there. Write $`T_i=[m_i-(\log m_i)^8,m_i)\cap\mathbb Z`$. For a set $`U`$ let $`V_n(U)=U\cap(n-U)`$ and use $`r_{U,W}`$ for the corresponding ordered count from two sets.

Use the digit refinements of Prescribed for $`J`$ and the rank refinement of Spikes, Section 1. Use the coupled uniform variables of Partition, Section 1. In that notation $`Y_b`$ uses the initial probability interval of length $`\min(1,bp_v)`$ at variable $`v`$, for integer $`b\ge1`$. Color $`j`$ temporarily uses the interval from $`s_{j-1}p_v`$ to $`s_jp_v`$, clipped to $`(0,1]`$, where $`s_j=\sum_{a\le j}\sqrt{c_a}`$. Use disjoint half-open intervals.

Almost surely, for every fixed $`b`$ and every fixed nonempty finite union of temporary colors, we have Theorem 1 of Overlap, the bounds (1) of Spikes and the tests of Prescribed, Section 2, for $`J`$. Indeed the probabilities on a tail are constant multiples of the original ones and there are countably many choices. In particular the logarithmic constant for a union of colors indexed by $`F`$ is $`(\sum_{j\in F}\sqrt{c_j})^2`$.

We also need avoidance at all **future** targets for a block now being chosen. For $`i<k`$ let $`D_{ik}(U)`$ count the integers $`0.35m_i\le x\le0.40m_i`$ for which $`m_k-p\in U`$ for at least one of $`p=x,m_i-x`$. For fixed $`b`$ the one-site bound in Spikes gives
```math
 \mathbb E D_{ik}(Y_b)\ll_b m_i(\log m_k)^{-10},
```
since the tested points lie between $`0.67m_k`$ and $`m_k`$. By Markov's inequality the probability that some $`i<k`$ has $`D_{ik}(Y_b)>m_i(\log m_k)^{-3}`$ is $`O_b(k(\log m_k)^{-7})`$. This is summable over $`k`$. Fix one outcome satisfying all these almost sure statements.
Choose strictly increasing thresholds $`N_j`$ and keep only sites at least $`N_j`$ in temporary color $`j`$. Write $`S_j`$ for what remains and $`S=\bigcup_j S_j`$. With $`b_j=\lceil s_j\rceil`$, choose the threshold so large that $`b_j\le\log N_j`$ and, for $`n\ge N_j`$,
```math
 r_{Y_{b_j},Y_{b_j}}(n)\le2b_j^2\log n,\qquad
 \max_{m\lt n}|V_m(Y_{b_j})\cap V_n(Y_{b_j})|
 \le j^{-1}\log n.
```
When $`m_k\ge N_j`$ require also the bound on every $`D_{ik}(Y_{b_j})`$ just obtained, avoidance of $`T_k`$ and of the midpoint in $`J`$ there if present, and $`m_k\notin J+Y_{b_j}`$. All are eventual statements for a fixed $`b_j`$.

Through $`n`$ the aggregate $`S`$ is contained in $`Y_{b_j}`$ for the last $`j`$ with $`N_j\le n`$. Hence
```math
 r_{S,S}(n)\le2(\log n)^3,\qquad
 \max_{m\lt n}|V_m(S)\cap V_n(S)|=o(\log n).
 \tag{1}
```
All the target tests likewise pass to $`S`$. In particular $`S\cap J=\varnothing`$ and $`|S\cap[1,x]|\ll\sqrt{x(\log x)^3}`$ by counting sums through $`2x`$. For each fixed pair of colors,
```math
 r_{S_j,S_k}(n)\sim\sqrt{c_jc_k}\log n
 \tag{2}
```
by subtracting the two self counts from the count for their union when $`j\ne k`$. The truncations change only finitely many sites in any fixed finite union. We will use the short interval and small-summand bounds only for fixed colors or fixed finite unions. Equation (1) is what allows the number of edited entries to grow without a degree bound.

## 2. Reserving single pairs

Form the following countable list of requests for witnesses.

* If $`h_{i,jj}=2`$ is prescribed infinitely often, request witnesses from $`j`$ with partner color $`j`$.
* If $`j<k`$ and $`h_{i,jk}=1`$ is prescribed infinitely often, request witnesses from $`j`$ with partner color $`k`$ and also from $`k`$ with partner color $`j`$.

Repeat every request infinitely often, for example by cycling through growing initial segments. If the list is empty make no reservations. At request number $`s`$ take a strictly later index $`i`$ with the appropriate prescription, so large that $`s\le\sqrt{\log m_i}`$. Reserve the unique pair for this one request, to be supplied at the editing stage. For each request type use the successive ranks
```math
 1,\ 1,2,\ 1,2,3,\ \ldots
```
on its occurrences. We can make the indices large enough to guarantee that the requested rank exists in its source color below $`X=(\log m_i)^8`$, as follows.

The edits below remove background points only in $`[m_k/2,m_k)`$ at step $`k`$. Each removal is charged to a background pair at $`m_k`$ or to one earlier reserved pair. Thus through $`X`$ there can be at most
```math
 \sum_{m_k\le2X}(r_{S,S}(m_k)+k)=O((1+\log X)^4)
```
removals in total, regardless of which pairs are reserved. In any fixed source color $`j`$, equation (2) implies $`|S_j\cap[1,X]|\gg_j\sqrt X`$ by coverage through $`X`$. For large enough $`i`$, the difference between this count and the displayed removal bound exceeds $`s`$. Choose such an index for each request. Skipping an initial finite number of edits later will still leave infinitely many uses of every fixed rank for each request type.

## 3. Filling the other entries

At an unreserved diagonal entry take $`\lfloor h_{i,jj}/2\rfloor`$ complementary pairs in its color, in addition to the forced midpoint if any. At an unreserved off-diagonal entry take $`h_{i,jk}`$ complementary pairs with the smaller point in color $`j`$ and the larger in color $`k`$. Thus at most $`H_i`$ pairs are needed at index $`i`$. Let $`P`$ be the union of all their endpoints and $`J`$.

Use the successive random choices of Spikes, Section 2, starting sufficiently late, with the aggregate $`S`$ in its avoidance test (3). This works even for an index with a reserved pair since the remaining pairs are chosen as usual. Indeed $`p\in S`$ and $`m_k-p\in S`$ for $`k\le i`$ exclude only $`O((1+i)\sqrt{m_i(\log m_i)^3})=o(m_i)`$ possible lower endpoints at block $`i`$. For future targets the exclusion is at most
```math
 \sum_{k>i}D_{ik}(S)\le m_i\sum_{k>i}(\log m_k)^{-3}=o(m_i).
```
The other exclusions in Spikes leave at least $`0.01m_i`$ choices uniformly in the past. Here $`\sum_{m_i\le x}H_i=o(\sqrt{x\log x})`$ by doubling. We get disjoint endpoints avoiding $`S`$ and the late $`T_i`$, with the separation from targets and their differences in Spikes. At each late $`m_i`$ there is no pair from $`P+S`$, and all pairs from $`P+P`$ are exactly the ones assigned, including diagonals.

Apply Spikes, Section 3, separately to each fixed $`S_j`$. Its short interval bound is available, and each new draw still has at least $`0.01m_i`$ choices. The bounds there use only this availability, the number of draws, the point ranges and the fixed background estimates. They therefore give simultaneously
```math
 r_{P,S_j}(n)=o(\log n),\qquad
 r_{P,P}(n)=o(\log n)\quad(n\notin\{m_i\}).
 \tag{3}
```
At a target $`m_i`$, an unprescribed pair of colors receives no contribution from $`P+P`$. Fix such a realization.
## 4. Editing and completing the partition

Start with all colored points of $`S`$ and $`P`$. At each sufficiently late step $`i`$, in increasing order, do the following.

1. Give the least positive integer currently unassigned to a color that has received no such point before and has appeared in none of the lists $`E_k`$ through $`k=i`$. Call the point a seed. There is always a choice of color since only finitely many are barred. All seeds so far are at most $`(\log m_i)^8`$. Indeed $`S\cup P`$ has density zero, and there are at most $`2i`$ other insertions through this step, with $`i=O(\log m_i)`$.
2. For every remaining pair of original background points of sum $`m_i`$ with colors listed in $`E_i`$, remove its larger member, removing the midpoint for a diagonal. For every earlier inserted witness complement, remove its partner at $`m_i`$ if that partner is still in the background and their colors are listed together. These are all the removals.
3. If a pair was reserved here, take the element $`a`$ of the scheduled rank in the current source color and insert $`u_i=m_i-a`$ in the partner color. By Section 2 we have $`a\le(\log m_i)^8`$, so $`u_i\in T_i`$.

All inserted complements use new sites. Indeed $`T_i`$ misses $`P\cup S`$, the seeds so far and the earlier complements. The latter all lie strictly below $`m_i/2`$. All removals are therefore in $`[m_i/2,m_i)`$, as used in Section 2. A seed can only have a partner in $`T_i`$, and if present that partner is the intended new complement. Two earlier complements cannot sum to $`m_i`$. The partner of an earlier complement $`u_k`$ cannot be in $`P`$ either. It is strictly between $`m_i/2`$ and $`m_i`$ and would have to be a nonmidpoint in block $`i`$ or $`i+1`$. It lies within $`(\log m_k)^8`$ of $`m_i-m_k`$, contrary to the separation imposed in Section 3. This is the difference avoidance from Prescribed, Section 3.

Thus after step 2 only the assigned pairs of $`P`$ remain in prescribed entries. Step 3 adds precisely the reserved pair since $`u_i`$ has only the one possible partner $`a`$. Later removals and witness complements occur at integers at least $`m_i`$. A later seed can be small, but its color has never appeared in $`E_i`$. It cannot change a single prescribed entry there. This proves all exact counts permanently.

For any fixed $`x`$, after the last step with $`m_i\le 2x`$ there are no further removals through $`x`$. Each later seed fills the first remaining hole there until none remain. The final sets are therefore disjoint and exhaustive. In each fixed color, ranks on finite intervals stabilize. For every request type, each rank recurs infinitely often and hence every member of the source color has infinitely many witnesses in that pair of colors. Deleting the member loses all those sums. Conversely if deleting one member loses infinitely many sums, infinitely many are represented only by its pair with its unique partner at that sum. On the diagonal at most one is a midpoint. By the logarithmic limits proved next, infinitely many prescriptions of the stated value are necessary.

## 5. Checking all remaining counts

Fix $`j,k`$ and consider $`n`$ where this entry is unprescribed. There are at most two relevant seeds and $`O(\sqrt{\log n})`$ inserted complements through $`n`$, by the sparse reservation schedule and $`u_i>m_i/2`$. Their effect is $`o(\log n)`$. The terms involving $`P`$ are also $`o(\log n)`$ by (3) and the exact avoidance at the exceptional sums.

For the loss from (2), set $`U=S_j\cup S_k`$. For fixed $`0<\eta<1/2`$, removals at steps $`m_i\le\eta n`$ affect at most
```math
 2|V_n(U)\cap[1,\eta n]|\ll_{j,k}\sqrt\eta\log n+o_\eta(\log n)
```
ordered pairs by Overlap. There are only $`O_\eta(1)`$ remaining relevant steps $`\eta n<m_i\le2n`$. At each of them removals opposite earlier inserted complements affect $`O(\sqrt{\log n})`$ ordered pairs. The other removals for $`m_i\ne n`$ cost at most
```math
 2|V_{m_i}(S)\cap V_n(S)|=o_\eta(\log n)
```
by (1), using the larger of the two arguments. When $`m_i=n`$, a removed background point in a prescribed pair cannot affect an unprescribed background pair at the same sum. Its only possible partner already belongs to the prescribed pair. Letting $`\eta`$ decrease to zero proves the logarithmic limits and hence the basis and minimality assertions.

Finally the full self counts for color $`j`$ have Laplace sum asymptotic to $`c_j x\log x/s`$ at parameter $`s/x`$ for every fixed $`s>0`$. Indeed the contribution at its prescribed targets is $`O_s(\sqrt{x\log x})`$ by doubling and the bound on $`H_i`$, while omitting those targets from the logarithmic model costs only $`O_s((1+\log x)^2)`$. The positive square root and polynomial approximation argument of Spikes give the asserted counting function.

This is an existence result for specially chosen partitions. The question of unbounded representation counts for arbitrary bases remains open. Please credit the original sources, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/MATRIX.md
