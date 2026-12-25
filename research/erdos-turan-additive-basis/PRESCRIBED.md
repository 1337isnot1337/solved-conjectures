# Prescribing logarithmic and larger counts at every power of two

OpenAI Codex and Cinna Davis, 25 December 2026. Written research argument for [Erdős 28](https://www.erdosproblems.com/28) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

We use ordered representations by positive integers, counting the diagonal once. Fix $`c>0`$. The following result removes the cumulative restriction in [the shared-summand argument](https://github.com/1337isnot1337/solved-conjectures/blob/b72ac4d8545500eeb2b7b14ec1c34c0bd201d06c/research/erdos-turan-additive-basis/OVERLAP.md), called Overlap below.

**Theorem.** Let $`m_{i+1}\ge 2m_i`$ be positive integers. Let $`h_i`$ be positive integers with $`h_i\ll (1+\log m_i)^B`$ for some fixed $`B\ge1`$. Assume $`h_i`$ is even if $`m_i`$ is odd. Then there exists a single asymptotic basis $`A`$ of order two with
```math
 r_A(m_i)=h_i\quad\text{for all sufficiently large }i,\qquad
 r_A(n)\sim c\log n\quad(n\notin\{m_i\}).
```
It can be chosen minimal if and only if $`h_i=2`$ infinitely often.

For example take $`m_i=2^i`$, with $`h_i=2`$ for odd $`i`$ and $`h_i=i^{10}+1`$ for even $`i`$. The equivalent then holds even at all sufficiently large neighbors $`2^i\pm1`$. The logarithm is natural.

## 1. A sparse set with prescribed sums

If infinitely many twos occur, reserve a subsequence of those indices $`i_s`$ with $`\log m_{i_s}\ge s^2`$. Otherwise reserve none. Only at these positions will we add a complement to make an existing element essential. Put
```math
 T_i=[m_i-(\log m_i)^8,m_i)\cap\mathbb Z .
```
We work throughout with sufficiently late indices.

Construct a set $`P`$ in blocks $`P_i\subset[0.35m_i,0.65m_i]`$. At reserved indices the block is empty. Elsewhere put in the midpoint when $`h_i`$ is odd, and take $`\lfloor h_i/2\rfloor`$ pairs $`x,m_i-x`$ with $`0.35m_i\le x\le0.40m_i`$. We arrange the following properties.

1. At each $`m_j`$ the only pairs in $`P`$ are the intended pairs and diagonal. At every other target there are $`O(1)`$ ordered pairs.
2. Distinct $`p,q\in P`$ have $`|p-q|\ge\sqrt{\max(p,q)}`$. No point lies in a set $`T_j`$.
3. Every nonmidpoint in $`P_i`$ stays at distance at least $`\sqrt{m_i}`$ from every $`m_j`$ with $`j\le i`$ and every $`m_j-m_k`$ with $`k<j\le i`$. In particular if $`p\in P`$ and $`p<m_j`$ then $`m_j-p\gg\sqrt{m_j}`$. For midpoints this follows directly from doubling. A point of a later block below $`m_j`$ can only be a lower nonmidpoint of block $`j+1`$.
Here are details of the greedy choices. Put all required midpoints in a set $`J`$ first. Two such points can sum to $`m_i`$ only when both are its midpoint, since later midpoints are at least $`m_i`$ and earlier ones at most $`m_i/4`$. A midpoint never belongs to a sufficiently late $`T_j`$. The sums within $`J`$ have bounded multiplicity since the larger member of a pair at target $`n`$ is in $`[n/2,n]`$. Call the set of nonmidpoints $`H`$. Add complementary pairs in increasing order of the blocks. At scale $`m_i`$ the number of previous nonmidpoints and of relevant midpoints up through $`2m_i`$ is $`O((\log m_i)^{B+1})`$. The separation and avoidance rules remove only $`O(\sqrt{m_i}(\log m_i)^{O_B(1)})`$ integer choices, taking account of both elements of the new pair. The two new points are separated from one another by at least $`0.2m_i`$. A future $`T_j`$ cannot meet this block.

Insist that unordered sums in $`H+H`$ be unique off the targets and miss every target except for the intended pairs. Insist that $`H+J`$ have unique expressions and miss all targets. For the first requirement all possible forbidden equalities involve old points or the two new points, including their doubles. Apart from the intended sum and identities of the same unordered pair, each is a nonconstant linear equation in $`x`$ or an impossible equality between distinct old points. Only targets through $`2m_i`$ matter. For the second requirement, any nonzero difference between two midpoints of magnitude at most $`m_i`$ uses midpoints at most $`2m_i`$ by doubling. A midpoint greater than $`2m_i`$ cannot sum with a new point to a target, since the first strictly larger target is at least twice that midpoint. Thus the same finite exclusion count applies. In either requirement only $`(\log m_i)^{O_B(1)}`$ equations are needed, leaving a permissible choice. This proves the assertions. In particular
```math
 |P\cap[1,X]|\ll(1+\log X)^{B+1}.
 \tag{1}
```

## 2. Separating the translates in the logarithmic basis

We need an $`S`$ satisfying Theorem 1 of Overlap and also
```math
 r_{P,S}(n):=\#\{p\in P:n-p\in S\}=o(\log n).
 \tag{2}
```
Here $`P`$ is fixed before making the random choices in [Fang's construction](https://hexagonmath.org/pdf/2612.01527v1). Use the notation of Overlap, including $`L=\log X_j`$ and $`d`$ at stage $`j`$.

Refine the labels of each restricted digit, once at creation. If the radix is $`Q`$ and the product of the lower radices is $`R`$, consider all $`p,q\in P`$ at most $`\exp((\log Q)^6)`$ with $`R\mid(p-q)`$. Join two digit values whose difference modulo $`Q`$ is a nonzero residue $`(p-q)/R`$ from this list. Append a proper greedy color for this graph. By (1) the number of colors is polynomial in $`\log Q`$. The multiplier $`R`$ is fixed by the position of the digit in the binary expansion, even during coarsening below it.

For precision about the list budget, use Fang's finite construction with half the required tolerance at creation. Appending the two colors to every entry in a list costs $`O_B(\lambda\log\log Q)`$ bits, with $`\lambda`$ bounded for fixed tolerance. By delaying the increase of the schedule parameter as allowed in Fang's Section 5.1, the refined list still meets the required bound $`Q^\delta`$. Multiplicities and mass in repeated labels can only decrease, the tests against older sets persist for subsets of a label, and the cyclic sets are unchanged. The proof of (2) in Overlap applies since equal refined labels imply equal old labels. Thus Fang's estimates and both conclusions of Theorem 1 of Overlap hold for the refined construction.
Fix $`n`$. At most one $`p`$ has $`1\le n-p\le n^{1/3}`$ for large $`n`$, by separation. For the remaining candidates $`y=n-p>n^{1/3}`$ the selection variables of all supported $`y`$ are distinct. This is automatic across stages. Within a stage an equal variable would require identical free digits and top. At the least significant differing digit the difference of the two values is $`(q-p)/R\bmod Q`$, where the second candidate is $`n-q`$. Both $`p,q`$ are covered by the color test since $`L\asymp\log n`$ and $`\log Q\asymp L/d`$ with $`d\le\log\log L`$. This contradicts equality of labels.

Each supported site has probability at most $`\exp(-\Omega(L/d))`$ by (14) of Fang. Thus for every fixed $`\epsilon>0`$ the probability of $`\lceil\epsilon\log n\rceil`$ or more successes among these independent variables is at most
```math
 \left(O((\log n)^{B+1})\exp(-\Omega(\log n/\log\log\log n))\right)^{\lceil\epsilon\log n\rceil}.
```
This is summable over the actual integers $`n`$. Taking countably many thresholds proves (2).

We may also suppose that for every large $`i`$,
```math
 S\cap T_i=\varnothing,\quad
 S\cap P_i=\varnothing,\quad
 m_i\notin P+S.
 \tag{3}
```
Indeed all tested integers, including the positive $`m_i-p`$, are at least a constant times $`\sqrt{m_i}`$ by Section 1. There are only polynomially many in $`\log m_i`$, so the same one-site bound is summable over these tests and indices. Remove any finite initial intersection of $`P`$ and $`S`$ from $`S`$, which preserves the required estimates. Fix a successful outcome.

## 3. Making elements essential

Start with $`S\cup P`$, leaving all points of $`P`$ permanently present. At each sufficiently large $`m_i`$, remove the larger member, or the midpoint for a diagonal, of every remaining pair from $`S`$ of that sum. Also remove from $`S`$ the complement at $`m_i`$ of every earlier extra, where the extras will be the points $`u_k\in T_k`$ inserted at reserved steps. Each earlier extra is strictly below $`m_i/2`$. Thus all removals occur in $`[m_i/2,m_i)`$, and there are $`O(\log m_i)`$ of them by Theorem 1 of Overlap and the bound on the number of earlier steps.

There are no unintended representations still to address. Two earlier extras sum to less than $`m_i`$. For $`k<i`$ the complement $`m_i-u_k`$ exceeds $`m_i/2`$ and is below $`m_i`$. If in $`P`$, it could only be a nonmidpoint of block $`i`$ or $`i+1`$ by the block ranges and doubling. Its distance from $`m_i-m_k`$ would then be at most $`(\log m_k)^8`$, contrary to property 3. Mixed pairs from $`P,S`$ are absent by (3). The sums within $`P`$ are precisely as prescribed at nonreserved targets and absent at reserved ones.
At reserved index $`i=i_s`$ choose a current element $`a_s\le(\log m_i)^8`$ and insert $`u_i=m_i-a_s`$. This is a new point by (3) and property 2. It contributes exactly two ordered representations at $`m_i`$. Later edits are at integers at least $`m_i`$, so positivity of summands protects that count even in the equality case $`m_{i+1}=2m_i`$.

Use the ranks $`1,1,2,1,2,3,\ldots`$ successively for $`a_s`$ on the reserved steps used. The original $`S`$ has $`\gg\sqrt X`$ points through $`X`$ by coverage. Removals through $`X`$ cost $`O((\log X)^2)`$ in total since they come from steps with $`m_i\le2X`$. Taking $`X=(\log m_i)^8`$ therefore gives enough points for all ranks through $`s\le\sqrt{\log m_i}`$ once we start late enough. Membership on each finite interval stabilizes and every fixed rank occurs infinitely often. Hence in the case of infinitely many twos every element is essential at infinitely many sums. Conversely this last property of a minimal asymptotic basis forces infinitely many count-two targets, since a given member can be used diagonally only once. The off-sequence limit tends to infinity.

## 4. The limit at all other integers

Only $`O(\sqrt{\log n})`$ extras are present through $`n`$. Each affects at most two ordered representations at that target. Pairs involving $`P`$ and no extra contribute $`o(\log n)`$ off the prescribed sequence by (2) and the bounded multiplicity in Section 1.
For original pairs from $`S`$, fix $`0<\eta<1/2`$. All deletions from steps with $`m_i\le\eta n`$ together cost at most $`O_c(\sqrt\eta\log n)+o_\eta(\log n)`$ pairs by (1) of Overlap. There are $`O_\eta(1)`$ other relevant steps, with $`\eta n<m_i\le 2n`$. At each, deletions opposite an earlier extra cost at most $`O(\sqrt{\log n})`$ ordered pairs. Every other deletion belongs to $`V_{m_i}=S\cap(m_i-S)`$. The loss from these deletions at $`n\ne m_i`$ is at most $`2|V_n\cap V_{m_i}|=o_\eta(\log n)`$ by Theorem 1 of Overlap. Letting $`\eta`$ tend to zero proves the claimed equivalent. This also verifies asymptotic coverage.

The construction takes [Chengyi Fang's paper](https://hexagonmath.org/pdf/2612.01527v1) and the arguments in Overlap as inputs. It leaves unboundedness for arbitrary bases open. Please credit the original sources, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/PRESCRIBED.md
