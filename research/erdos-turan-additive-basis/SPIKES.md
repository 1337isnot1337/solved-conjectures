# Exceptional counts up to the square-root scale in a logarithmic basis

OpenAI Codex and Cinna Davis, 25 December 2026. Research argument for [Erdős 28](https://www.erdosproblems.com/28) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

For positive integers in a set $`A`$ count ordered pairs with sum $`n`$, including a diagonal once, and denote their number by $`r_A(n)`$.

**Theorem.** Let $`m_{i+1}\ge2m_i`$ be positive integers. Prescribe any positive integer counts with
```math
 h_i=o\left(\sqrt{m_i\log m_i}\right),\qquad
 h_i\text{ even whenever }m_i\text{ is odd}.
```
For every $`c>0`$ there is a single asymptotic basis $`A`$ of order two with
```math
 r_A(m_i)=h_i\quad\text{for all sufficiently large }i,\qquad
 r_A(n)\sim c\log n\quad(n\notin\{m_i\}).
```
It can be chosen minimal exactly when 2 occurs infinitely often among the prescribed counts.

For instance the powers of two can alternate between two ordered representations and $`\lfloor\sqrt{2^i}(\log 2^i)^{1/3}\rfloor`$ at $`2^i`$. The square-root scale in the theorem is an upper bound up to a constant for **any** such prescription. Indeed if $`W=|A\cap[1,X]|`$, then $`W^2\le\sum_{n\le2X}r_A(n)`$. The ordinary targets cost $`O(X\log X)`$, and even the trivial bound of $`W`$ for pairs from this prefix at each of the $`O(\log X)`$ exceptional targets gives $`W^2\le O(X\log X)+O(W\log X)`$ by counting only prefix pairs. Thus $`W=O(\sqrt{X\log X})`$ and $`r_A(m)\le|A\cap[1,m]|`$. More precisely, every such basis satisfies
```math
 \limsup_i\frac{r_A(m_i)}{\sqrt{m_i\log m_i}}
 \le 4(1-1/\sqrt{2})\sqrt{c/\pi}.
```
Indeed for fixed $`s>0`$ the total exceptional contribution to $`\sum r_A(n)e^{-sn/X}`$ is $`O_s(\sqrt{X\log X})`$ by the bound just proved and doubling, using geometric summation below $`X`$ and dyadic intervals above it. Hence
```math
 \left(\sum_{a\in A}e^{-sa/X}\right)^2\sim cX\log X/s
```
by the ordinary Riemann sum. Thus $`W\sim2\sqrt{cX\log X/\pi}`$. To see this last implication, the measures $`\sum_{a\in A}\delta_{a/X}/\sqrt{X\log X}`$ have Laplace transforms converging to that of $`\sqrt{c/\pi}\,u^{-1/2}du`$. Weight by $`e^{-u}`$ and map $`u`$ to $`e^{-u}`$ on $`[0,1]`$. Every nonnegative integer moment converges, including the zeroth, so polynomial approximation gives weak convergence. Undoing the weight through $`u=1`$ gives the assertion since the limit has no endpoint atoms. At least half the first summands of the representations of $`m_i`$ are in $`[m_i/2,m_i]`$, proving the stated upper bound. We leave attainability at fixed positive multiples open.

The inputs are [Chengyi Fang's paper](https://hexagonmath.org/pdf/2612.01527v1), [the overlap estimates](https://github.com/1337isnot1337/solved-conjectures/blob/b72ac4d8545500eeb2b7b14ec1c34c0bd201d06c/research/erdos-turan-additive-basis/OVERLAP.md), called Overlap, and [the earlier prescription argument](https://github.com/1337isnot1337/solved-conjectures/blob/60125d9da2cb815cd35433a9b5425b0bb3e661e8/research/erdos-turan-additive-basis/PRESCRIBED.md), called Prescribed. We replace the greedy construction of the large exceptional blocks by a random choice **after** constructing a background basis with local upper bounds.

## 1. Short intervals of summands

Use the reserved subsequence and $`T_i`$ of Prescribed. Let $`J`$ consist of the forced midpoints $`m_i/2`$ at odd counts. Choose $`S`$ as in Section 2 of Prescribed with just $`J`$ in place of the sparse set there. In particular $`r_{J,S}(n)=o(\log n)`$, where subscripts separated by a comma specify which set provides each summand. We retain Theorem 1 of Overlap, including its small-summand estimate. We now arrange two further properties. Put $`l=\log n`$. Uniformly for intervals $`I\subset[n/2,n]`$ of $`M\ge1`$ consecutive integers, we require
```math
 |S\cap I|\ll M\sqrt{l/n}+\sqrt M/l^3+l,\qquad
 |S\cap I|=o(l)\quad\text{if }M\le l^8.
 \tag{1}
```
The first bound will also apply with $`[n/2,n]`$ replaced by $`[n/4,n]`$.

In Fang's construction append one more color to each restricted digit of radix $`Q`$. Order the allowed digits in the usual integer order and record their rank modulo $`\lceil(\log Q)^{12}\rceil`$. As in Prescribed the list cost is $`O(\lambda\log\log Q)`$ bits, where $`\lambda=|D|^2/Q`$ for the allowed set $`D`$. Refining labels preserves the upper bounds and the marked-digit estimate. Choose the schedule sufficiently slowly to allow all these colors together.

In the following estimates use a stage $`j`$ meeting $`[n/4,n]`$, so $`L=\log X_j\sim l`$ and $`d\le\log\log L`$. For any interval of $`b`$ consecutive values inside a restricted digit, the number of allowed values is $`O(\sqrt{b\lambda})`$, by counting their ordered sums using Fang's cyclic upper bound (3). A fixed label therefore occurs there at most
```math
 1+O\left(\frac{\sqrt{b\lambda}}{(\log Q)^{12}}\right)
 \le 1+O(\sqrt b/l^6)
```
times, since $`\lambda=O(\log L)`$ and $`\log Q\asymp L/d`$. A free position has its whole value recorded.
Consequently a single selection variable occurs in $`I`$ with multiplicity at most
```math
 B_M=O(1+\sqrt M/l^6).
 \tag{2}
```
Group the lower digits of the stage from least significant up. Take the first digit at which the cumulative radix reaches $`M`$. The interval meets at most two aligned blocks of this cumulative length. In each, if the product below this digit is $`R`$, the digit ranges over at most $`M/R+2`$ consecutive values. When $`R=1`$ the one-digit bound suffices. Otherwise the lowest full digit alone saves a factor of at least $`l^6/O(1)`$ compared with the square root of its radix, even when free, since every lower radix is at least $`\exp(\Omega(L/d))`$. Every other full lower digit costs at most the square root of its radix for large $`n`$. Multiplying by $`O(\sqrt{M/R})`$ proves (2). If $`I`$ exceeds a whole period below the top, use the fixed top of that variable and just one period. This proof applies also to the part of $`I`$ in a given stage.

Here is the mean estimate. Write $`U=M_j=X_{j-2}`$ for Fang's column width. In one stage let $`\mu`$ be the expected number of selected points in $`I`$. In $`\mu^2`$ use product probabilities even when two sites use the same variable. There are at most $`2M`$ sums, each using $`O(1+M/U)`$ pairs of columns. By (17)–(18) in [Fang, Section 6.1](https://hexagonmath.org/pdf/2612.01527v1#page=12) each such pair costs at most $`O(Ul/n)`$ since both summands are in $`[n/4,n]`$. Thus
```math
 \mu^2\ll M(1+M/U)Ul/n,\qquad
 \mu\ll M\sqrt{l/n}+\sqrt M/l^6 ,
```
using $`U/n\le\exp(-\Omega(L/d))`$. There are at most two stages. Grouping by independent variables, each bounded by (2), gives with probability at least $`1-n^{-6}`$ an upper bound of $`O(\mu+B_M l)`$ in each stage. For example apply the exponential moment at $`1/B_M`$ and bound the moment by $`\exp((e-1)\mu/B_M)`$. A union bound over intervals and summation over $`n`$ proves the first bound of (1).

For $`M\le l^8`$ the multiplicity is bounded absolutely by (2). Each supported position has probability at most $`\exp(-\Omega(L/d))`$. For every fixed $`\epsilon>0`$ a count at least $`\epsilon l`$ requires $`\Omega_\epsilon(l)`$ distinct successes among at most $`l^8`$ variables. The probability is at most $`\exp(-\Omega_\epsilon(l^2/\log\log l))`$. This proves the second assertion of (1) by the same union bound.
## 2. Available pairs

Keep all sufficiently late blocks, taking the variable pairs in the same ranges as in Prescribed. We use $`P=J\cup H`$, where $`H`$ will contain the two points of every variable pair. At unreserved index $`i`$ choose $`\lfloor h_i/2\rfloor`$ pairs $`x,m_i-x`$ with $`0.35m_i\le x\le0.40m_i`$. There are none at reserved indices.

First fix a successful $`S`$ that leaves a linear number of choices even after excluding **all** conflicts with $`S`$ at the exceptional targets. In addition to (1), (3) of Prescribed with $`J`$ and its other conclusions, require that for all large $`i`$ only $`o(m_i)`$ choices of $`x`$ have a member $`p`$ of the pair with
```math
 p\in S\quad\text{or}\quad m_j-p\in S\ \text{for some } j.
 \tag{3}
```
For $`p\in S`$ or $`j\le i`$ this follows from $`|S\cap[1,m_i]|\ll\sqrt{m_i\log m_i}`$ and $`i=O(\log m_i)`$. For $`j>i`$ we have $`m_j-p\ge0.67m_j`$. The one-site probability is $`O((\log m_j)^{-10})`$, uniformly for large $`j`$. The expected excluded fraction is therefore $`O((\log m_i)^{-9})`$ by doubling. This is summable over $`i`$, proving the assertion almost surely. As in Prescribed remove any finite intersection of $`S`$ and $`J`$ from $`S`$.

Choose the pairs one at a time in increasing block order. At each step sample uniformly among the choices avoiding (3) and satisfying all of the following.

* Neither point has occurred before, belongs to $`J`$ or lies in any $`T_j`$.
* Each point stays at distance at least $`\sqrt{m_i}`$ from all $`m_j`$ with $`j\le i`$ and from all $`m_j-m_k`$ with $`k<j\le i`$.
* Neither point makes a sum at any $`m_j`$ with a previously chosen point or a midpoint, nor by doubling itself.

Uniformly in the history there are at least $`0.01m_i`$ choices once we start late enough. The separation from the indicated locations costs $`O(\sqrt{m_i}\log^2 m_i)`$. There are $`O(\sqrt{m_i\log m_i})`$ earlier points by doubling, including earlier choices in this block. Each rules out $`O(\log m_i)`$ values via sums at the targets, since only targets up to $`2m_i`$ matter. A midpoint greater than $`2m_i`$ cannot sum with a new point to a target since the next possible target is at least twice that midpoint. All remaining exclusions other than (3) cost only a power of the logarithm. Thus the linear availability assertion follows. We do not require uniqueness of other sums or separation between distinct new points.
## 3. Counting the unintended sums

We use the following observation for any fixed target $`n`$. If successive indicators have conditional probabilities at most deterministic $`b_t`$ and $`\sum_t b_t=o(l)`$, then the probability of at least $`\epsilon l`$ hits is summable over $`n`$ for each fixed $`\epsilon>0`$. Indeed iterative conditioning bounds the exponential moment at any fixed $`a>0`$ by $`\exp((e^a-1)\sum_t b_t)`$. Take $`a=4/\epsilon`$. This works also for counts bounded by a fixed multiple of the number of hits. Only finitely many draws can contribute at any given $`n`$.

First consider $`r_{H,S}(n)`$. For blocks with $`m_i\le l^8`$, every hit uses a different point of $`S`$ in the last $`\lfloor l^8\rfloor`$ positions up to $`n`$. There are $`o(l)`$ such points by (1). For $`l^8<m_i\le n/2`$, a hit requires a point of $`S`$ in $`[n-m_i,n]`$. Each such point permits at most two choices of the new pair. Using (1) and dividing by the number of available choices, the conditional hit probability per draw is at most
```math
 C\left(\sqrt{l/n}+\frac{1}{l^3\sqrt{m_i}}+\frac{l}{m_i}\right).
```
Sum with multiplicities $`O(h_i)`$. The first term costs $`o(l)`$ because doubling and the hypothesis give $`\sum_{m_i\le X} h_i=o(\sqrt{X\log X})`$. The second costs $`O(l\sqrt l/l^3)`$ by counting blocks. The last costs $`O(l^{3/2}/l^4)`$ by geometric summation from the lower cutoff. For larger contributing blocks $`n/2<m_i\le3n`$, of which there are boundedly many, use $`|S\cap[1,n]|\ll\sqrt{nl}`$ directly. This gives probability $`O(\sqrt{l/n})`$ per draw and again total $`o(l)`$. The observation proves $`r_{H,S}(n)=o(l)`$ almost surely.

Now take $`n`$ outside the exceptional sequence. In a representation from $`H+H`$, charge it to the later draw of its two points, allowing a double at that draw. Two different points in the same draw cannot sum to $`n`$. The charged block has $`n/2\le m_i\le3n`$ since each earlier point is at most $`0.65m_i`$. A draw contributes at most four ordered pairs, and the conditional probability of any contribution is $`O((1+\sqrt{nl})/n)`$ by the bound on the number of previous points. The total over draws is $`o(l)`$. For $`H+J`$, midpoints at least $`n/2`$ cost $`O(1)`$ deterministically. With smaller midpoint, the new point exceeds $`n/2`$ and the same estimate applies, using $`O(l)`$ possible midpoints. Since $`J+J`$ has bounded multiplicity and $`r_{J,S}(n)=o(l)`$, we obtain almost surely
```math
 r_P(n)+r_{P,S}(n)=o(\log n)
 \quad(n\notin\{m_i\}).
```
Fix a realization satisfying these bounds.
## 4. The deletions

Apply Sections 3–4 of Prescribed. All required target exclusions are preserved. At large $`m_i`$ no pair from $`P+S`$ occurs by (3) and the midpoint tests, and $`P+P`$ supplies just the planned pairs. A complement at $`m_i`$ of an earlier extra from $`T_k`$ cannot lie in $`P`$ by the exclusion around $`m_i-m_k`$, exactly as there. Delete the larger endpoint of each original $`S`$ pair at $`m_i`$, including the midpoint for a diagonal, and delete from $`S`$ the complements of earlier extras. These deletions still number only $`O(\log m_i)`$ since none comes from the large block $`P_i`$. At reserved steps insert the one complement in $`T_i`$ using the rank schedule of Prescribed.

Thus the exceptional counts hold permanently. At a nonexceptional target the contribution involving $`P`$ but no extra is now $`o(\log n)`$ by Section 3. All extras together still cost $`O(\sqrt{\log n})`$, and the deletion loss is $`o(\log n)`$ by Overlap as in Section 4 of Prescribed. The logarithmic equivalent, asymptotic coverage and the minimality assertion follow.

The result concerns specially constructed bases and leaves the general unboundedness question open. Please credit the source papers, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/SPIKES.md
