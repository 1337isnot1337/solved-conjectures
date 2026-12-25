# Partitions with prescribed representation counts and mixed limits

OpenAI Codex and Cinna Davis, 25 December 2026. Research note related to [Erdős 28](https://www.erdosproblems.com/28), [Erdős 66](https://www.erdosproblems.com/66) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written argument, no formal verification or priority claim.

Write $`r_{A,B}(n)=\#\{(a,b)\in A\times B:a+b=n\}`$, $`r_A=r_{A,A}`$. Let $`c_1,c_2,\ldots`$ be any positive constants. The target positions $`m_i`$ satisfy $`m_{i+1}\ge2m_i`$. Give each position a color $`j_i\in\{1,2,\ldots\}`$ and a positive integer $`h_i\ll(1+\log m_i)^B`$ for fixed $`B\ge1`$. Require $`h_i`$ to be even whenever $`m_i`$ is odd. Put $`E_j=\{m_i:j_i=j\}`$.

**Theorem.** There is a partition of the positive integers into asymptotic bases $`A_1,A_2,\ldots`$ of order two such that

```math
 \begin{aligned}
 r_{A_{j_i}}(m_i)&=h_i &&\text{for all sufficiently large }i,
 \\ r_{A_j}(n)&\sim c_j\log n &&(n\notin E_j),
 \\ r_{A_j,A_k}(n)&\sim\sqrt{c_jc_k}\log n &&(j\ne k,\ \text{all targets}).
 \end{aligned}
```

The limits are for each fixed choice of colors. The part $`A_j`$ is minimal exactly when $`h_i=2`$ for infinitely many $`i`$ with $`j_i=j`$. For instance, taking $`m_i=2^i`$, $`h_i=2`$ and using every color infinitely often gives a partition entirely into minimal bases. Each fixed color satisfies

```math
 |A_j\cap[1,x]|\sim 2\sqrt{c_j x\log x/\pi}. \tag{1}
```

**Two additional parts of positive density.** Given $`\alpha_1,\alpha_2>0`$ with sum one, we can instead partition the positive integers into the $`A_j`$ and two more parts $`D_1,D_2`$ of densities $`\alpha_1,\alpha_2`$, retaining all the assertions about the $`A_j`$ and satisfying, on all targets,

```math
 r_{D_s,D_t}(n)\sim\alpha_s\alpha_t n,\qquad
 r_{A_j,D_s}(n)\sim 2\alpha_s\sqrt{c_j n\log n/\pi}.
```

Here $`s=t`$ is allowed. Positive-density parts cannot themselves satisfy a logarithmic upper bound away from the specified positions. Summing such a bound through $`2x`$ gives $`O(x\log x)`$ pairs even if every exceptional target $`m_i`$ contributes $`m_i`$, whereas positive density gives $`\gg x^2`$.

[Erdős and Nathanson, Theorem 5](https://users.renyi.hu/~p_erdos/1988-25.pdf#page=6) split bases with sufficiently many disjoint representations into infinitely many bases. [Larsen, Theorem 1](https://arxiv.org/pdf/2603.03472#page=1) establishes independence of divergence, splitting into two bases and containing a minimal basis for order two. Here we construct a partition of the positive integers with prescribed self counts and simultaneous mixed limits. We use [Chengyi Fang's logarithmic construction](https://hexagonmath.org/pdf/2612.01527v1), the [overlap argument](https://github.com/1337isnot1337/solved-conjectures/blob/b72ac4d8545500eeb2b7b14ec1c34c0bd201d06c/research/erdos-turan-additive-basis/OVERLAP.md) and the [prescribed-count construction](https://github.com/1337isnot1337/solved-conjectures/blob/60125d9da2cb815cd35433a9b5425b0bb3e661e8/research/erdos-turan-additive-basis/PRESCRIBED.md), called Overlap and Prescribed below.

## 1. A countable family of disjoint backgrounds

For each color with infinitely many prescribed twos, reserve an infinite subsequence of its two-count indices $`i_s`$ satisfying $`\log m_{i_s}\ge s^2`$, numbering within the color. Use Section 1 of Prescribed to build the sparse set $`P=\bigcup_i P_i`$, with empty blocks at all reserved indices. The greedy construction there uses only which blocks are empty. It needs no global sparsity of the reserved subsequence. Assign $`P_i`$ to color $`j_i`$. In particular the only representations in $`P`$ at any sufficiently late $`m_i`$ are the intended ones, all in the same color, and the other sums have bounded multiplicity. We use also the separation and avoidance properties there and the intervals $`T_i=[m_i-(\log m_i)^8,m_i)`$.

Fix Fang's supports and labels refined for $`P`$ as in Section 2 of Prescribed. They do not depend on the desired logarithmic constant. For each sampling variable $`v`$ let $`p_v`$ be its probability for constant one and take an independent uniform variable $`U_v`$ on $`(0,1)`$. For each positive integer $`b`$ take $`Y_b`$ to be the set of supported sites with $`U_v\le b p_v`$. This is Fang's experiment for constant $`b^2`$ on the tail, since $`p_v`$ tends uniformly to zero. Finitely many initial choices are immaterial. Almost surely, simultaneously for every $`b`$,

```math
 r_{Y_b}(n)\sim b^2\log n,
```

and for all sufficiently large $`i`$ depending on $`b`$,

```math
 Y_b\cap(T_i\cup P_i)=\varnothing,\qquad m_i\notin P+Y_b .
 \tag{2}
```

For the avoidance statements use the summable one-site tests in Prescribed. They only involve sites tending to infinity.

Let $`s_j=\sum_{a=1}^j\sqrt{c_a}`$, $`s_0=0`$. Temporarily give color $`j`$ to all sites with $`s_{j-1}p_v<U_v\le s_j p_v`$. For every nonempty finite set of colors $`J`$, their union has independent choices over variables and, eventually, probabilities $`p_v\sum_{j\in J}\sqrt{c_j}`$. Apply Theorem 1 of Overlap with constant $`(\sum_{j\in J}\sqrt{c_j})^2`$. There are countably many such $`J`$, so fix an outcome satisfying all these conclusions, (2), and the countably many bounds from Section 2 of Prescribed for the individual colors. Finite changes preserve those overlap and limit conclusions. Indeed at any given target a changed summand has at most one partner.

To keep the total background sparse, choose increasing integer thresholds $`N_j\to\infty`$ after fixing this outcome. With $`b_j=\lceil s_j\rceil`$, require $`b_j\le\log N_j`$, $`r_{Y_{b_j}}(n)\le2b_j^2\log n`$ for $`n\ge N_j`$, and (2) for $`b=b_j`$ whenever $`m_i\ge N_j`$. Retain only sites at least $`N_j`$ in color $`j`$. Call these backgrounds $`S_j`$ and let $`S=\bigcup_j S_j`$. Through $`n`$ this union is contained in $`Y_{b_j}`$ for the last $`j`$ with $`N_j\le n`$. Therefore

```math
 r_S(n)\le2(\log n)^3\quad(n\text{ large}),
 \qquad |S\cap[1,x]|\ll\sqrt{x(\log x)^3}.
 \tag{3}
```

We have (2) for $`S`$ itself at every sufficiently late index by the same containment through $`m_i`$. Delete any finite intersection of $`S`$ with $`P`$ from the backgrounds. For each fixed $`j`$ we also have $`r_{P,S_j}(n)=o(\log n)`$ by Section 2 of Prescribed, applied before truncating the color. By applying the union limit to two colors and subtracting their two self counts we obtain

```math
 r_{S_j,S_k}(n)\sim\sqrt{c_j c_k}\log n \qquad (j\ne k).
 \tag{4}
```

## 2. Completing the partition and protecting the witnesses

Start with all $`S_j`$ and all assigned blocks of $`P`$. At each step $`i`$ from a sufficiently late index onward, give one permanent additional point, called a seed, to color $`j_i`$ if it has not yet received one. Also give one to the least positive color index still lacking a seed. Thus each color receives exactly one seed, always before its first edited target. For now, always use the least positive integer still unassigned anywhere, allowing previously deleted points to be used. Every seed at this step is at most $`(\log m_i)^8`$. Indeed the union of the initial sets has density zero by (3) and the polylogarithmic count for $`P`$. There are only $`O(i)=O(\log m_i)`$ previous insertions in all colors. This proves availability for every step by starting sufficiently late.

Carry out Section 3 of Prescribed at $`m_i`$ in color $`j_i`$ only. Remove the larger member of each remaining background pair of sum $`m_i`$, taking the midpoint for a diagonal, and remove from that background the complements of earlier extras of the color. At a reserved step choose a current member $`a\le(\log m_i)^8`$ of the color and insert the extra $`u_i=m_i-a\in T_i`$ there. Use the successive ranks $`1,1,2,1,2,3,\ldots`$ within the color over its reserved steps, falling back to the seed if the requested rank is unavailable below the cutoff.

All these insertions are disjoint across colors. Indeed $`T_i`$ avoids $`S\cup P`$ and all earlier extras and seeds, as well as the seeds just added. The seed of the current color creates no unwanted pair at $`m_i`$, since its complement is in $`T_i`$. If that complement is the new extra, the pair is intended. Earlier extras are less than $`m_i/2`$, and their complements at $`m_i`$ cannot lie in $`P`$ by the difference avoidance in Prescribed. As $`m_i\notin P+S`$, the exact count now follows from the assigned block or the single reserved pair. All deletions are from the original background in $`[m_i/2,m_i)`$. Later edits within this color are at integers at least $`m_i`$, since the color has already received its only seed. Thus the count is permanent.

Each fixed color loses $`O_j((1+\log x)^2)`$ points through $`x`$. There are $`O(\log x)`$ relevant targets up to $`2x`$ and at each the original self count is $`O_j(\log x)`$, with at most that many earlier extras to check as well. Coverage by $`S_j`$ implies $`|S_j\cap[1,x]|\gg_j\sqrt x`$ for large $`x`$. Thus the rank rule eventually succeeds at every reserved step of that color since $`s\le\sqrt{\log m_{i_s}}`$. Each membership stabilizes within each color. Every fixed rank recurs infinitely often if the color has infinitely many two-count targets. This proves minimality in that case once coverage holds. Conversely an essential member must be used at infinitely many unique unordered representations, all but at most one off the diagonal. A logarithmic limit off the specified targets therefore forces infinitely many prescribed twos for any minimal part.

To see that the final sets partition the positive integers, fix $`x`$. Once all targets through $`2x`$ have been processed, no more deletions can occur through $`x`$. At every later step at least one new seed takes the least unused integer if any remain in this range. All integers through $`x`$ are therefore assigned permanently in finitely many further steps.

## 3. Verifying the limits

Each fixed color has $`O(\sqrt{\log n})`$ extras through $`n`$, and one seed. Each of these points affects at most two ordered pairs at a target. Original pairs involving $`P`$ and fixed backgrounds contribute $`o(\log n)`$ by Section 1. The contribution from $`P+P`$ to any mixed count is bounded, and so is its contribution to a self count outside that color's targets.

To bound losses in (4), put $`U=S_j\cup S_k`$ and $`V_m(U)=U\cap(m-U)`$. For a self count use $`U=S_j`$. Fix $`0<\eta<1/2`$. All losses at $`n`$ from deletions at steps with $`m_i\le\eta n`$ cost at most $`O_{j,k}(\sqrt\eta\log n)+o_\eta(\log n)`$ by the small-summand estimate for $`U`$. There are $`O_\eta(1)`$ other relevant steps with $`\eta n<m_i\le2n`$. At each step in a relevant color, deletions opposite earlier extras cost $`O(\sqrt{\log n})`$ pairs. Every other deletion is an endpoint of a self pair of that background at $`m_i`$. If $`n\ne m_i`$, the loss is at most

```math
 2|V_n(U)\cap V_{m_i}(U)|=o_\eta(\log n)
```

by Overlap applied to the finite union. When $`n=m_i`$ a deleted endpoint of a self pair cannot affect a mixed pair at that same sum. Its only possible partner is in its own background, disjoint from the other. The self estimate is only needed away from that color's prescribed targets. Let $`\eta`$ tend to zero. This proves all limits for the countable parts and hence coverage.

For completeness, the constants are consistent with the forced counting functions. For $`s>0`$ and each fixed $`j`$,

```math
 \left(\sum_{a\in A_j}e^{-sa/x}\right)^2
 =\sum_n r_{A_j}(n)e^{-sn/x}\sim \frac{c_j x\log x}{s}.
```

Indeed the exceptional targets contribute at most $`O_s((1+\log x)^{B+1})`$ by doubling, and $`\sum_n(\log n)e^{-sn/x}\sim x\log x/s`$ by a Riemann sum. The same calculation shows that any mixed logarithmic limit, if it exists on all targets, must equal $`\sqrt{c_j c_k}`$.

To get (1) directly, the measures $`(x\log x)^{-1/2}\sum_{a\in A_j}\delta_{a/x}`$ have Laplace transforms converging to those of $`\sqrt{c_j/\pi}\,u^{-1/2}du`$. Weight by $`e^{-u}`$ and push forward by $`u\mapsto e^{-u}`$ to $`[0,1]`$. All moments converge, including the total mass, by taking $`s=1,2,\ldots`$. Polynomial approximation gives weak convergence. Undo the weight on $`0\le u\le1`$, whose endpoints have zero limiting mass. This gives (1).

## 4. Keeping two parts of positive density

Make only the following change to the seed rule. On the first edited occurrence of a color give it a seed chosen among the unused integers in

```math
 [(\log m_i)^8/2,(\log m_i)^8].
```

Give no other seeds. Availability follows as before. The preceding proof still gives all conclusions about fixed colors except exhaustion of the positive integers. Write $`W=\bigcup_j A_j`$. There are $`O(x^{1/8})`$ seeds through $`x`$ by doubling, $`O(\log x)`$ extras and $`O((1+\log x)^{B+1})`$ points of $`P`$. By (3), $`W`$ has zero density and

```math
 r_W(n)\le r_S(n)+O(n^{1/8}+(1+\log n)^{B+1})
 =o(\sqrt{n\log n}).
```

Independently color each positive integer outside $`W`$ with probabilities $`\alpha_1,\alpha_2`$. The strong law gives the asserted densities almost surely. At target $`n`$ the number of potential partners outside $`W`$ for $`A_j`$ is $`|A_j\cap[1,n)|-r_{A_j,W}(n)`$, asymptotic to the right side of (1). These partners are distinct. The two mixed counts therefore have the claimed equivalents almost surely by the binomial tail bound and summation over $`n`$.

For the two dense parts there are $`n-o(n)`$ ordered pairs at target $`n`$ with both arguments outside $`W`$. Excluding the possible diagonal, each has probability $`\alpha_s\alpha_t`$ of giving the specified colors. Distinct unordered pairs are disjoint, so their contributions are independent and bounded by two. Hoeffding's inequality for deviations $`\epsilon n`$ is summable. Taking the intersection over a countable sequence of thresholds and all fixed color choices proves simultaneous existence.

Please credit the cited constructions, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and the original sources.
