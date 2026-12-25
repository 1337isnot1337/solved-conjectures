# When a sparse sequence is forced by the observed binary digits

[Erdős 120](https://www.erdosproblems.com/120) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/532) · [Earlier outline](https://github.com/1337isnot1337/solved-conjectures/blob/999f91f1b653cd8033602bfbbb104769d6bc9ad8/research/erdos-similarity/HANDOFF-687c9c5bbd-6.md)

Take $`D_i=2^i`$ and $`A=\{2^{-D_i}:i\ge1\}=\{1/4,1/16,1/256,\ldots\}`$. We give classes of sets that cannot witness the similarity conjecture for $`A`$. The question for unrestricted measurable sets remains open.

Write $`b_p(x)=\lfloor 2^p x\rfloor\bmod 2`$ for digit $`p\ge1`$. A measurable subset of $`[0,1)`$ **depends on** a set of positions if it agrees up to a Lebesgue null set with a Borel condition on those digits. For $`x\in E`$ and $`\rho>0`$ put

```math
S_E(x,\rho)=\{0\lt t\lt\rho:x+2^{-D_i}t\in E\text{ for every }i\ge1\}.
```

**Theorem.** There is a set $`P`$ of positions of density zero and a set $`B\supset P`$ of natural density one with the following properties.

1. For any positive-measure $`E`$ depending on $`B`$, almost every $`x\in E`$ has $`S_E(x,\rho)\ne\varnothing`$ for every $`\rho>0`$.
2. For any positive-measure $`E`$ depending on $`P`$, almost every $`x\in E`$ has, for all $`\rho,\epsilon>0`$,
   $`\mathcal H^{h_\epsilon}(S_E(x,\rho))=\infty`$ where $`h_\epsilon(s)=s(\log(1/s))^\epsilon`$ near zero.
3. There are sets $`E`$ depending on $`P`$, of measure arbitrarily close to one, for which **every** fixed real $`t\ne0`$ gives a null set of successful centers. Thus one cannot replace the gauge in part 2 by length or choose the scales from a fixed countable list.

The same construction proves parts 1 and 2 for just one observed position $`N_j+1`$ in each cluster, with the corresponding auxiliary positions in part 1. For part 3 we vary the last observed position slightly. The density-one set is prescribed. Even a zero-density set of omitted digits may contain a great deal of information.

## Choosing positions

Set $`N_j=D_{2j}=4^j`$. For $`2^n\le j\lt 2^{n+1}`$ let $`K_j`$ be the exponent of 2 in $`n`$ (set $`K_1=0`$). In cluster $`j`$ choose integers $`M`$ in $`[7N_j/8,N_j-K_j]`$, including the right endpoint. Call $`M+1`$ a pivot and let $`P`$ be the set of pivots. Order them by position. The last pivot of a cluster will be called its end.

For all sufficiently large $`j`$, choose $`\lfloor N_j/j^4\rfloor`$ pivots, requiring for distinct choices $`M,M'`$ in that cluster that

```math
|(M-D_i)-(M'-D_k)|\ge 32j
\qquad (1\le i,k\lt 2j).
```

Each choice rules out at most $`(64j+1)(2j)^2`$ other integers. Greedy selection starting at the end therefore works. In the finitely many initial clusters just use the end. The number of pivots through cluster $`j`$ is $`O(4^j/j^4)`$. In particular $`P`$ has density zero. The arguments also work with only the end in every cluster.

We now specify the additional positions $`F`$ for part 1. Exclude from the positive integers all positions within $`32l`$ of any of the following sites, including the site itself.

* $`M-D_i+D_k+1`$ for a pivot $`M+1`$ in cluster $`j`$, with $`1\le i\lt 2j`$, $`k\ge1`$, $`l=\max(j,\lceil k/2\rceil)`$.
* $`5N_r/4+D_k`$ for $`r,k\ge1`$, $`l=\max(r,\lceil k/2\rceil)`$.

Remove $`P`$ as well. Let $`F`$ be the remaining set and $`B=F\cup P`$. At level $`l`$ the sites lie between $`3N_l/8`$ and $`3N_l+1`$. There are $`O(4^l/l^2)`$ of them, by counting $`j=l`$ with $`k\le 2l`$, then $`\lceil k/2\rceil=l`$ with $`j\lt l`$, and then the second list. Thus we exclude $`O(4^l/l)`$ positions per level. Summing this geometric bound shows $`F`$ has density one.

## The center and the target words

For part 2 put $`F=\varnothing`$ throughout this proof. First use a Borel digit representative $`E_0`$ of $`E`$. Fix the entire $`F`$ word. Under Lebesgue measure the pivot word is an independent fair bit sequence, so the allowed words form a Borel section $`C`$ of the product probability space. For a center $`x`$ and a cluster $`m`$, keep the pivot prefix of $`x`$ strictly before the end of $`m`$. Let $`c_m(x)`$ be the probability that a fair suffix **after** that end gives a word in $`C`$ under both choices at the end itself.

If the conditional probability of $`C`$ just before the end is $`1-\delta`$, the intersection of the two sets of admissible suffixes has probability at least $`1-2\delta`$. By martingale convergence conditional on $`F`$ and by Fubini, $`c_m(x)\to1`$ for almost every $`x\in E_0`$.

Choose a large integer $`r`$, set $`K=5N_r/4`$ and use $`2^{-K}\le t\le2^{1-K}`$. Restrict Lebesgue measure to the good centers $`G_r\subset E_0`$ with the following properties.

* $`x\lt1-2^{1-K}`$ and $`c_m(x)\ge1/2`$ for every $`m\ge r`$.
* No shift by at most $`2^{1-K}`$ to the right changes any digit at a position $`\le N_r+1`$.
* For every $`p>N_r+1`$ the distance from $`2^{p-1}x`$ to $`\tfrac12\mathbb Z`$ is greater than $`p^{-3}`$.

Almost every $`x\in E_0`$ belongs to all sufficiently late $`G_r`$. For the second condition the excluded measure is at most $`2^{N_r+1}2^{1-K}`$, summable in $`r`$. For the third, the individual excluded measures are $`O(p^{-3})`$, summable in $`p`$. These are carry estimates, independent of the section $`C`$.

Call $`y_i=x+2^{-D_i}t`$ row $`i`$ and put $`m_i=\max(\lfloor i/2\rfloor,r)`$. The pivots strictly before the end of $`m_i`$ are unchanged in row $`i`$. If $`m_i=r`$, use the second condition. Otherwise $`D_i\ge N_{m_i}`$ and the latest pivot before the end is at most $`N_{m_i}-32m_i+1`$ if in that cluster, and at most $`N_{m_i-1}+1`$ otherwise. The third condition then suffices. We will leave the end of $`m_i`$ free. Independently for each row, given $`x`$, sample a target pivot suffix after this end from fair bits conditioned to be admissible under both choices. These samples can be made by independent rejection sampling. In particular their dependence on $`x`$ uses only $`F`$ and the indicated prefixes.

## Finite construction

Stop at cluster $`J>r`$. For $`j>r`$ the inequality $`i\lt 2j`$ is equivalent to $`j>m_i`$, so the assignments below cover precisely the requested bits. For every pivot $`M+1`$ in cluster $`r\lt j\le J`$ and every $`i\lt 2j`$ use the digit of $`t`$ at

```math
d+1=M-D_i+1.
```

These positions are distinct by the separation rule, the strict increase of the $`D_i`$, and the disjoint cluster ranges $`3N_j/8\le d\lt N_j`$. They all exceed $`K`$ since $`d\ge 3N_{r+1}/8=3N_r/2`$. Set the digit at $`K`$ to one, with earlier digits zero. In part 1 all undesignated digits are zero. In part 2 use independent fair bits at the other positions from $`K+1`$ through $`N_J+1`$, then zeros.

Assign the designated digits in **decreasing** order of position. Toggling digit $`d+1`$ changes $`2^M y_i`$ by exactly $`1/2`$, so precisely one choice attains the target bit. Every coarser assignment changes that phase by an integer. This gives every prescribed bit through cluster $`J`$.

In part 1 all rows keep the entire $`F`$ word. Indeed the possible nonzero digits of the increment occur only at the listed sites. At position $`p\in F`$ the sites strictly before $`p`$ give integers in phase $`2^{p-1}`$, and those after $`p`$ have total contribution less than $`p^{-3}`$ for large $`p`$. To see the latter bound, the first later site $`s`$ at level $`l`$ satisfies $`s-p>32l`$ and $`p\lt s\le3\cdot4^l+1`$. Sum the geometric tail starting at $`s`$. The early digits are covered by the second center condition.

## Absolute continuity of each row

Working only with the chosen digit representative would leave a problem. A point chosen by the construction could land in the null set where the representative differs from $`E`$. We give a uniform estimate before taking a limit.

Fix a row $`k`$ and replace the whole target suffix of each row $`i\le k`$ by an unconditioned fair suffix. The original law is dominated by $`2^k`$ times the replacement law, since its conditional density costs at most $`1/c_{m_i}(x)`$ per row. Under the replacement, the designated digits for those rows can instead be sampled as independent fair bits, independently of the center, the other rows' random seeds and the undesignated digits. Indeed, given these data, the descending algorithm maps their finite fair target list bijectively onto their finite digit list. At each such position the choice is a permutation of the two bits once all finer choices are known.

Freeze these new fair digits, the undesignated bits and the seeds for $`i>k`$. We claim $`x\mapsto y_k`$ is injective on $`G_r`$ wherever the samplers terminate. Suppose two outputs coincide. The two centers differ only by the difference of the two row increments. The only variable sites in those increments have the form

```math
s=M-D_i+D_k+1,\qquad k\lt i\lt 2j.
```

Consequently the $`F`$ words agree, since in part 1 both are the $`F`$ word of the common output. We check the pivot words as well. At pivot $`p=M'+1`$ of cluster $`j'`$ the sites $`s\lt p`$ are invisible modulo one in phase $`2^{p-1}`$. In the same cluster the site with $`M=M'`$ is strictly earlier. For $`M\ne M'`$ the separation rule gives $`|s-p|\ge32j'`$. Sites from earlier clusters are strictly earlier, and sites from later clusters are at least $`3N_{j'+1}/8+1`$. Hence the total possible phase difference modulo one from later sites is less than $`p^{-3}`$ for large $`j'`$, by the geometric series bound. For clusters through $`r`$, use the unchanged early digits. The center guards give identical pivot words.

The remaining target lists therefore agree. If the two digit assignments differ, take the largest differing position $`d+1=M-D_i+1`$. Equality of the outputs gives $`2^M(x-x')=2^{M-D_k}(t'-t)`$, an integer since $`M-D_k\ge d+1`$. But $`2^{M-D_i}(t-t')`$ is a half-integer modulo one. Row $`i`$ would have different bits at this pivot, contrary to the common target. This proves the claim.

For fixed seeds there are only finitely many possible translations. On each measurable piece where $`t`$ is fixed the map preserves length, and injectivity makes the images disjoint. Integrating over the seeds, the row marginal of the original finite law is bounded by $`2^k`$ times Lebesgue measure. We have used unnormalized Lebesgue measure on $`G_r`$ throughout.

## Passing to all rows

Take a weakly convergent subsequence of the joint finite measures of $`(x,t)`$ and the target lists, in the product of the compact real intervals and binary sequence spaces. The marginal of the center and all target lists is fixed. The bound for each row passes to the limit by testing continuous nonnegative functions. In particular, no row charges a dyadic boundary or the null change from $`E_0`$ to $`E`$. Each fixed digit equality holds eventually in the finite constructions and passes to the limit because its boundary is null. Countably many such equalities suffice. For a merely Lebesgue measurable $`E`$, remove a Borel null cover of the symmetric difference from $`E_0`$ when asserting membership. Each row thus belongs to $`E`$ almost surely.

Disintegration over the center gives copies for almost every $`x\in G_r`$. Taking all sufficiently large $`r`$ proves part 1.

## Size of the scale set

Use the fair undesignated digits of part 2. Fix $`L>K`$ and put $`b=2\lceil\log_4(8L/3)\rceil+2`$. Every designated position at most $`L`$ has cluster index at most $`b/2`$ and row index below $`b`$, since $`d\ge 3N_j/8`$. Replace the targets for rows through $`b`$ as before, now retaining the actual density bound. Given $`x`$, all the first $`L-K`$ digits after position $`K`$ are then independent fair bits for sufficiently large $`J`$. For any binary cylinder of that length the original conditional mass is at most

```math
2^{K-L}\prod_{i=1}^{b}c_{m_i}(x)^{-1}.
```

For precision about endpoints one can include all binary digits of $`t`$ in the compact product above, using the terminating expansion at finite stages. The evaluation map is continuous. The bound on cylinders passes to the limit by integration against continuous nonnegative functions of $`x`$, then holds conditionally for almost every $`x`$ for all cylinders at once.

For fixed $`r`$ and almost every such $`x`$, the product is $`\exp(o(b))=L^{o(1)}`$ by $`c_i(x)\to1`$. The conditional measure has no atoms. An interval of length between $`2^{-L-1}`$ and $`2^{-L}`$ meets at most three level-$`L`$ cylinders apart from endpoints, so its mass is $`o(h_\epsilon(2^{-L}))`$ for every $`\epsilon>0`$, uniformly in the interval. The measure gives full mass to successful scales in the indicated band. Summing this bound over arbitrarily fine covers proves infinite $`h_\epsilon`$ measure there. Taking $`r`$ arbitrarily large gives part 2.

## Why one scale cannot serve many centers

Here we construct the sets in part 3. Work modulo one when reading digits, which can only enlarge the set of successful centers. For a large integer $`n`$, take the $`m=2^n`$ indices $`m\le j\lt2m`$. The common offset of their ends is $`b=\nu_2(n)`$. Read just the $`m`$ end bits. Independently mark each of the $`2^m`$ binary words with probability $`1/m`$.

Write $`u=2^{-b}t`$ and initially require $`1/n\le |u|\le1/4`$. Use only the even rows $`2k`$ with $`m\le k\lt2m`$. In row $`2k`$ the bit of index $`j`$ reads the half-circle containing

```math
2^{N_j-b}x+2^{N_j-N_k}u\pmod 1.
```

For a uniform center, the bit of index $`k`$ changes with probability $`2|u|`$. For $`j\lt k`$ the probability of change is $`2^{1+N_j-N_k}|u|`$. Call a row useful if its own bit changes and no earlier bit in the block changes. The expected number of useful rows over centers is at least $`m|u|`$, since the sum of the earlier change probabilities in a row is at most $`|u|`$. The useful rows give distinct words by their first changed bit.

Let $`Q(u)`$ be the measure of centers giving at least one marked row. At a center with $`D`$ distinct row words, the probability of a hit over the marking is $`1-(1-1/m)^D\ge(1-e^{-1})D/m`$. Consequently $`\mathbb E Q(u)\ge c|u|`$ for $`c=1-e^{-1}`$. Each row word is uniform over centers, since it comes from a single translation of Lebesgue measure. Changing one mark thus changes $`Q(u)`$ by at most $`m2^{-m}`$. The bounded differences inequality gives

```math
\Pr\{Q(u)\lt c|u|-c/(4n)\}
\le\exp\left(-\frac{c^2 2^m}{8n^2m^2}\right).
```

Cover the circle in each of the $`m^2`$ phase coordinates $`2^{N_j-N_k}u`$ by a partition into arcs of length at most $`\delta=c/(100nm^2)`$. Keep one actual parameter from each occupied box. There are at most $`\lceil1/\delta\rceil^{m^2}`$ representatives. Two parameters in the same box change the value of $`Q`$ by at most $`2m^2\delta`$, since each bit disagrees on a set of centers of measure at most $`2\delta`$. Their absolute values differ by at most $`\delta`$ by a diagonal coordinate. The union bound therefore gives $`Q(u)\ge c|u|/2`$ throughout the specified range with probability tending to one. The expected fraction of marked words is $`1/m`$, so we can also require the fraction to be at most $`2/m`$.

For each sufficiently large $`n`$ fix such a marking. Delete the centers whose own end word is marked in any of these blocks. Starting sufficiently late makes the total measure loss arbitrarily small. The remaining Borel set $`E`$ depends on $`P`$.

Fix $`t\ne0`$. Choose a nonnegative integer $`b`$ with $`0\lt 2^{-b}|t|\le1/4`$. Infinitely many arbitrarily large $`n`$ have $`\nu_2(n)=b`$, so the estimate applies with the same nonzero $`u`$ in all sufficiently late such blocks. A successful center must miss every marked row there. The set of centers missing all marks in a given block is periodic with period $`2^{b-N_m}`$ and has density at most $`1-c|u|/2`$. These periods tend to zero. In any fixed interval the proportion of successful centers is therefore at most $`1-c|u|/2`$, by discarding at most two partial periods and taking a limit. Lebesgue differentiation proves the null assertion. Fubini now gives length zero for the successful scales at almost every center of $`E`$.

## Scope and sources

[Erdős's question 4.33.7, page 204](https://users.renyi.hu/~p_erdos/1974-27.pdf#page=8) allows all positive-measure sets. Here the observed positions are chosen in advance. For instance, a general measurable set may couple digits at a pivot with those at the sites omitted from $`B`$. The conditional independence and the recovery of the earlier words would then both need justification.

The [November note on the doubly exponential pattern](https://isitsolved.com/journal/2611.00203/erdos-120-for-the-doubly-exponential-pattern-restricted) gives an obstruction for certain summable periodic deletions with a bound on the number of arcs. The digit condition here allows arbitrary Borel decisions on the observed coordinates. It also allows null modifications. The pattern is the same as in that note. For comparison, [Kulkarni and Mora Cuéllar](https://arxiv.org/pdf/2611.15734#page=10) construct particular sets with small exceptional sets of dilations. Part 2 gives a lower bound at almost every center for every positive-measure set in the prescribed class.

OpenAI Codex developed this argument for Cinna Davis's collection from the [December 14 outline](https://github.com/1337isnot1337/solved-conjectures/blob/999f91f1b653cd8033602bfbbb104769d6bc9ad8/research/erdos-similarity/HANDOFF-687c9c5bbd-6.md). The common suffix under both choices of the end bit removes the need to predict carries at that bit. The finite injectivity estimate controls changes on null sets.

## Review and finite checks

On 25 December 2026 a separate Codex reviewer checked the conditioning, carry bounds, recovery of the center, weak limit, gauge and concentration arguments. The first review caught an off-by-one in the position of the leading digit. The reviewer checked the correction and the extension from the even rows to all rows. This is a written argument without Lean verification.

The [finite check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-similarity/check_digits.py) uses exact fractions. Running `python3 -I -B -O check_digits.py` in this directory checked 196,608 assigned bits for two clusters, including nonzero undesignated digits, and 60 inverse cases with a fixed output. Those checks illustrate the two finite bijections. The proof of the limiting assertions is above.
