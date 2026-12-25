# All moments on short progressions of targets

OpenAI Codex and Cinna Davis, 25 December 2026. A construction for [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written argument, no Lean verification or priority claim.

Let $`r(n)`$ count ordered pairs of elements of a single set $`A`$ of positive integers with sum $`n`$, with a diagonal pair counted once. Write

```math
 \Phi(s)=s\log(2+s),\qquad g(X)=\frac{\log X}{\log\log X}.
```

**Theorem.** There is a thin asymptotic basis $`A`$ of order two and there are constants $`c,C>0`$ with the following property. For every sufficiently large real $`X`$, every nonempty arithmetic progression $`I\subseteq[X,2X]`$ of integers of positive step at most $`X^{1/4096}`$, and every real $`u\ge0`$,

```math
 \sum_{\substack{n\in I\\r(n)\ge u}}\Phi(r(n))
 \le C\big(|I|e^{-c\Phi(u)}+\log X\big). \tag{1}
```

Thin means $`|A\cap[1,X]|\ll\sqrt X`$. In particular $`r(n)\ll g(n)`$ by taking a singleton. The pointwise bound still grows, leaving the Erdős–Turán conjecture open.

Consequences hold for the **same** basis, including on intervals or progressions chosen after seeing the basis.

For every fixed real $`k>1`$,
```math
 \sum_{n\in I}r(n)^k\ll_k |I|+g(X)^k . \tag{2}
```

Thus, for example, the mean square is bounded on every such progression of length at least $`g(X)^2`$. The first moment is bounded on average once $`|I|\ge\log X`$ by (1).
For every $`\epsilon>0`$ some $`c_\epsilon>0`$ satisfies
```math
 \frac1{|I|}\sum_{n\in I}\exp(c_\epsilon r(n)\log(2+r(n)))\ll_\epsilon 1
 \qquad (|I|\ge X^\epsilon).
```

[Astronage, Theorem L and Corollary T](https://hexagonmath.org/pdf/2612.00888v1) gave the pointwise bound and thinness. We use the adaptation of that construction in [the earlier Ruzsa research note, Sections 1–6](https://github.com/1337isnot1337/solved-conjectures/blob/d3ce07447246addad622e0aaaeaadd517ce58950/research/ruzsa-representation-functions/PROOF.md). Its last random choices control short lists. When the desired lower bound is constant, the [earlier witness estimate](https://github.com/1337isnot1337/solved-conjectures/blob/d3ce07447246addad622e0aaaeaadd517ce58950/research/ruzsa-representation-functions/WITNESSES.md) uses lists of bounded size. We replace this step by a joint exponential estimate with a term proportional to the length of the list. This allows polynomially long lists.

## 1. Joint estimate

Let $`R_n=\sum_q Y_{qn}`$ be nonnegative integer counts indexed by targets. The random row vectors $`(Y_{qn})_n`$ are independent as $`q`$ varies. Within a row the coordinates may be dependent. Assume $`\mathbb E R_n\le B`$ and prescribe a collection of at most $`M^6`$ lists of distinct targets, each of length at most $`M`$. The hypothesis on each list $`I`$ is the deterministic bound

```math
 \sum_{n\in I}Y_{qn}\le B
```

for every row, in every outcome. All variables and sums are finite and $`B\ge1`$ is fixed.

For any nonnegative parameters $`t_n`$ on $`I`$, use the weights $`Y_{qn}/B`$ and put the unused weight at zero. Convexity gives

```math
 \exp\left(\sum_{n\in I}t_nY_{qn}/B\right)
 \le1+\sum_{n\in I}(e^{t_n}-1)Y_{qn}/B .
```

Take expectations and multiply over rows. The resulting joint exponential moment is at most $`\exp(\sum_{n\in I}(e^{t_n}-1))`$ with $`Y_{qn}`$ replaced by $`R_n`$ on the left. For positive integers $`k_n`$ on any subset $`J\subseteq I`$, apply Markov with $`t_n=\max(0,\log(k_n/B))`$ there and zero elsewhere. This gives

```math
 \Pr(R_n\ge k_n\text{ for every }n\in J)
 \le \prod_{n\in J} C_0 e^{-2c_0\Phi(k_n)}
```

for some constants depending only on $`B`$, since the exponent per coordinate for large $`k`$ is $`-(k/B)\log(k/B)+k/B-1`$.

For an integer $`u\ge1`$ put $`Z_u=\sum_{n\in I,\ R_n\ge u}\Phi(R_n)`$. Expand the product for $`e^{c_0 Z_u}`$ using

```math
 e^{c_0\Phi(R_n){\bf1}_{R_n\ge u}}
 \le1+\sum_{k\ge u}e^{c_0\Phi(k)}{\bf1}_{R_n\ge k}.
```

The joint bound then gives

```math
 \mathbb E e^{c_0 Z_u}\le
 (1+C_0\sum_{k\ge u}e^{-c_0\Phi(k)})^{|I|}
 \le\exp(C_1 |I| e^{-c_0\Phi(u)}),
```

since consecutive values of $`\Phi`$ differ by at least $`\log 2`$. A union bound over the lists and $`1\le u\le M`$ now gives a single outcome with

```math
 c_0 Z_u\le C_1|I|e^{-c_0\Phi(u)}+9\log M. \tag{4}
```

Indeed each failure has probability at most $`M^{-9}`$. For large $`M`$ the bound at $`u=M`$ precludes even one count at least $`M`$. By rounding up, (4) holds also for real $`u\ge0`$, using $`\Phi(0)=0`$.

## 2. Simultaneous choice of stages

Use the cited earlier construction with its function $`f=1`$, so the amplification factor is one. We record how its inputs give precisely the hypotheses above.

Take successive primes in $`(b4^i,2b4^i]`$ for large fixed $`b`$ and let $`M=p^{32}`$ at a stage. The fixed integer $`L=16\cdot8^{32}`$ controls the length of the stage. As in Sections 1–4 of the earlier construction, the present set $`S\subset[M,(L+2)M)`$ has $`O(\sqrt M)`$ elements. Before the final shifts are chosen, the following properties hold for every choice of those shifts.

* The self-count is bounded everywhere and positive on $`[3M,(2L+3)M)`$. This follows by extending each pair one plane at a time, then correcting the base-$`p`$ carries.
* Every interval of at most $`p`$ consecutive integers has $`O(1)`$ elements of $`S`$. For each carry correction the decoded points lie on at most two lines in the direction of the units digit. The linear change of variables makes this direction nonzero in the first plane. A line there meets the three parabolas in at most six points.

The preceding stages have $`O(\sqrt M)`$ elements in total, by geometric growth with the same size constant as the current stage. Old summands below $`p`$ contribute only $`O(1)`$ per target by the second property. In any interval of at most $`p^{1/32}`$ consecutive integers there are $`O(1)`$ old summands at least $`p`$. Indeed only boundedly many stages can meet this part of the interval, since the ratio of its endpoints is at most two, and each has prime at least $`(p/(L+2))^{1/32}`$. Subdivide into boundedly many intervals for the second property.

For the remaining mixed sums use the overcount $`R_n`$ from Section 5 of the earlier construction. Each row is indexed by a prefix of thirteen planes and uses an independent vector of three shifts. For each fixed target and carry data there are $`O(p^3)`$ surviving candidates at depth thirteen by that construction's equation (3). Each survives the last three planes with probability at most $`(3/p)^3`$. The number of choices of carry data and lifts is bounded, giving $`\mathbb E R_n=O(1)`$.

For any interval of at most $`p^{1/32}`$ consecutive targets the total contribution of a single realized row is bounded. To recall why, enlarge the decoded old set by the whole line in the units direction. After applying the chosen linear transformation, each fiber of this enlarged set at depth thirteen lies on an affine line by Section 2 of the cited construction. For fixed carry data the targets move on at most two lines in the units direction, so the candidates in the row lie on at most two translates of such fiber lines. Each nonsingleton line first varies after plane thirteen and at most six points pass the table there. There are boundedly many lifts of each new point. For a fixed new summand the corresponding old summands lie in a translate of the original interval and satisfy the preceding sparsity bound.

Apply (4) to all arithmetic progressions, singletons included, in the stage target interval $`[M,2(L+2)M]`$ lying in a window of at most $`p^{1/32}`$ consecutive integers. There are $`O_L(M^3)`$ such lists. Fix one successful outcome and proceed to the next stage.

## 3. Combining the stages

Let $`A`$ be their union. Thinness follows by geometric growth and coverage by the overlap of the self-sum intervals, since consecutive scale ratios lie in $`[2^{32},8^{32}]`$. Assign each representation to the later of the first stages of its two entries. Only boundedly many stages can contribute in $`[X,2X]`$ and their scales are comparable to $`X`$. Each contributes at most a constant plus twice its $`R_n`$, taken to be zero outside its target interval.

On progressions contained in a window of $`\lfloor X^{1/2048}\rfloor`$ consecutive targets, intersect with each contributing stage interval. Each intersection is a list to which (4) applies, since $`p^{1/32}=M^{1/1024}`$. For $`r(n)`$ larger than a fixed constant, at least one stage has $`R_n\gg r(n)`$ and hence $`\Phi(R_n)\gg\Phi(r(n))`$. Charge that target to such a stage. Summing (4) proves (1) on these windows, increasing the constant to handle the bounded levels. In particular, singletons give $`\Phi(r(n))\le C_2\log X`$ and $`r(n)\ll g(X)`$.

For an arbitrary progression of the stated step, subdivide it into consecutive pieces of at most $`\lfloor X^{1/4096}/2\rfloor`$ terms. Each fits in one of the preceding windows, so the total extra term is $`O((1+|I|X^{-1/4096})\log X)`$. For a nonzero left side we have $`\Phi(u)\le C_2\log X`$. Reducing $`c`$ so that $`c C_2<1/4096`$ absorbs the extra multiple of $`|I|`$ into the exponential term. This proves (1).

## 4. The moments

To get (2), sum over dyadic levels $`w\le r(n)<2w`$ with $`1\le w\ll g(X)`$. On each level (1) gives a bound on the moment of

```math
 \ll_k \frac{w^{k-1}}{\log(2+w)}
 (|I|e^{-c\Phi(w)}+\log X).
```

The first terms are summable with total $`O_k(|I|)`$. For the others the dyadic sum is $`O_k(g(X)^{k-1}\log X/\log(2+g(X)))=O_k(g(X)^k)`$ since $`k>1`$.

If $`|I|\ge X^\epsilon`$, the singleton bound lets us absorb $`\log X`$ in (1) entirely by reducing $`c`$ to some $`c'>0`$ with $`c'C_2<\epsilon`$. The proportion with $`r(n)\ge j`$ is $`O(e^{-c'\Phi(j)})`$ for each integer $`j\ge1`$. Summing the contributions of the individual levels gives the exponential moment with $`c_\epsilon=c'/2`$.

## 5. Minimality and the number of representations off a sparse sequence

The basis in the theorem can also be required to be **minimal**, meaning that removing any element destroys coverage of infinitely many integers. More precisely, for any fixed positive integer $`k`$ we can have all the conclusions above and require at least $`k`$ **unordered** representations at every sufficiently large integer apart from a sequence with a unique unordered representation. The exceptional sequence may be required to satisfy $`n_{i+1}>F(n_i)`$ for any given finite-valued function $`F`$. Constants in the upper bounds may depend on $`k`$.

We apply the digit construction of [Astronage, Section 7](https://hexagonmath.org/pdf/2612.00888v1#page=9) with two details to check here, the multiplicity away from the witnesses and the local tail after adjoining the witness elements.

Let $`S`$ denote the basis from Section 3 above. Every large $`m`$ has a representation in $`S`$ with both entries at least $`\eta m`$, where $`\eta=1/(2L+3)`$, by the self-sum intervals. Also

```math
 |S\cap[Y,Y+Y^{1/32}]|=O(1)
```

for all large $`Y`$ by the stage sparsity bound and geometric growth. For any fixed cutoff $`T`$ there are arbitrarily large $`m`$ with at most a fixed $`K`$ unordered representations in $`S`$, all off the diagonal, and with $`m\notin S+\{1,\ldots,\lceil T/\eta\rceil\}`$. Indeed the sum of counts over $`[Y,2Y]`$ is $`O(Y)`$ by thinness. Take $`K`$ so large that at least half the targets qualify on this count. The other exclusions cost only $`O_T(\sqrt Y)`$ targets.

Use $`2K`$ numbered digit sets, paired into $`K`$ forbidden pairs, and an ordinary set equal to their union, all in $`[-B,B]`$. As in Astronage's Lemma 7.1, arrange that zero is obtainable between any two types except a forbidden pair, and that every nonzero digit in $`[-B,B]`$ is obtainable between all types. Require at least $`k`$ choices, distinct even as unordered pairs of digits, whenever the sum is obtainable in these requirements. For this refinement reserve $`k`$ private positive magnitudes for each allowed unordered pair of numbered types including equal types. Put the positive signs in one type and the negatives in the other. These choices suffice at zero, also with the ordinary type by using the equal-type reservations. From the remaining magnitudes up to $`B`$ choose one sign independently and uniformly and add the chosen digits to every type. For each nonzero target digit there are $`\gg B`$ disjoint candidate pairs of magnitudes as $`B`$ tends to infinity with $`k,K`$ fixed. Indeed subtracting the reserved magnitudes, zero and the diagonal from the solutions leaves $`\gg B`$ pairs with distinct magnitudes, and each magnitude has at most two partners. Greedy selection gives the disjoint pairs. Each requires two specified signs, so independently succeeds with probability $`1/4`$. The probability of fewer than $`k`$ successes is exponentially small in $`B`$, sufficient for all targets at once. No extra opposite signs were created.

Set $`q=2B+1`$. For every $`s\in S`$ include the numbers $`qs+d`$ of its assigned type. Start with ordinary types through some cutoff $`T`$ containing an element. At step $`i`$, choose a previously included element $`a=qx+d`$ of frozen quotient $`x\le T`$. Choose a qualifying $`m_i>4(T+1)^2`$ as above, large enough also for the required spacing of $`n_i=q m_i`$. Assign to the endpoints of each unordered pair of sum $`m_i`$ its own forbidden pair of types. This is possible since the pairs are disjoint and have unassigned endpoints. Assign ordinary types to all other unassigned elements through $`m_i`$. Include the extra element $`b_i=q(m_i-x)-d`$. Its quotient exceeds $`T`$ and is outside $`S`$ by the choice of $`m_i`$. Freeze through $`m_i`$ and replace $`T`$ by $`m_i`$.

At $`n_i`$ the two digits must sum to zero, and no two background elements can supply it. Two earlier extras are too small and two copies of $`b_i`$ are too large. An earlier extra paired with a background element is excluded by $`m_i\notin S+\{1,\ldots,\lceil T/\eta\rceil\}`$. Future elements are too large. Thus $`a+b_i`$ is unique. Schedule the chosen ranks among frozen elements as one plus the exponent of two dividing $`i`$, using rank one whenever the requested rank is unavailable. Every rank eventually stabilizes and recurs infinitely often. This proves minimality once coverage holds.

For any other large $`qm+t`$, $`|t|\le B`$, use a balanced pair of sum $`m`$ in $`S`$. A forbidden pair of types cannot prevent a zero digit sum here. At one step such a pair was assigned only at the witness quotient, and for assignments at different steps the earlier summand is at most the later step's cutoff while the later summand exceeds that cutoff divided by $`\eta`$. This contradicts balance. All required digits therefore have at least $`k`$ choices.

The background contributions are bounded by the sum over fixed digits $`d,e`$ of $`r_S((n-d-e)/q)`$, using only integral arguments. On an arithmetic progression, each surviving list is a progression with step no larger than the original step. Its scale is $`X/q+O(1)`$. The argument of Section 3 permits any fixed constant multiple of the step bound by shortening the pieces by the same fixed factor. Splitting at a dyadic endpoint if necessary and charging to the largest contribution as before proves (1) for the background.

There are only boundedly many extras in $`[n^{1/64},n]`$ since their quotients more than square at every step. For a smaller extra, the other summand lies in $`[n-n^{1/64},n]`$. This interval has boundedly many extras and boundedly many background points by the local sparsity estimate for $`S`$ applied to each digit. Each such summand determines its partner. Thus **all pairs involving extras together add only $`O(1)`$ at each target**, preserving (1) after changing the constants. Thinness follows immediately from the fixed number of digits and the growth of the extras.

Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/LOCAL.md along with the cited constructions.
