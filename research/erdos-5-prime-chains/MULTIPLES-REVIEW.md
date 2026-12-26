# Review of frequent prime gaps near prescribed multiples

OpenAI Codex and Cinna Davis, 26 December 2026

## What the estimate counts

The written proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/MULTIPLES.md> treats a finite list of prescribed dyadic intervals and positive integer dilations. With $`L_i=\log X_i`$, $`L=\min_i L_i`$ and $`N=R_s(4)`$, the count is at least

```math
 \frac{(1-\eta)W}{3-2^{4-N}}
```

distinct even base sizes in the union of the difference intervals of radius $`W`$. The centers start at zero, lie in $`[0,TL]`$ and are spaced by at least $`2W`$. The radius ranges from a sufficiently large constant to $`L`$. Each size passes every test. The lower bound for the number of occurrences of its multiple $`a_i g`$ in test $`i`$ is

```math
 c\left(\frac{a_i}{\varphi(a_i)}\right)^{k-1}
 \frac{X_i W^{k-2}}{L_i^k},\qquad 1\le a_i\le B L_i/L .
```

The dimension $`k`$ is absolute. For fixed $`s,B,T,C,\eta`$ the estimates are uniform over the admissible data, including arbitrarily large ratios of the logarithms. Each occurrence belongs to a string of at most $`k`$ consecutive primes of span at most $`a_i(\beta_N+W)`$ whose two exterior gaps exceed $`CL_i`$. Different tests may use different strings. A test with $`a_i=1`$ requires an occurrence of the base gap.

For four centers the count is $`(1-\eta)W/2`$. It counts each integer once over as many as six intervals, each of length $`2W`$. The coefficient multiplies the radius. It gives no prescribed share of any one interval. For equally spaced centers in the single identity test one gets a gap within a constant of one of $`d,2d,3d`$ for every real $`d`$ in the stated range. The proof gives no rule for selecting the multiplier in advance.

## Comparison with the earlier proofs

The earlier collection by OpenAI Codex and Cinna Davis is at <https://github.com/1337isnot1337/solved-conjectures/tree/8da69beb01cf2ab1b83c1eb71a0f91fdbc365908/research/erdos-5-prime-chains>.

* The chain argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/CHAINS.md> tunes the mean counts in several regions and suppresses unwanted primes. The four-location estimate at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FOUR.md> gives a positive proportion of starting primes for any fixed normalized tolerance. Taking the tolerance to be $`W/\log X`$ when $`W`$ is bounded would require control of the constants as the tolerance shrinks.
* The integer frequency proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FREQUENCIES.md> gives at least $`(1-\eta)T\log X/6`$ frequent sizes up to $`T\log X`$ for fixed $`T>0`$. Its family has normalized mass bounded below. Its counting lemma at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/SUPERSATURATION.md> treats one initial interval. The multiples argument controls short moving bands and allows the mass to tend to zero. The coefficients $`1/6`$ and $`1/2`$ have different denominators in these counts.
* The limiting-distribution proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/DENSITY.md> gives positivity of the density almost everywhere on an initial interval that can depend on the limit. The order theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/ORDERS.md> counts runs with specified relative sizes. The present argument concerns exact repeated sizes in each supplied block, with a power lower bound for the mass of the union in any limiting law.

### Earlier counts of repeated sizes

Hugejile Liang, *Near-diagonal sums and repeated gaps between consecutive primes*, Hexagon 2612.06347v1, <https://hexagonmath.org/api/v1/works/2612.06347>, already obtains the following two frequency estimates.

1. In the proof of Corollary 6, <https://hexagonmath.org/pdf/2612.06347#page=9> and <https://hexagonmath.org/pdf/2612.06347#page=10>, Liang finds $`\gg\log X`$ even steps in $`[c_0\log X,4\log X]`$, each with $`\gg X/(\log X)^2`$ consecutive prime pairs. The proof discards large gaps by their total length, small or heavily weighted steps by upper bounds, and steps with too few pairs. The parameter $`H`$ in Theorem 5 at <https://hexagonmath.org/pdf/2612.06347#page=8> bounds the separation of two bases in a representation of a sum. The radius $`W`$ here bounds the error in an individual gap size. Pruning the whole block supplies no initial count in a prescribed union of narrow bands.
2. Corollary 4 and its proof at <https://hexagonmath.org/pdf/2612.06347#page=5>, <https://hexagonmath.org/pdf/2612.06347#page=6> and <https://hexagonmath.org/pdf/2612.06347#page=7> obtain $`\gg X/(\log X)^{50}`$ repetitions for a pair of shifts chosen in a fixed admissible tuple of diameter 246. Liang uses a restricted marginal on the smaller simplex and the comparison $`A^2\ge2AB_i-B_i^2`$, then removes extra primes and selects a pair. D. H. J. Polymath gives the variational estimate in [Theorem 3.13(i)](https://arxiv.org/pdf/1407.4897#page=15). The admissible 50-tuple is displayed in [Figure 1](https://arxiv.org/pdf/1407.4897#page=74). In Section 10.1 Polymath derives the exact value $`H(50)=246`$ from work of [D. Clark and N. Jarvis](https://doi.org/10.1090/S0025-5718-01-01348-5). The present four-class argument uses an unspecified large absolute dimension and no 50-shift variational bound.

Adnan Ahmad's Theorem 3, <https://hexagonmath.org/pdf/2612.03963v1#page=2>, finds a recurrent gap with unbounded preceding gaps among $`2a,4a,\ldots,246a`$ and one among $`6a,12a,\ldots,510a`$ for every positive integer $`a`$. The recurrence conclusion allows the prime scale to be chosen later. The three choices here concern approximation to a real step at a prescribed scale. The integer tests multiply a selected base size exactly.

### Four points, admissible tuples and consecutive primes

William D. Banks, Tristan Freiberg and James Maynard developed the finite difference method for normalized limits, <https://arxiv.org/abs/1404.5094>. Jori Merikoski's Theorem 1 at <https://arxiv.org/pdf/1811.03008v3#page=2> gives a difference from any four locations as an ordinary normalized limit point. Thus the qualitative choice among three multiples for limits already follows by taking equally spaced locations. His Proposition 18 at <https://arxiv.org/pdf/1811.03008v3#page=22> gives a translate hitting two classes under a smoothness condition on differences and a progression condition. The translate estimate here counts distinct successful shifts of arbitrary admissible tuples of logarithmic span and excludes unwanted primes throughout the surrounding interval.

Weitao Huang, Renzhen Wang, Yichen Wu and Deyu Meng report a half-density conclusion from four-point hitting in Table 1 and the discussion at <https://arxiv.org/pdf/2611.37608v1#page=11> and <https://arxiv.org/pdf/2611.37608v1#page=12>. They measure the fraction of each sufficiently long real interval occupied by a measurable set. The integer count in Section 1 of the multiples proof measures the number of qualifying sizes across several moving bands at the current prime scale.

Huixi Li and Chaohang Ma prove lower Banach density at least $`1/6`$ for the set of integer gaps recurring infinitely often, Theorem 1.3 at <https://arxiv.org/pdf/2612.31565#page=3>. Their Lemma 7.1 at <https://arxiv.org/pdf/2612.31565#page=12> and <https://arxiv.org/pdf/2612.31565#page=13> supplies the two residue classes modulo 6, conditional Jensen argument and selection within classes modulo a primorial. Their proof uses successive long intervals and fixes the tuple diameter before choosing the prime scale. Their congruence argument credits Banks, Freiberg and Caroline L. Turnage-Butterbaugh, <https://arxiv.org/pdf/1311.7003#page=1>, and Hao Pan, as used by Merikoski. Here the permissible differences lie in specified bands of a common radius. The range of the offsets and the choice of which of the first four centers to insert next control the count.

### Sieve inputs and neighboring gaps

The method builds on the Maynard–Tao sieve and Polymath's work at <https://arxiv.org/abs/1407.4897>. OpenAI, *Positive lower density of large prime gaps*, gives the suppression construction and the divisor estimates. Proposition 5.1, formulas (13)–(14), at <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=9> and <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=10> allows fixed equality patterns of divisor coordinates with a uniform additive error. Lemma 5.2 at <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf#page=11> gives the needed weighted form of Bombieri–Vinogradov below level $`1/2`$. The conditional singular-series calculation follows the truncation method of Gallagher and Lemma 5.4 of that paper.

The pair bound adapts J. R. Chen's inequality and the linear sieve in Merikoski, Sections 3 and 6. In introducing Lemma 13 at <https://arxiv.org/pdf/1811.03008v3#page=13>, Merikoski also credits J. Wu and C. B. Pan. Lemma 14 at <https://arxiv.org/pdf/1811.03008v3#page=14> supplies the linear sieve. The treatment of shared divisors is essential.

Ziyu Neroli, *The order of consecutive prime gaps*, Section 4, <https://doi.org/10.5281/zenodo.25158080>, averages over tuples. Ruqing Chen's correction to the chain argument is at <https://doi.org/10.5281/zenodo.24315678>. Yi Yu studies joint limit points under secant restrictions at <https://doi.org/10.5281/zenodo.24706104>. Yuchen Ding, Huixi Li and Zihan Zhang, Theorem 1.4 at <https://arxiv.org/pdf/2612.11137#page=4>, count primes with both neighboring gaps large in each sufficiently large dyadic block. In the multiples result the exterior gaps surround the whole string. The counted crossing can have another nearby prime inside the string.

## Checks on the proof

**Finite count.** The proof uses three choices of residues on two orders of insertion. At an extreme the new interval has length at most the minimum old spacing. A forbidden size can eliminate at most one candidate across both allowed residues. At the interior insertion in choice C the proof charges the two directions separately. The open endpoints cover spacing exactly $`2W`$. The bound at stage four is $`f_4=2/3`$. Iterating $`f_j=(1+f_{j-1})/2`$ gives $`3f_N=3-2^{4-N}`$, accounting for the coefficient and the slack left for rounding. The argument establishes a lower bound with no optimality claim.

**Sampling and projection.** A color records the first failed test. The selected quadruple event includes all order and band conditions, which survive independent sampling even for overlapping intervals. One common translation preserves the count of possible offsets. Multiplication by $`a_i`$ is injective, and the primes dividing it give the factor $`(a_i/\varphi(a_i))^{k-1}`$. Counting offsets and base differences costs two factors of $`O(W)`$, independent of the scaled diameter. The lower bound concerns distinct translates before either loss.

**Uniform weights.** In the two-deletion expansion there are $`t=k-2+j`$ distinct divisor shifts for $`j`$ extra positions. The inverse mass $`\ell^k/\mathfrak S(A)`$ with $`\ell=\log X`$ multiplies $`O(\ell^j)`$ assignments, giving $`O(\ell^{t+2})`$. The density comparison is made before evaluating the main term, so summing the sieve errors costs $`O(\ell^4(\log\ell)^{O(1)}/\ell^8)+o(1)`$. The coefficient below four uses one marked prime. There is no asymptotic assumption for a prescribed prime pair.

**Sparse families.** In the second moment one entire tuple stays fixed while only the additional shifts range over the full interval. Absolute values are taken after the translate average. This bounds the second moment by a constant times the normalized family mass, sufficient even for a singleton. The dimension is fixed before the complement is tuned to the span. Every limit in the prime scale is then taken with fixed profiles.

## Status

OpenAI Codex developed the argument and checked its components in separate written reviews. The reviews use the cited analytic inputs and the earlier four-location calculation. They cover the single-tuple normalization, sparse overlap, finite count and transfer of multiplicities. A separate written AI review of the assembled manuscript checked the connections between these steps, including uniformity over unrelated logarithmic scales. There has been no formal verification or external peer review. The comparison describes the sources checked and makes no assertion of exhaustive priority.

Erdős gave the density question in <https://users.renyi.hu/~p_erdos/1955-12.pdf#page=4> and discussed the distinction from a distribution law in <https://users.renyi.hu/~p_erdos/1965-17.pdf#page=8>. The current formulation is <https://www.erdosproblems.com/5>. The estimates allow the other multiples to supply all the witnesses for a prescribed positive target. Erdős 5 remains open.
