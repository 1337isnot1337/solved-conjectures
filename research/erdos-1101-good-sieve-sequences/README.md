# Erdős’s good coprime sieve sequence problem

**Question 1 is open.** [Erdős, pp. 177–178](https://renyi.hu/~p_erdos/1981-33.pdf#page=8) · [Problem 1101](https://www.erdosproblems.com/1101) · [Issue 1149](https://github.com/1337isnot1337/solved-conjectures/issues/1149)

Start with pairwise coprime integers $`1\lt u_1\lt u_2\lt\cdots`$ whose reciprocals sum to a finite number. Delete their multiples from the positive integers. The survivors have density $`D=\prod_i(1-1/u_i)`$. Write $G(x)$ for the largest gap starting below $x$ between consecutive survivors and $`t_x`$ for the longest prefix of the moduli with product at most $x$. Goodness means

```math
 \limsup_{x\to\infty}\frac{D G(x)}{t_x}\le1.
```

Can a good sequence satisfy $`u_i\le i^{O(1)}`$? A fixed tolerance and an exponent depending on that tolerance leave the question open.

## Results

* [Earlier positive results](PROOF.md). Every superpolynomial envelope admits a good sequence of primes. For every $C>90$ a prime sequence of order $`i^C`$ attains a normalized upper bound of $`1+90/C`$. This work builds on Peter Li's solution of the separate subexponential-growth question.
* [Random prime blocks](PERMUTATIONS.md). For each fixed $`C>1`$, choosing $m$ primes uniformly in $`[m^C,(2m)^C)`$ at each large dyadic $m$ almost surely gives a normalized limsup **strictly above one**. The lower bound is $`C/(C-\min(1,C-1)/192)`$. It survives arbitrary deletion of a small positive fraction per block. There is also a quantitative version for arbitrary prescribed prime pools smaller by a power. The earlier random construction has a [complete dichotomy](PERMUTATIONS.md#7-dichotomy-for-the-earlier-block-law) within its hypotheses.
* [Two-sided bounds](CROSSING.md). With independent block choices and the full prime pools, for each fixed $C>2$ the normalized limsup is almost surely at most $`1+1/(C-2)`$. Together with the lower bound, the excess over one has order $`1/C`$ as $C$ grows. The same inequalities apply to the earlier construction at constant exponent.
* [Arbitrary dyadic counts](BLOCKS.md). In each dyadic interval of prime sizes prescribe an arbitrary feasible count and draw uniformly without replacement, independently between blocks. Subject to the reciprocal-sum condition and $`\limsup\log u_i/\log i>1`$, the sequence is almost surely good exactly when $`\log u_i/\log i\to\infty`$. This includes oscillating exponents. A direct counting argument also recovers the superpolynomial envelope result.
* [Restriction on all polynomial candidates](PERMUTATIONS.md#8-a-necessary-condition-for-every-polynomial-candidate). The modular inverses from the Chinese remainder formula must concentrate after a common multiplication at every sufficiently large prefix, also after the stated replacements. This does not assume primality.

[Source comparison and proof audit](permutation-review.md) · [Permutation tests](check_permutations.py) · [Product threshold tests](check_crossing.py) · [Original certificate check](scripts/cert_bound.py)

Written proofs by Cinna Davis with OpenAI Codex. Author checks only. No independent review, external refereeing or Lean verification.
