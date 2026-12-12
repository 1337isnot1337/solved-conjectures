# Erdős’s good coprime sieve sequence problem

**Question 1 is open.** [Erdős, pp. 177–178](https://renyi.hu/~p_erdos/1981-33.pdf#page=8) · [Problem 1101](https://www.erdosproblems.com/1101) · [Issue 1149](https://github.com/1337isnot1337/solved-conjectures/issues/1149)

Start with pairwise coprime integers $`1\lt u_1\lt u_2\lt\cdots`$ whose reciprocals sum to a finite number. Delete their multiples from the positive integers. The survivors have density $`D=\prod_i(1-1/u_i)`$. Write $G(x)$ for the largest gap starting below $x$ between consecutive survivors and $`t_x`$ for the longest prefix of the moduli with product at most $x$. Goodness means

```math
 \limsup_{x\to\infty}\frac{D G(x)}{t_x}\le1.
```

Can a good sequence satisfy $`u_i\le i^{O(1)}`$? A fixed tolerance and an exponent depending on that tolerance leave the question open.

## Results

* [Earlier positive results](PROOF.md). Every superpolynomial envelope admits a good sequence of primes. For every $C>90$ a prime sequence of order $`i^C`$ attains a normalized upper bound of $`1+90/C`$. This work builds on Peter Li's solution of the separate subexponential-growth question.
* [Random prime blocks](PERMUTATIONS.md). For each fixed $`C>7/4`$, choosing $m$ primes uniformly in $`[m^C,(2m)^C)`$ at each large dyadic $m$ almost surely gives a normalized limsup **strictly above one**. This survives arbitrary deletion of a small positive fraction per block. The earlier random construction has a [complete dichotomy](PERMUTATIONS.md#7-dichotomy-for-the-earlier-block-law) within its hypotheses.
* [Restriction on all polynomial candidates](PERMUTATIONS.md#8-a-necessary-condition-for-every-polynomial-candidate). The modular inverses from the Chinese remainder formula must concentrate after a common multiplication at every sufficiently large prefix, also after the stated replacements. This does not assume primality.

[Source comparison and proof audit](permutation-review.md) · [Exact finite tests](check_permutations.py) · [Original certificate check](scripts/cert_bound.py)

Written proofs by Cinna Davis with OpenAI Codex. Author checks only. No independent review, external refereeing or Lean verification.
