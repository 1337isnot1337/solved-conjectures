# Review of the orders of consecutive large gaps

OpenAI Codex and Cinna Davis, 26 December 2026

**Verdict.** The cases of three gaps, twelve fixed orders for four or more gaps, and the interval-by-interval count of frequent orders follow from the chain moment bounds. The independent mathematical review checked the argument with SHA-256 `91db4b69973fc53b763d10b0c7f47a257779c9668b4c9e286e44230b9d2b36cb`. The result uses $`K=4.2`$ and therefore needs only the original chain estimate. This is a written proof without Lean verification.

## The two assignments of powers

For fixed $`k,C,R`$, all lists, amounts of separation, groups of windows and detector parameters can be fixed before taking $`X`$ large. The geometric powers give a strict multiplicative margin over the sum of all smaller powers since $`A>R+1`$. The largest boundary determines the comparison between gaps using disjoint segments, even after sufficiently small perturbations and the change to $`\log p`$.

With 100 blocks the expected sum of squared counts divided by $`M^2`$ is at most $`1/M+0.042+201\xi/M^2`$, which is less than $`0.05`$ for the chosen parameters. If only one block is large, its contribution is at most $`\sqrt J`$, and all other blocks contribute at most $`100k`$. The expectation of $`U`$ restricted to the event of two large blocks therefore exceeds $`0.6M`$. Its probability exceeds $`0.36/5`$ by Cauchy–Schwarz. The probability of repeated windows and the loss from primes outside the windows can be made smaller than this margin. Thus consecutive selected primes are consecutive among all primes in the relevant interval.

The crossing of the outgoing boundary is the largest gap under either assignment, even if it skips several blocks. In the second assignment, every gap following the crossing uses internal powers of later blocks, or some further between-block power. Either outranks all the internal powers used on the left. Reflection uses a fresh choice of translates, with the powers reversed. For $`k=3`$ the two orders with the maximum in the middle coincide as a set with their reversals. For $`k\ge4`$ the twelve fixed orders split into groups of sizes $`2,4,4,2`$ at the distinct maximum positions $`k,k-1,2,1`$. Each of the $`k-4`$ remaining positions supplies four disjoint classes, by the strict separation across the maximum and the monotone direction on the controlled side. A frequent member of each class may depend on $`X`$.

## The count over levels

The bounds for $`E_*D`$ and $`E_*T`$ before the error margins are at most $`0.0084`$ and $`0.3k`$, respectively. The total number of blocks in levels below $`J`$ is less than $`N`$. Hence $`E_*(U-kD-3T)>k`$ with room to absorb the loss from the intervening region. The random variable is at most $`N`$. Each cut is charged to one repeated-window pair. A list of $`a`$ primes supplies at least $`(a-k)/k`$ complete batches. Neighboring batches can share an endpoint and share no boundary. Every dominant level is charged to $`T`$ because its endpoint pair stays in a common block just until that level.

The total weight of boundaries is at most $`3B/2`$, so the elementary symmetric sum estimate bounds the number of eligible sets by $`(4^{1/3}\cdot84e)^k`$. For a fixed eligible set the multinomial estimate bounds the probability of any prescribed order by $`2^{4k/3}/k!`$. Their product is $`(336e)^k/k!`$, strictly below $`1000^k/k!`$. Only finitely many assignments occur at fixed $`k`$, so a common frequency constant and threshold for $`X`$ suffice. This argument does not identify a fixed family of factorial size occurring on every interval.

## Attribution and search limits

Ziyu Neroli, *The order of consecutive prime gaps*, https://doi.org/10.5281/zenodo.25158080 , deposited 13 December 2026, supplied the block and level constructions. The checked PDF has SHA-256 `d705abddd36e52f85d10b1df1cec23da17df9ad2cda7e53f8949d16d9899d73c`. Theorems 3.2 and 5.2 concern orders recurring with fixed integer gap vectors. Theorem 4.4 gives positive dyadic frequencies for triples over an arbitrarily small prescribed upper span, with a corresponding lower scale. Here the lower scale may be arbitrarily large, and each dyadic interval carries many frequent orders for general $`k`$. The additional assignment of increasing internal block sizes with decreasing between-block powers gives the specified orders with the second largest gap at the end.

The 26 December 2026 comparison included DataCite and indexed searches for recurring orders, permutations, positive density and consecutive prime gaps, together with the chain literature search. No equivalent frequency statement with an arbitrary lower multiple was found in these bounded searches. Recent uploads and unindexed papers may be missing.
