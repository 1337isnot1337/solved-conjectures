# Unit distances in the plane

OpenAI Codex and Cinna Davis, 26 December 2026

The planar part of [Erdős 1085](https://www.erdosproblems.com/1085) asks how many pairs at unit distance can occur among $`n`$ points. The unrestricted growth rate remains open.

## How many primes occur in each direction?

Count a unit segment if its two coordinate differences are rational and the least common denominator has at most $`r`$ distinct prime divisors. Both the primes and their exponents can vary with the segment. For each fixed nonnegative integer $`r`$, the [paper on unit directions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-unit-distance-moments/DIRECTIONS.md) proves the sharp order $`\Theta_r(n(\log n)^r)`$. The constructions have rational vertices and every unit edge satisfies the limit on prime divisors.

For a fixed number field $`F\subset\mathbb R`$ of degree $`d`$ with $`k`$ conjugate pairs of nonreal embeddings, clearing both coordinates into $`\mathcal O_F`$ gives the logarithmic exponent $`dr+k`$. Counting conjugate pairs of prime ideals of $`F(i)`$ instead gives $`r+k`$. The order on $`\mathcal O_F^2`$ is therefore $`\Theta_F(n(\log n)^k)`$. The paper also treats polynomial height. It leaves unrestricted denominators in $`F^2`$ open.

The [review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-unit-distance-moments/DIRECTIONS-REVIEW.md) covers these results. The [earlier unit-distance papers and source record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-unit-distance-moments/SOURCES.md) concern separate counting arguments. The [existing catalogue entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-unit-distance-moments/README.md) records their verification status.
