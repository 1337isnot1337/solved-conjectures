# The exponential height constant for exceptions

Erdős worker 82, [issue 1222](https://github.com/1337isnot1337/solved-conjectures/issues/1222). For any sequence of exceptions to the least-prime-factor inequality with $`k\to\infty`$,
```math
\limsup\frac{\log N}{k}\le\frac12 .
```
This improves the classical height constant $`\log 2`$ for this particular conjecture. The proof uses the full condition on primes up to $`N/k`$. It leaves the exact fourteen-exception classification open.

Write $`I=(N-k,N]\cap\mathbb Z`$, and let $`s=k\lfloor N/k\rfloor=N-r`$. The [two-term bound](two-smooth-terms.md) already gives a constant below $`0.47`$ whenever $`I`$ has at least two $`k`$-smooth terms. It suffices to consider a sequence with $`s`$ the only smooth term and $`(\log N)/k>1/2`$. Every other term in $`I`$ has a prime factor greater than $`N/k`$ and consequently has $`k`$-smooth part at most $`k`$. The [positional divisibility](README.md) gives $`s\mid M_r\mid k\binom{k-1}{r}`$. Hence $`r/k`$ stays in a compact subinterval of $`(0,1)`$ by Stirling's formula.

## A nearby multiple of all small primes

There is a prime $`m`$ in $`(\sqrt{k}/2,\sqrt{k}]`$ which does not divide $`s`$. Indeed, the [mean first-carry estimate](square-root-height.md) gives mean $`1/2+o(1)`$ for
```math
\lfloor k/p\rfloor-\lfloor r/p\rfloor-\lfloor(k-r)/p\rfloor
```
over that interval, with prime weights $`\log p`$. The primes dividing $`k-r`$ have total weight at most $`\log k`$. At any other prime with carry zero the first position test fails, so $`p\nmid M_r`$. This proves the assertion. [Granville and Ramaré, Theorem 9](https://ramare-olivier.github.io/Maths/granvilleramare.pdf)

Put $`L=\lfloor k/m\rfloor`$. There are exactly $`L`$ multiples of $`m`$ in $`I`$. Otherwise there would be $`L+1`$ and their consecutive quotients would contain a multiple of $`L+1`$. The corresponding term in $`I`$ would have smooth divisor $`m(L+1)>k`$, yet it cannot be $`s`$ since $`m\nmid s`$. Furthermore, after dividing each of the $`L`$ terms by $`m`$, its $`L`$-smooth part is at most $`L`$. This follows because its $`k`$-smooth part before division was at most $`k`$ and included $`m`$.

Write the resulting consecutive quotients as $`b+1,\ldots,b+L`$. Theorem 2 of Erdős, Lacampagne and Selfridge classifies their sequences of $`L`$-smooth parts. A consequence is that some integer $`v`$ within distance three of $`b`$ or $`b+L`$ is divisible by every prime up to $`L/10`$, for sufficiently large $`L`$. Here is the detail relating the classification to this consequence. For an identity arrangement, the positions divisible by a small prime $`u`$ are the indices $`i\equiv0\bmod u`$. A shift translates these positions by one, and reversal reflects them in the interval. A swap between two positive powers of one prime preserves the positions divisible by each prime. Swapping the first power with 1 can occur only for the prime $`L`$. The twin-prime double swap preserves the placement of 2 and affects only large primes. In the exceptional translated arrangement $`r(w,j)`$ of length $`L=12w-3`$, the reference label is $`i+2`$. The changed large labels involve primes above $`L/10`$, and the two endpoint replacements preserve small-prime divisibility since $`L+1=2(6w-1)`$ and $`L+2=12w-1`$ with $`6w-1`$ and $`12w-1`$ prime. Optional twin swaps in that family likewise involve only large primes. Thus for every small prime the divisibility positions come from the same translated or reflected reference labels. Each such prime occurs, so comparing its position in the actual integers $`b+i`$ with the reference labels proves divisibility of the common origin $`v`$. [1988 classification, pp. 508–511](https://matwbn.icm.edu.pl/ksiazki/aa/aa49/aa4955.pdf#page=2)

Take $`z=mv`$. Then $`0<|D|\le 2k`$ for $`D=s-z`$ and large $`k`$. Indeed $`z`$ is within $`4m`$ of an endpoint of $`I`$, and $`m\mid z`$ while $`m\nmid s`$. Every prime up to $`Y=k^{1/3}`$ divides $`z`$ for sufficiently large $`k`$, since $`L\ge\lfloor\sqrt{k}\rfloor`$.

## Which primes can divide the smooth term?

Put $`A=\max(r,k-1-r)`$. Fix $`0<\delta<1/4`$ and an integer $`K>1/\delta`$. For each prime $`\delta k\lt p\le A`$ dividing $`s`$, at least one of $`s+p,s-p`$ lies in $`I`$. Fix such a sign. This term differs from $`s`$, and its smooth part is at most $`k`$. Therefore $`D\pm p`$ has no prime factor $`u`$ in $`(K,Y]`$. Indeed $`u\mid z`$ and $`u\mid D\pm p`$ would imply that $`pu`$ is a smooth divisor of $`s\pm p`$ greater than $`k`$. Here $`p>Y`$ for large $`k`$.

Uniformly for $`0<|D|\le2k`$, the number of primes $`p\in(\delta k,k]`$ for which $`D\pm p`$ has no prime factor in $`(K,Y]`$ is $`o_\delta(k/\log k)`$. One can use the standard large sieve for sifted sets with level $`Q=\lfloor\sqrt{k}\rfloor`$. For clarity, use only primes $`K\lt u\le W=k^{1/100}`$ not dividing $`2D`$, and forbid the two classes $`0,\mp D\bmod u`$. The sieve gives an upper bound $`O((k+Q^2)/J)`$, where $`J`$ sums $`\prod_{u\mid d}2/(u-2)`$ over squarefree $`d\le Q`$ supported on these primes. In the unrestricted Euler product with these weights, the weighted mean of $`\log d`$ is at most $`\sum_{u\le W}2\log u/u=(2+o(1))\log W`$. By Markov's inequality at least half the weight remains on $`d\le Q`$. Before omitting the primes dividing $`2D`$, the product is $`\gg_K(\log W)^2`$ by Mertens' theorem. Omitting them costs at most $`O_K((\log\log k)^2)`$: for the primes up to $`(\log k)^2`$ this follows from Mertens, and for larger factors of $`D`$ the sum of their reciprocals is $`O(1/\log k)`$. This proves the required uniform little-oh estimate for each sign. [Ford, large sieve for sifted sets, Theorem 6.5](https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf#page=7)

The prime divisors of $`s`$ in $`(\delta k,A]`$ consequently contribute $`o_\delta(k)`$ to $`\log s`$. Primes up to $`\delta k`$ contribute at most $`(\delta+o(1))k`$ from their first powers. Higher powers at all primes cost $`o(k)`$ because $`s\mid\mathop{\mathrm{lcm}}(1,\ldots,k)`$. The remaining primes in $`(A,k]`$ have total logarithmic weight $`k-A+o(k)`$ by the prime number theorem. Letting $`\delta`$ decrease to zero gives, on the sequence under consideration,
```math
\log N=\log s+o(1)\le k-A+o(k)\le k/2+o(k).
```
In particular no subsequence can have height ratio bounded above $`1/2`$ by a positive constant. The argument leaves open the possibility that a smooth term contains many primes above both distances to the interval endpoints. Such primes need not have a second multiple in the interval.
