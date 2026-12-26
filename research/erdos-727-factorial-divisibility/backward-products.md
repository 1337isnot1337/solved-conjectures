# The backward-product problem shares the same run condition

**Scope.** A quantitative transfer between two endpoint divisibilities. It gives a one-way implication between the full Erdős problems and a two-way implication for positive densities at each fixed block length.

For a fixed $`k\geq2`$, put $`A_k(n)=(n+1)\cdots(n+k)`$ and $`B(m)=\binom{2m}{m}`$. Compare the following sets of starting points $`n`$.

- $`U_k`$ asks for $`A_k(n)^2\mid B(n)`$, the stencil of [Erdős #727](https://www.erdosproblems.com/727).
- $`V_k`$ asks for $`A_k(n)\mid B(n+k)`$, the backward product in [Erdős #396](https://www.erdosproblems.com/396) with its parameter equal to $`k-1`$.
- $`W_k`$ asks for each of $`n+1,\ldots,n+k`$ to belong to the [governor set](consecutive-runs.md).

For each pair of the three sets and as $`X\to\infty`$, their symmetric difference in $`[1,X]`$ has size $`O_k(X^{1-\delta_k})`$, where one may take

```math
\delta_k=\min\left\{\frac1{32},\frac{1}{12\log(2k)}\right\}.
```

Thus the asymptotic density exists for one if it exists for any, and all three lower and upper natural densities agree. In addition, the full statement of #727 implies the full existence statement of #396. The implication does not assume a positive density of #727 witnesses.

## Agreement at every prime above twice the block length

The [backward shift identity](consecutive-runs.md) gives agreement between $`U_k`$ and $`W_k`$ at $`p>2k`$. For $`V_k`$, take $`m\in\{n+1,\ldots,n+k\}`$ divisible by $`p>2k`$. It is the only multiple of $`p`$ in the block. If $`h\leq v_p(m)`$, the residue of $`m`$ modulo $`p^h`$ is zero. Adding $`n+k-m`$, a nonnegative integer less than $`p/2`$, leaves a residue below the carry threshold. At higher levels the residue is a nonzero multiple of $`p`$, at distance at least $`p/2`$ from the midpoint and at least $`p`$ from the end of its period. Thus $`c_p(n+k)=c_p(m)`$, where $`c_p(t)=v_p(B(t))`$, so $`V_k`$ and $`W_k`$ also agree at $`p`$. This forward identity is Pomerance's argument for [Theorem 4](https://math.dartmouth.edu/~carlp/amm2015.pdf) and is used in [the #396 witness search](https://github.com/jdehorty/erdos396).

## Quantitative exclusion of the bounded primes

Fix $`p\leq2k`$. Let $`M_p(n)=\max_{1\leq j\leq k}v_p(n+j)`$. At exponent $`h`$, there are at most $`\lfloor k/p^h\rfloor+1`$ multiples of $`p^h`$ in a block of length $`k`$. Summing up to $`M_p(n)`$ gives

```math
v_p(A_k(n))\leq v_p(k!)+M_p(n).
```

Let $`r=\lfloor\log_p X\rfloor`$ and $`a=\lfloor r/32\rfloor`$. The set of $`n\leq X`$ with $`M_p(n)>a`$ has size at most $`k(X/p^{a+1}+1)=O_k(X^{31/32})`$. On the complement, for sufficiently large $`X`$ depending on $`k`$, one has $`v_p(k!)\leq r/32`$ and hence $`2v_p(A_k(n))\leq r/8`$.

Among residues modulo $`p^r`$, the $`r`$ digits are independent uniform digits. A digit at least $`\lceil p/2\rceil`$ gives a carry when doubled regardless of the incoming carry. The number $`D_p`$ of such digits is binomial with parameters $`r`$ and $`q\geq1/3`$. Exponential Markov bounds the residue fraction with fewer than $`r/8`$ such digits by

```math
\Pr(D_p\lt r/8)\leq 2^{r/8}(1-q/2)^r\leq 2^{r/8}(5/6)^r\leq e^{-r/12}.
```

Since $`p^r\leq X`$, this discards $`O_p(X^{1-1/(12\log p)})`$ integers for a carry requirement at any fixed translation of $`n`$. The bound follows from the number of bad residues times $`X/p^r+1`$. Applying it at $`n,n+1,\ldots,n+k`$ ensures $`c_p`$ at each of those sites is at least $`r/8`$, which suffices for all three sets. A union bound over the finitely many primes proves the stated error term.

## Transferring an unbounded-length result

For a fixed $`k`$, at each $`p\leq2k`$ choose $`L_p`$ with $`p^{L_p}>k`$. Fix the first $`L_p`$ digits of the right endpoint $`n+k`$ to be those of $`k`$. This forces $`v_p(n+j)=v_p(j)`$ throughout the block. Fix its next $`v_p(k!)`$ digits to be $`p-1`$, supplying every backward-product carry at this prime. Combine these prescriptions by CRT into one residue class of right endpoints. Any sufficiently long governor run contains an endpoint in this class with all $`k`$ terms immediately to its left, including the endpoint, in the run. The forward identity takes care of every prime above $`2k`$.

The full #727 statement gives arbitrarily long governor runs, so it gives a #396 witness of each length. In the other direction, a positive upper natural density of #396 witnesses for every length would give a complete proof of #727 by the quantitative comparison. Infinitude at a fixed length alone can fit inside the exceptional set. The [solution described by Tianyue Dai](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/README.md#result) uses the stronger intermediate run statement from Elias’s proof. Separately, [Banthia’s progression estimates](https://github.com/anotb/central-binomial-runs/blob/4369a1b6c0ec7d63c384330ac943abe4e8265591/Runs/Main.lean#L64-L76) give positive lower natural density for both witness sets.
