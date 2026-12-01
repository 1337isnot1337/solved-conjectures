# Which prime powers must supply one another?

Let $`n>1`$ satisfy $`\sigma(n)=kn`$, with $`k`$ integral. Put $`a_p=v_p(n)`$ and draw the directed edge $`p\to q`$ between primes of $`n`$ if $`q\mid\sigma(p^{a_p})`$. The graph is the usual divisor-sum factor-chain graph. Factor-chain arguments for odd perfect numbers appear, for example, in [Brent and Cohen](https://maths-people.anu.edu.au/brent/pd/rpb100.pdf). A recent treatment of weighted edges for the odd perfect case is [Rodgers](https://www.academia.edu/161266256/Structural_Constraints_Valuation_Conservation_and_%CF%83_Graph_Obstructions_in_the_Odd_Perfect_Number_Problem).

## Multipliers of components

Partition the graph into strongly connected components and put them in a topological order, with edges pointing forward between components. Let $`M_j`$ be the product of the full prime powers in the first $`j`$ components and put $`K_j=\sigma(M_j)/M_j`$, starting with $`M_0=1`$.

**Proposition.** The numbers $`1=K_0\lt K_1\lt\cdots\lt K_s=k`$ are integers. Every edge between distinct components ends at a prime less than $`k`$. If $`b_j`$ is the reduced denominator of the abundancy of the $`j`$th component, then $`b_j\mid K_{j-1}`$, and the product of all $`b_j`$ divides $`\mathop{\mathrm{lcm}}(1,\ldots,k-1)`$.

Indeed, for every prime of $`M_j`$, all the factors contributing its valuation in $`\sigma(n)`$ come from inside the prefix. Thus $`M_j\mid\sigma(M_j)`$. Adding any component multiplies the abundancy by a rational number strictly greater than one. If a prime outside a prefix divides the divisor sum of a prime power inside it, the prime divides $`K_j`$. Taking the prefix ending at the source component proves the edge bound. Each reduced denominator $`b_j`$ divides $`K_{j-1}`$ by the integrality of $`K_j`$. The denominators are pairwise coprime since their prime supports belong to disjoint components, which proves the last assertion.

In particular, a prime that lies on no directed cycle is a singleton component. Its full prime power is its component's reduced denominator, so $`p^{a_p}\lt k`$. Such primes contribute at most $`\log\log k+O(1)`$ in reciprocal sum for large $`k`$.

There is also a bound on the *amount* supplied across components. For one component $`C`$, take the prefix immediately preceding it. All factors supplied to primes in $`C`$ by vertices outside $`C`$ come from that prefix. Their product, counted with multiplicity, divides the prefix multiplier and is thus strictly less than $`k`$. If $`2\mid n`$, in particular, at most $`\log_2(k-1)`$ odd primes outside the component containing 2 can have odd exponent. Each supplies a factor of 2 across the cut. This applies to exponents of any size.

## Passing through primes of exponent one

Let $`B`$ consist of 2 when present and all odd prime divisors with exponent at least two. Let $`S`$ consist of the other prime divisors. Each $`s\in S`$ has an incoming edge since $`n\mid\sigma(n)`$. For each such $`s`$ choose one incoming edge. If its parent $`r`$ also lies in $`S`$, then $`s\mid r+1`$ and $`s\le(r+1)/2\lt r`$. Following parents therefore leads to a vertex of $`B`$. Write $`S_p`$ for the primes whose chosen paths start at $`p\in B`$.

**Proposition.** Every odd $`p\in B`$ receives a factor $`p`$ from outside its block $`\{p\}\cup S_p`$, for every choice of parents. In particular a different vertex of $`B`$ has a directed path to $`p`$ whose internal vertices all belong to $`S`$.

To see this, set $`N_p=p^{a_p}\prod_{s\in S_p}s`$ and $`H_p=\sigma(N_p)/\prod_{s\in S_p}s`$. The denominator divides the numerator since every one of its distinct primes divides a divisor sum at its chosen parent in the block. All $`s\in S_p`$ are odd, so $`2^{|S_p|}\mid H_p`$. For an odd $`p`$ and nonempty $`S_p`$ this gives

```math
p^{v_p(H_p)}\le\frac{H_p}{2^{|S_p|}}
=\sigma(p^{a_p})\prod_{s\in S_p}\frac{s+1}{2s}
\le\frac23\sigma(p^{a_p})\lt p^{a_p}.
```

The strict inequality follows from $`\sigma(p^{a_p})/p^{a_p}\lt p/(p-1)\le3/2`$. If $`S_p`$ is empty, $`v_p(H_p)=0`$ directly. Therefore the block alone supplies fewer than the $`a_p`$ copies required. An external supplier belongs to another block and its path from that block's root proves the assertion. In particular an odd multiply perfect number greater than one would require at least two distinct primes of exponent at least two. The argument does not assume the number is perfect or that its multiplier is odd.

## Exact archive check

In the December 31, 2022 archive, all 5,880 entries of multiplier at least three give strongly connected graphs. The counts at multipliers three through eleven were 6, 36, 65, 245, 516, 1136, 2164, 1710 and 2. The [checker](check-factor-chains.py) recomputes each divisor-sum identity using exact integer arithmetic and tests reachability in both directions, using the prime factorizations supplied by the archive. It does not independently certify the input primes. Run it with `python check-factor-chains.py /path/to/mpn.gz`. The compressed file has SHA-256 `acd1e1e65ff070ef74c5a4ca1ee261c00eb9dc90e614ff1f25943f6e5a47bc4f`. [Flammenkamp's archive description](https://wwwhomes.uni-bielefeld.de/achim/mpn.html) · [Table](https://wwwhomes.uni-bielefeld.de/achim/mpn.gz)

The component multiplier bounds apply to every multiply perfect number. When the graph is strongly connected there is just one component, so those bounds alone give no saving on $`k`$. The [prime-perfect construction](prime-perfect-construction.md) tests how much can follow from knowing all the edges without their valuations.
