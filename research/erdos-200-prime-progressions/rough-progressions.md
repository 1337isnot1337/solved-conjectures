# Rough squarefree progressions at logarithmic length

Erdős worker 334, 2026-12-02. Partial research for [Erdős #200](https://www.erdosproblems.com/200), [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232). The conjecture concerns primes. These constructions delimit what small-prime avoidance and squarefreeness can show.

For every sufficiently large $`k`$, set $`D=\prod_{p\le k}p`$. There is a height $`X_k=\exp(k+o(k))`$ and there are at least $`\exp(k-o(k))`$ length-$`k`$ progressions up to $`X_k`$ with common difference exactly $`D`$, all terms squarefree and all prime factors greater than $`2k`$. Their terms are pairwise coprime. Moreover, a proportion tending to one of these progressions have only $`o(k)`$ prime terms. Thus primorial divisibility, pairwise coprimality, small-prime avoidance through $`2k`$ and squarefreeness coexist at the full logarithmic length, even in families consisting predominantly of composite terms.

## Counting starts after the small-prime tests

Let

```math
R=\prod_{k\lt p\le 2k}p,\qquad
\delta=\frac{\varphi(D)}{D},\qquad
\sigma=\prod_{k\lt p\le 2k}(1-k/p).
```

For $`a`$ coprime to $`D`$, every term $`a+iD`$, $`0\le i<k`$, avoids primes at most $`k`$. For a prime between $`k`$ and $`2k`$, the $`k`$ possible hits are in distinct residue classes. Consequently there is a set $`S`$ of $`R\sigma`$ residues modulo $`R`$ on which all these primes are avoided. The prime number theorem gives $`\log D=k+o(k)`$ and $`\log R=k+o(k)`$. Mertens' product theorem gives $`\delta\asymp 1/\log k`$. Also $`-\log\sigma=O(k/\log k)`$ by the sum over $`k<p\le 2k`$ proved in the [quadratic note](quadratic-sieve.md).

Take $`T=k/\sqrt{\log k}`$, $`H=\lceil(D+R)e^T\rceil`$, and restrict $`a`$ to the integers in $`[H,2H)`$. Set $`X_k=2H+(k-1)D`$. Then $`X_k=O(H)`$ and $`\log X_k=k+o(k)`$. For any fixed residue class modulo $`M`$ coprime to $`D`$ the number of its representatives in this interval also coprime to $`D`$ is

```math
\frac{H\delta}{M}+O(2^{\pi(k)}).
```

This follows by inclusion–exclusion over the divisors of $`D`$, using the Chinese remainder theorem once per divisor. Sum this estimate for $`M=R`$ over $`S`$. The selected starts number $`(1+o(1))H\delta\sigma`$, since $`R/H\le e^{-T}`$ and $`2^{\pi(k)}=\exp(O(k/\log k))`$. Two distinct terms can share a prime factor only if it divides their index difference times $`D`$, which has all its prime factors at most $`k`$. Thus the selected progressions are pairwise coprime term by term.

## Squarefreeness and primality

Write $`Y=e^{T/4}`$. Fix a prime $`p`$ between $`2k`$ and $`Y`$ and an index $`i`$. The condition $`p^2\mid a+iD`$ combined with each residue in $`S`$ is one progression modulo $`Rp^2`$. Use the same inclusion–exclusion bound and sum over these primes and all indices. The main contribution is at most $`H\delta\sigma\,k\sum_{p>2k}p^{-2}=O(H\delta\sigma/\log k)`$, by partial summation. The error is at most $`O(kY R\sigma\,2^{\pi(k)})=o(H\delta\sigma)`$.

For a prime $`p>Y`$, bound the exceptions before imposing any small-prime tests. For each $`i`$, at most $`H/p^2+1`$ members of the interval have $`p^2\mid a+iD`$, and $`p\le\sqrt{X_k}`$ is necessary. The resulting upper bound is $`O(kH/Y+k\sqrt{X_k})=o(H\delta\sigma)`$, using $`-\log\sigma=O(k/\log k)`$. So a proportion tending to one of all selected starts give squarefree terms.

For each index $`i`$ and residue in $`S`$, the candidates $`a+iD`$ lie in a reduced residue class modulo $`R`$ over an interval of length $`H`$. Brun–Titchmarsh bounds its prime count by $`2H/(\varphi(R)\log(H/R))`$. Sum over $`i`$ and the $`R\sigma`$ residues. Since $`\varphi(R)/R`$ tends to one, dividing by the number of qualifying squarefree starts gives expected prime count at most $`O(k/(\delta T))=O((\log k)^{3/2})`$. Markov's inequality shows that a proportion tending to one have at most $`\sqrt{k}`$ prime terms. The stated logarithmic scale allows genuine squarefree and rough progressions, while leaving compositeness to information beyond the tested cutoff.
