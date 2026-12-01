# Moving congruence obstructions

Fix a compact interval $[A,B]$ with $1<A<B$. Write $u_k(C)=\lfloor C^k\rfloor$. Suppose that for arbitrarily large cutoffs $K$, all but $o(K)$ of the terms with indices from 1 through $K$ occupy a single residue class modulo an integer $W>B+1$. Both the class and the modulus may depend on $K$ and $C$.

**Proposition.** The set of such bases in $[A,B]$ has Hausdorff dimension zero. No restriction on the growth or prime factors of the moduli is needed.

**Cylinder estimate.** Take a fixed index $k_0$ large enough that $u_{k+1}>u_k$ throughout the interval for every $k\ge k_0$. If $u_k=m$, then $C^{k+1}$ lies between $m^{1+1/k}$ and $(m+1)^{1+1/k}$. The length of this interval is at most

```math
(1+1/k)(B^k+1)^{1/k}=B+o(1).
```

Write $W_0$ for the smallest integer strictly greater than $B+1$. Increase $k_0$ until the length is strictly less than $W_0-1$. The possible next floors are consecutive integers of span strictly less than $W_0$, since the difference of two floors is at most the ceiling of the interval length. Thus at most $D=W_0$ integer choices occur at one step, and at most one per residue class modulo any $W\ge W_0$. There are only a bounded number of possible starting values $u_{k_0}$.

**Counting paths.** Fix the exceptional index set of size at most $\epsilon K$ for $0<\epsilon<1/2$. Expose the integer parts in order. At exceptional positions, and at the first two nonexceptional positions after $k_0$, allow all $D$ continuations. Call the floors at those two nonexceptional positions $v$ and $w$ in increasing order. Every admissible modulus divides the nonzero integer $w-v$ and the prescribed residue is $v$ modulo it. For each candidate divisor, the remaining nonexceptional positions have at most one continuation. The divisor choice can be made as soon as $w$ is exposed. The bound

```math
\max_{1\le m\le B^K}\tau(m)=\exp(o(K))
```

follows from the elementary divisor bound: for any $\eta>0$, the factors $e+1$ in the divisor product for $m$ are at most $p^{\eta e}$ for all sufficiently large primes, and for each of the finitely many remaining primes their quotient by $p^{\eta e}$ is bounded independently of $e$. Let $\eta$ tend to zero. This also handles arbitrarily large moduli without charging one branch for each integer up to $B^K$.

With $H(t)=-t\log t-(1-t)\log(1-t)$, summing over exceptional sets bounds the number of terminal paths by

```math
\exp\bigl(K[H(\epsilon)+\epsilon\log D+o(1)]\bigr).
```

For each final integer part, the mean value theorem bounds the diameter of its base interval in $[A,B]$ by $1/(K A^{K-1})$. Summation of the resulting geometric series over $K$ shows that the limsup set with at most $\epsilon K$ exceptions has dimension at most $(H(\epsilon)+\epsilon\log D)/\log A$. Letting $\epsilon$ decrease to zero proves the proposition.

**When this gives a counterexample.** Suppose in addition that $\varphi(W)/W$ tends to zero along the concentration subsequence. Then the lower density in Erdős #244 vanishes for this base. Indeed, set $X=\lfloor C^K\rfloor$ and write $s=o(K)$ for the number of exceptions. The first two nonexceptional positions past $k_0$ occur by $k_0+s+2$, so $W\le B^{k_0+s+2}=\exp(o(K))$. Contributions using an exceptional exponent, or exponent zero, occupy at most $(s+1)\pi(X)=o(X)$ integers. For a nonexceptional shift and a prime coprime to $W$, the represented integer lies in a translate of the reduced residue classes. These cover at most $X\varphi(W)/W+W=o(X)$ integers up to $X$. The remaining primes divide $W$ and contribute at most $K\log_2 W=o(X)$ sums. Exponents beyond $K$ cannot contribute for large $K$. This proves the density assertion.

The proposition restricts one sufficient counterexample mechanism from the [live discussion](https://www.erdosproblems.com/forum/thread/244). It does not imply the same dimension bound for the set of all counterexamples. Failure of the prime-sumset lower bound has not been shown to force concentration in one class. Several classes or a broad distribution of pairwise common prime factors could have a different effect.
