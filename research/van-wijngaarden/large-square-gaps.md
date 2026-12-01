# A polynomial-size squared prime on a bounded-factor orbit

**Partial theorem.** For each $C\ge1$ there are constants $c_C,b_C>0$. Whenever $n$ is sufficiently large and $2\le y\le n^{c_C}$, within $b_C\log y$ iterations from $n$, including step zero, some term $v$ satisfies
```math
\Omega(v)>C\qquad\text{or}\qquad p^2\mid v\quad\text{for a prime }p>y.
```
In particular every individual orbit on which $\Omega$ is eventually bounded has infinitely many terms divisible by $p^2$ with $p>v^{a_C}$ for a fixed $a_C>0$ depending only on a bound for the tail. The [earlier estimate](orbit-factor-dichotomy.md) guaranteed a subpower threshold. The improvement follows by keeping track of all the small cofactors over the entire block of steps.

## All steps draw from the same bound on the small-prime part

Fix $z\ge2$, put $D=z^C$, $T=\lfloor\log_2 D\rfloor+1$, and suppose a term has at least $r$ distinct prime factors above $D^2$. Through the next $T$ steps suppose that $\Omega$ stays at most $C$, no prime above $z$ occurs twice in a term, and no term has more than $r$ primes above $z$. Under these assumptions there are initially exactly $r$ such primes and we may write the current integer as $s_t\prod_i q_{i,t}$ with $s_t$ supported on primes up to $z$. Every $s_t$ so obtained is at most $D$.

Whenever all $q_{i,t}>D$, the factor $q_{i,t}+1$ of the successor must contain a prime greater than $z$. Under the three assumptions this gives exactly one such prime $q_{i,t+1}$ from each parent and none from $\sigma(s_t)$. The new primes are distinct and have exponent one. Writing $q_{i,t}+1=a_{i,t}q_{i,t+1}$ gives $a_{i,t}\ge2$ and
```math
s_{t+1}=\sigma(s_t)\prod_i a_{i,t}\ge s_t\prod_i a_{i,t}.
```
As long as these transitions have been made, their product satisfies
```math
\prod_{j\lt t}\prod_i a_{i,j}\le s_t/s_0\le D.
```
Each descendant of an initial prime greater than $D^2$ is therefore still greater than $D$, by successive use of $q_{i,j+1}\ge q_{i,j}/a_{i,j}$. This proves inductively that all $T$ transitions can be made. But then $s_T\ge 2^T s_0>D$. The contradiction proves that one of the three assumptions must fail.

## Applying the bound to any given start

Set $z_i=y^{(2C)^i}$ for $0\le i\le C$. If $n>z_C^C$ and $\Omega(n)\le C$, it has a prime divisor greater than $z_C$. Apply the preceding result successively at $z_{C-1},\ldots,z_0$. At each stage, unless an event in the theorem has occurred, the number of distinct large primes increases by at least one. After $C$ stages this would exceed $C$. The total number of steps is at most
```math
\sum_{i=0}^{C-1}\big(1+C\log_2 z_i\big)\ll_C\log y .
```
One can take $c_C=1/(2C(2C)^C)$ to ensure the required strict inequality. To compare the prime with the actual term $v$, take $y=n^{c_C}$. On a tail with $\Omega\le C$, each single-step ratio is at most $2^C$ by the Euler product over prime divisors. Thus $v\le n^{B_C}$ for a constant $B_C$, and $p>n^{c_C}\ge v^{c_C/B_C}$. Applying this at unbounded starting heights on the tail proves the assertion.

The estimate leaves both alternatives possible for a prescribed orbit. [Full conjecture](README.md)
