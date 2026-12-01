# A one-annulus merger of the whole frontier forces simultaneous primes

Let $E_k$ be the set of offsets where some edge from below first crosses $k^2$, and $U_k$ their distinct first-entry images at $(k+1)^2$ under $h(n)=n+\tau(n)$, expressed as offsets there. Li showed that arbitrarily large $k$ with $|U_k|=1$ would prove the full conjecture. For every such $k>5$, the three integers $k-2$, $k+2$ and $k^2-2$ must all be prime. More strongly, for every fixed $A>0$,

```math
 \#\{2\le k\le Y:|U_k|=1\}\ll_A Y/(\log Y)^A .
```

The estimate concerns collapse between two *consecutive* square frontiers. Coalescence of all starting pairs permits an arbitrary number of annuli before a merger. Mian and Siddique report one-annulus collapse only at 2, 3, 5 and 315 through level 5000. [Li, Corollary 5.10 and Proposition 6.1](https://arxiv.org/abs/2606.17926) · [Mian and Siddique, §6](https://arxiv.org/abs/2609.22298)

**Parity and small deficits.** The deficit 1 always supplies the positive odd offset $\tau(k^2-1)-1$ for $k\ge2$. If $E_k$ also contains a positive even offset, the two paths start strictly above $k^2$ in opposite parities and encounter no square before their first entry at or above $(k+1)^2$. Their entry points are distinct. Thus singleton $U_k$ requires

```math
 \tau(k^2-d)\le d\qquad(2\le d\le2k-2,\ d\text{ even}).
```

Indeed, each $k^2-d$ here lies strictly between consecutive squares, has an even divisor count, and would give a positive even offset if the inequality failed. At $d=2$ the inequality says $k^2-2$ is prime, forcing $k$ odd for $k>2$. At $d=4$, the two factors $k-2$ and $k+2$ are odd and coprime, and each exceeds 1 when $k>5$. Their divisor counts must both equal 2. In particular every such $k>5$ is divisible by 3. Li's discussion of the polynomial $k^2-2$ concerns obtaining a square landing specifically at deficit 2. Here primality is necessary for the entire one-annulus frontier to merge, regardless of the chosen landing.

**Quantitative rarity.** Fix an integer $r\ge1$ and consider $k$ large enough to use every deficit $4i^2$ with $1\le i\le r$. Since $k-2i$ and $k+2i$ both divide $k^2-4i^2$, each has at most $4i^2$ divisors. Hence the number of distinct prime factors of

```math
 F(k)=\prod_{i=1}^r(k-2i)(k+2i)
```

is at most a constant $C_r$ at every singleton level. For instance $C_r=8\sum_{i=1}^r i^2$ works by $\omega(n)\le\tau(n)$. For primes $p>4r$, exactly $2r$ residue classes modulo $p$ are roots of $F$.

Here are details of a sieve upper bound for this event. Average over $Y\lt k\le2Y$. Put $L=\log Y$, $\ell=\log L$ and $Z=Y^{1/\ell^2}$. Let $N$ count the prime divisors of $F(k)$ in $(4r,Z]$. Their single-prime probabilities in the residue-class model are $u_p=2r/p$, with total $\mu=2r\ell+O_r(\log\ell)$ by Mertens' estimate. For each fixed $H>0$,

```math
 \mathbb E 2^{-N}\le e^{-\mu/2}+O_{r,H}(L^{-H}).
```

For the upper bound truncate the binomial expansion of $(1-1/2)^N$ at an even $M$ of order $C\ell$ with $C$ sufficiently large depending on $r,H$. Bonferroni's inequalities justify the upper truncation. At degree $i$ the Chinese remainder theorem compares each joint event with the product of its local probabilities, with error $O((2r)^i/Y)$. There are at most $Z^i$ choices, so through $M$ the total errors are $Y^{-1+o(1)}$. In the independent model the excess of the even truncation over the actual expectation is at most $\mu^{M+1}/(M+1)!$, which is $O_{r,H}(L^{-H})$. The independent expectation is $\prod_p(1-u_p/2)\le e^{-\mu/2}$.

On the singleton event $N\le C_r$, giving an exceptional proportion at most $2^{C_r}\mathbb E 2^{-N}$. Take $r>A+1$ and $H>A+1$ to get $O_A(L^{-A})$. Summing dyadic intervals above $\sqrt Y$ and discarding the initial $O(\sqrt Y)$ levels gives the stated count. In particular the reciprocals of all singleton levels have a finite sum, by partial summation with $A=2$.

**Implication for the original problem.** A strategy that proves connectedness through infinitely many one-annulus singletons must also give infinitely many prime pairs four apart and infinitely many primes of the form $k^2-2$ at the same levels. The criterion using several successive annuli has no such implication from this argument.
