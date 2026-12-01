# Repeated two-prime extensions of an entire solution

If a primary pseudoperfect number $n$ is extended by two primes $q,r$, the exact equation is $(q-n)(r-n)=n^2+1$. Conversely any such pair of primes above $n$ gives a new solution $nqr$. The two gaps are positive and unequal since $n^2+1$ lies between consecutive squares. This is Sondow and MacMillan's Proposition 1(ii). Wang's §13 uses the criterion to rule out any two-prime extension of his ten-factor example. [Sondow–MacMillan](https://arxiv.org/abs/1812.06566) · [Wang](https://arxiv.org/abs/2605.21518)

Prescribe one of the gaps $d$. Write $e=(n^2+1)/d$. The new product, when the step is integral, equals

```math
 F_d(n)=n(n+d)(n+e)=n+\frac{n^2}{d}\big((n+d)^2+1\big).
```

Primality imposes additional conditions on both $n+d$ and $n+e$. The following restrictions already operate at the integrality step. For an even seed any possible $d$ is odd and its prime divisors are $1\pmod4$. An odd seed admits no two-prime extension: both prime gaps would be even whereas $n^2+1$ is two modulo four.

## Exact count of admissible residue classes

Let $d_1,\ldots,d_h>1$ have the same set $S$ of prime divisors, all $1\pmod4$. The positive integer seeds allowing these $h$ successive integral steps occupy exactly $R^h$ residue classes modulo $d_1\cdots d_h$, where $R=2^{|S|}$. No primality assumption enters this count.

For the proof fix $p\in S$. If $p^a$ exactly divides the current gap $d$, an integral step at $p$ requires $x^2+1\equiv0\pmod{p^a}$. Put

```math
 G_d(x)=dx+x^2\big((x+d)^2+1\big).
```

For any desired output $z\pmod{p^k}$, the two admissible input classes modulo $p^{a+k}$ are exactly the simple-root lifts of $G_d(x)=dz$ from the two roots $x^2=-1\pmod p$. At each root $G_d'(x)\equiv2x^3\pmod p$, a unit. To see admissibility after lifting, reduce the equation modulo $p^a$. It becomes $x^2(x^2+1)=0$ and $x$ is a unit. Conversely every admissible input mapping to $z$ is one of the two lifts. This includes $k=0$, where there is no output restriction. Working backwards through the word yields $2^h$ distinct classes modulo $p^{\sum_i v_p(d_i)}$. CRT across $S$ proves the exact count. Imposing that the seed be even keeps the same relative density among even seeds since the modulus is odd.

## A bound for adaptive choices

Let $\mathcal D$ be a nonempty finite set of allowed gaps with the same support $S$ as above. If

```math
 R\sum_{d\in\mathcal D}1/d<1,
```

let $s$ be the unique positive real solution of $R\sum_{d\in\mathcal D}d^{-s}=1$. Then $s<1$, and only $O_{\mathcal D}(X^s)$ seeds up to $X$ can admit an infinite chain using this set of gaps, even with the choice depending on all preceding values. For example $`\mathcal D=\{5,25\}`$ gives $s=\log(1+\sqrt3)/\log 5$. A singleton gives $s=\log R/\log d$.

Truncate every possible word the first time its product $M$ is at least $X$. Then $X\le M\le X\max\mathcal D$. Each word of length $h$ on this stopping line has at most $R^h$ seeds in $[1,X]$ by the exact count. The weights $R^h/M^s$ sum to one over the stopping line: distribute a node's weight among its children in the proportions $Rd^{-s}$. Every branch reaches the stopping line within a bounded number of levels since each $d>1$. Multiplying by $(X\max\mathcal D)^s$ gives the asserted bound. The identical proof with just one common prime $p$ works for gaps with different supports when $2\sum_{d\in\mathcal D}p^{-v_p(d)}<1$; use the stopping product of their $p$-parts. It gives the exponent solving $2\sum_d p^{-s v_p(d)}=1$.

For fixed $d>1$, any positive infinite integral orbit must in addition have a non-eventually-periodic sequence of choices between the two roots modulo *each* $p\mid d$. Indeed, a prescribed root itinerary of length $h$ determines one initial residue modulo $p^{h v_p(d)}$ by the simple-root lifts. If two tails agree forever, their starting products agree modulo arbitrarily high powers of $p$. They would be equal as ordinary integers, contradicting the strict increase of $F_d$ on these successive positive inputs.

## Finite local tests and a genuine seed

For every admissible fixed $d$, every length $h$ and every finite set of primes $L$, there are arbitrarily large even integer seeds for which all $h$ steps are integral and neither prime candidate at any step is divisible by a member of $L$. At $p\mid d$ choose a $p$-adic square root $i$ of $-1$ and the fixed point $x=i-d$. The two candidates are $i$ and $-i$, and $F_d(x)=x$. Taking an ordinary input equal to $x$ modulo $p^{(h+1)v_p(d)+1}$ keeps all candidates units for $h$ steps. Indeed $F_d=G_d/d$ loses at most $v_p(d)$ digits per step, and computing $(x^2+1)/d$ costs at most that many as well. At each prime of $L$ outside $d$, take input zero modulo that prime. It stays zero and the candidates reduce to $d$ and $d^{-1}$. Include 2 among these primes, combine the finitely many classes by CRT, and take sufficiently large positive representatives. Thus fixed finite divisibility screens alone cannot certify that this iteration is impossible for all seeds.

For a published genuine extension, the six-factor seed $n=2214502422$ uses $d=2839805$ to reach the eight-factor product $N=8490421583559688410706771261086$. However $(N^2+1)\bmod d=1344197$ and $\gcd(N^2+1,d)=1$. No next gap can contain even one prime dividing this $d$. This is an obstruction to repeating those particular gap factors. Direct enumeration also gives 16 classes modulo 625 for four gaps equal to 5, eight modulo 3125 for the word $(25,5,25)$, and 16 modulo 4225 for $(65,65)$, as predicted. The seed and its original extension are from Sondow–MacMillan, Table 1. [Published example](https://arxiv.org/pdf/1812.06566#page=2)

The bounds restrict a family of routes to the full infinitude conjecture. They allow exceptional individual seeds even in the fixed-gap setting. General gap choices, extensions by more than two primes, and solutions outside an extension chain remain open possibilities. [Full statement and prior-art audit](README.md)
