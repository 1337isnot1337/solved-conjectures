# Prime witnesses outside polynomial values at powers of two

Let $P_1,\ldots,P_s$ be any fixed list of nonzero integer polynomials. The exponents $t_1,\ldots,t_s\ge0$ vary **independently**. Write $V=\prod_i P_i(2^{t_i})$, restrict to $V\ne0$, and put $T=2+\max_i t_i$. Assume Artin's predicted prime densities for 2 in the fixed progressions used below. Moree proves these densities under GRH. [Moree, Theorem 2](https://arxiv.org/pdf/0707.3062)

**Theorem.** There are constants $C,B>0$ depending only on the polynomial list such that some prime $p\le B(\log(2T))^C$ has 2 as a primitive root and does not divide $V$. If no nonzero root $\alpha$ of any $P_i$ satisfies $\alpha^b=2^a$ with integers $b>0,a$, then a **fixed finite list of primes** suffices for all the exponent tuples.

Consequently, if every prime divisor of a positive integer $n$ divides $V$, then there is a proper prime divisor of an allowed $n-2^k$ as soon as $\lfloor\log_2 n\rfloor\ge B(\log(2T))^C$ and $n$ is sufficiently large. Multiplicities in $n$ are unrestricted. In the finite-list case there is a threshold depending only on the polynomials, irrespective of the sizes of the exponents. In particular, for every fixed nonconstant polynomial $P$ with positive leading coefficient, all sufficiently large $n=P(2^t)$ have a witness of size $O_P((\log\log n)^{C_P})$. This allows unbounded binary weight.

Indeed $p\nmid n$, so $n\equiv2^j\pmod p$ for some $1\le j\le p-1$. With $p\le\lfloor\log_2 n\rfloor$ the difference $n-2^j$ is at least $n/2>p$. Every other positive exponent in the same class modulo $p-1$ with $2^k\le n/2$ gives a further composite difference.

## Separating the roots

Remove powers of $X$, multiplicities and constant factors when enumerating irreducible factors over the rationals. Primes dividing polynomial contents, leading coefficients or the finitely many denominators and discriminants in the following fixed fields can be omitted. For each irreducible factor take one root $\alpha$ and put $E=\mathbb Q(\alpha)$. Call the root dependent if $\alpha^b=2^a$ for some $b>0,a\in\mathbb Z$.

For each independent root, the classes of $\alpha$ and 2 are linearly independent modulo torsion in the group of units outside a finite set of places of $E$. Indeed any multiplicative relation up to a root of unity becomes an exact relation upon raising to its order. Choose the places to include those above 2 and the numerator and denominator of $\alpha$. The unit theorem makes the group modulo torsion a finitely generated free abelian group. A nonzero two-by-two minor of the two coordinate vectors stays nonzero modulo all sufficiently large primes $q$. Hence for such a $q$, for **every** $0\le j<q$, $\alpha/2^j$ is not a $`q`$th power in $E$. Any $`q`$th root in $E$ would itself be a unit outside those places. [Dirichlet's unit theorem for a set of places, Theorem 15.13](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_full_lec.pdf#page=145)

Choose one sufficiently large odd prime $q$ simultaneously for all independent factors, also unramified in every $E$. Then $E\cap\mathbb Q(\zeta_q)=\mathbb Q$, since every nontrivial subfield of the latter is ramified at the totally ramified prime $q$. Adjoining $\zeta_q$ preserves failure to be a $`q`$th power, by the norm map and coprimality of $q$ and $q-1$. The field

```math
L=E(\zeta_q,(\alpha/2^j)^{1/q})
```

has relative degree $q(q-1)$ over $E$. Over $E(\zeta_q)$ the radical extension is Galois and its nontrivial group embeds in the group of $`q`$th roots of unity, proving the degree assertion.

For $p\equiv1\pmod q$, consider the possibility that $P_i(2^jY^q)$ has a root modulo $p$ coming from this irreducible factor. Outside finitely many primes the corresponding root of the factor gives a degree-one prime of $E$ over $p$. This prime splits into $q-1$ degree-one primes in $E(\zeta_q)$, and each splits into $q$ in $L$ because the reduced radical equation has $q$ distinct roots. Equivalently all these residue maps extend by Hensel's lemma over $\mathbb Q_p$. Thus each such rational prime accounts for at least $q(q-1)$ degree-one primes in $L$. The prime ideal theorem bounds their rational-prime counting function by $`(1/[q(q-1)]+o(1))\mathop{\mathrm{li}}(x)`$. All fields are fixed. [Lenstra and Stevenhagen, primes of degree one and polynomial roots](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1991d/art.pdf)

Let $d$ denote the total number of independent irreducible factors, counted across the list. For any fixed tuple of residues $j_i=t_i\bmod q$, the upper bound for the union of their root events is $`(d/[q(q-1)]+o(1))\mathop{\mathrm{li}}(x)`$. The primitive-root primes $p\equiv1\pmod q$ have density $A(q-1)/(q(q-1)-1)$ among the primes, where $A$ is Artin's constant. This follows from Moree's formula with base 2 and odd prime conductor $q$. Take $q$ large enough that this density exceeds the union bound. The surviving primes form a set $S$ with counting function at least $`(\delta+o(1))\mathop{\mathrm{li}}(x)`$ for some fixed $\delta>0$, simultaneously for all tuples because there are only $q^s$ tuples. At a prime in $S$, no independent factor can vanish at the indicated powers of two. If all roots are independent, choose one surviving prime per tuple. This proves the finite-list assertion, including the case of constant polynomials after the fixed exceptional primes have been removed.

## Primes absorbed by dependent factors

For each dependent factor of $P_i$ fix one pair $b,a$ as above. At a surviving good prime dividing this factor at $2^{t_i}$ we have $2^{bt_i-a}\equiv1\pmod p$. Since 2 is primitive, $p-1$ divides $bt_i-a$. If $bt_i=a$, then the input $t_i$ is fixed by the factor; its nonzero evaluation is a fixed integer. Omit its prime divisors once and for all, or disregard the tuple if the evaluation is zero. The product $D$ of the absolute values of all the remaining nonzero $bt_i-a$ is a positive integer with $\log(2D)\ll_P\log(2T)$. Hence every $p\in S$ that divides $V$ satisfies $p-1\mid D$.

Here is the size estimate needed even when $S$ has small density. Suppose $p-1\mid D$ for all $p\in S$, $p\le x$. By the counting bound and partial summation (or by discarding $p\le x/(\log x)^2$), the sum of $\log(p-1)$ over these primes is at least $(\delta-o(1))x$. For fixed $0<\eta<1/2$, the contribution from prime powers $l^a\le x^\eta$ to the same sum is at most

```math
\frac{2x}{(1-\eta)\log x}
\sum_{l^a\le x^\eta}\frac{\log l}{\varphi(l^a)}
=\left(\frac{2\eta}{1-\eta}+o(1)\right)x .
```

This is Brun–Titchmarsh on the progression 1 modulo $l^a$, followed by Mertens' estimate and convergence of the higher-power terms. Powers $l^a>x^\eta$ with $a\ge2$ contribute $o(x)$, using the elementary upper bound $x/l^a$ for the number of eligible integers $p>1$ and the tail of the convergent sum of $(\log l)/l^a$. For first powers $l>x^\eta$ with $l\mid D$, the same elementary bound gives a total at most $x^{1-\eta}\sum_{l\mid D}\log l\le x^{1-\eta}\log D$. Choose $\eta$ so that $2\eta/(1-\eta)<\delta/2$. It follows that $\log(2D)\gg x^\eta$. Taking $x=B(\log(2T))^{1/\eta}$ with sufficiently large fixed $B$ contradicts this, proving the theorem. [Montgomery and Vaughan, *The large sieve*, Theorem 2](https://doi.org/10.1112/S0025579300004708)

## An unconditional certificate for arbitrarily many exponents

Let $U$ be any set of nonnegative exponents omitting at least one residue modulo 5. If each prime divisor of $n$ divides $2^t-7$ or $2^t+7$ for some $t\in U$, then every $n>2^{540}+541$ has an allowed composite difference. The following five primes certify the result without a distribution hypothesis.

| Missing class $j$ | Witness prime $p$ | Exponent $e$ with $2^e\equiv7\pmod p$ | Prime factors of $p-1$ |
| ---: | ---: | ---: | --- |
| 0 | 181 | 15 | 2, 3, 5 |
| 1 | 131 | 96 | 2, 5, 13 |
| 2 | 11 | 7 | 2, 5 |
| 3 | 541 | 258 | 2, 3, 5 |
| 4 | 61 | 49 | 2, 3, 5 |

In each row, $2^{(p-1)/l}\not\equiv1\pmod p$ for every prime factor $l$ in the last column, certifying the full order. Since $10\mid p-1$, the logarithms of $7$ and $-7$ agree modulo 5, with value $j$. The corresponding $p$ divides none of the specified factors, so $p\nmid n$. An exponent $1\le k\le p-1\le540$ gives the required proper divisor.

The exponential local-global principle also studies zeros of power sums modulo integer moduli. Here the modulus in the finite-list conclusion is squarefree and supported entirely on primes where 2 is primitive, as required to produce a witness for the 105 problem. [Bartolome, Bilu and Luca](https://www.impan.pl/shop/en/publication/transaction/download/product/82332)

A general integer may require many separate polynomials or exponents too large for the bound. Even the universal representation $n\mid2^t-1$ for odd $n$ can have $t$ as large as $n$, whereas the bound here needs $\log n$ to dominate a power of $\log t$. The unrestricted conjecture remains open.
