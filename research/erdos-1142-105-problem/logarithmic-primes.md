# Counting integers whose differences have no logarithmic prime divisor

**Theorem.** Fix $C>0$. For an integer $K$ let $M$ be the product of the odd primes $p\le\min(CK,K+1)$ for which 2 is a primitive root. In the interval $[5\cdot 2^{K-2},7\cdot 2^{K-2}]$, let $B_C(K)$ count the odd integers $n$ with the following properties.

* The difference $n-2$ is composite.
* For every $1\le k\le K$, every prime divisor of $n-2^k$ exceeds $CK$.

Then, unconditionally as $K$ tends to infinity with $C$ fixed,

```math
\log B_C(K)=K\log 2-\log M+o_C(K),\qquad
\log M\le (1/2+o(1))K.
```

In particular the number of such integers grows exponentially in every sufficiently large dyadic block. Their binary logarithm has integer part $K$, so the assertion covers every exponent allowed by the 105 problem. This gives a lower bound on the size of a prime that a pointwise proof can require. The full conjecture remains open.

## The forced divisor

At each $p\mid M$ the first $K$ positive powers of 2 exhaust the units modulo $p$. Consequently every integer counted must be divisible by $M$. All differences in the stated interval exceed $CK$ for large $K$. The upper bound $B_C(K)\le 2^K/M+1$ follows. Every odd prime for which 2 is a primitive root has $2$ a quadratic nonresidue, hence belongs to class 3 or 5 modulo 8. The prime number theorem in these two fixed progressions gives the displayed bound on $\log M$.

## A progression with a composite first difference

Put $b=(\log 2-1/2)/8$ and $L=2(C+1)$. Choose $\delta=b/(4L)$ and let $E$ be the fixed exceptional integer for $\delta$ and $\epsilon=1$ in Corollary 2 of Cochrane, Granville and Zheng. The corollary gives a number $\eta>0$ such that for a nonprincipal character modulo $q$ coprime to $E$, with $q$ squarefree and every prime divisor at most $q^\delta$, every interval of integer length $q^{2\delta}\le N\le q$ has character sum $O_C(N^{1-\eta})$. We may decrease $\eta$ to have $0<\eta<1$. This includes imprimitive characters. [Cochrane, Granville and Zheng, Corollary 2](https://arxiv.org/pdf/2601.10927)

Write $D$ for the least common multiple of $M$ and the product of the odd prime divisors of $E$. It is odd and $M\le D\le M E$ (taking $E$ positive). Choose a prime $r$ between $K^2$ and $2K^2$ by Bertrand's postulate. For large $K$ it exceeds $CK$ and is coprime to $2D$. Take the odd residue $n_0$ modulo $2Dr$ that satisfies $D\mid n_0$ and $n_0\equiv2\pmod r$. The integers $n=n_0+2Drj$ in the stated interval correspond to consecutive $j$ in an interval of length

```math
H=\frac{2^{K-1}}{2Dr}+O(1),\qquad
\log H=K\log 2-\log M+O_C(\log K).
```

Thus $H\ge \exp(4bK)$ for all sufficiently large $K$. Each such $n-2$ exceeds $r$ and is divisible by $r$. No odd prime dividing $D$ divides any difference.

## Residue restrictions at the remaining primes

Let $Q$ be the product of the odd primes $p\le CK$ not dividing $D$. For each $p\mid Q$ use an indicator $F_p$ on the units, extended by zero at zero. At primes where the powers of 2 form a proper subgroup, take the complement of that entire subgroup. At the other primes, 2 is a primitive root and $p>K+1$ by construction. Take the complement of the first $K$ powers there. Every $n$ for which $\prod_{p\mid Q}F_p(n)=1$ meets the required conditions.

Expand $F_p$ in multiplicative characters, with the normalized Fourier coefficients on the group of units. Let $a_p$ be its coefficient at the principal character and $W_p$ the sum of the absolute values of all its coefficients. For a proper subgroup of index $e\ge2$, character orthogonality gives $a_p=1-1/e$ and $W_p=2(1-1/e)$. In the primitive-root case $a_p=1-K/(p-1)>0$. Writing $m=p-1$, the absolute value of coefficient $j$, for $1\le j<m$, is at most

```math
\frac{1}{m\lvert\sin(\pi j/m)\rvert}
\le \frac{1}{2\min(j,m-j)}
```

by summing the geometric progression. Thus $W_p=O(1+\log p)$. Since $Q$ has $O_C(K/\log K)$ prime factors, we obtain

```math
\prod_{p\mid Q}W_p\le\exp(o_C(K)),\qquad
A:=\prod_{p\mid Q}a_p\ge\exp(-o_C(K)).
```

For the second bound, at most $1+K/(\log K)^2$ primitive-root primes lie strictly above $K+1$ and within $K/(\log K)^2$ of it. Each has $a_p\ge1/(CK)$. At larger primitive-root primes $a_p\ge1/(C(\log K)^2)$, and at all nonprimitive-root primes $a_p\ge1/2$. These estimates bound the total negative logarithm by $o_C(K)$.

## Counting in the progression

We claim that for every nonprincipal character modulo $Q$ and every interval of $H$ consecutive integers,

```math
\left\lvert\sum_{j\in I}\chi(j)\right\rvert
\ll_C H\exp(-c_C K)
```

with some $c_C>0$. Indeed, $\log Q\le LK$ for large $K$ by the prime number theorem. Discard complete periods, whose sums vanish, and denote the remaining length by $R\le\min(Q,H)$. For $R\le\exp(bK)$ use the trivial bound $R$. Otherwise $Q\ge R>\exp(bK)$, so every prime divisor of $Q$ is at most $CK\le Q^\delta$ for large $K$. Also $Q^{2\delta}\le\exp(bK/2)\le R$. The quoted corollary applies to the remainder because $Q$ is squarefree and coprime to $E$. Its bound is $O_C(R^{1-\eta})\le O_C(H\exp(-b\eta K))$. This proves the claim, uniformly in the starting point.

The principal character has sum $H\varphi(Q)/Q+O(2^{\omega(Q)})$ by inclusion-exclusion, where $\omega(Q)$ counts distinct prime factors. Since $2Dr$ is a unit modulo $Q$, each character on $n_0+2Drj$ equals a constant of absolute value one times the same character on a translate of $j$. The product Fourier expansion has principal coefficient $A$ and total absolute coefficient sum at most $\prod W_p$. Consequently the number of constructed survivors is

```math
A H\frac{\varphi(Q)}{Q}
+ O\bigl(A 2^{\omega(Q)}\bigr)
+ O_C\left(H\exp(-c_CK)\prod_{p\mid Q}W_p\right).
```

Here $\varphi(Q)/Q\ge2^{-\omega(Q)}=\exp(-o_C(K))$. Both errors are little-oh of the main term, so the lower count is at least $H\exp(-o_C(K))$. This gives the asserted logarithmic asymptotic together with the forced-divisor upper bound.

The construction prescribes a prime divisor of $n-2$ above the screening range. It therefore supplies examples on which all the tests in that range miss a genuine composite difference. It does not decide whether there exists an integer above 105 with every allowed difference prime.
