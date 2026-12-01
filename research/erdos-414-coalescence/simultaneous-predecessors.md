# Arbitrarily many starts can merge in a single step

Research checkpoint for $h(n)=n+\tau(n)$ and [Erdős problem 414](https://www.erdosproblems.com/414).

**Theorem.** For every $m\ge2$ there is a finite $K(m)$ with this property. From any $K(m)$ distinct even positive integers $d\ge4$ one can select a fixed $m$-element subset $D$ for which infinitely many odd $N$ satisfy

```math
h(N-d)=N\qquad(d\in D).
```

In particular there are odd and even vertices of arbitrarily large indegree. The set of even distances between pairs that merge in one step at infinitely many positions has bounded gaps among the even integers.

**Construction.** Let $k$ be the number of forms in the Maynard–Tao theorem needed to obtain $m$ primes at once. Take $W$ to be the product of the primes up to $k$, and take $K(m)=kW$. Among the offsets there are distinct $d_1,\ldots,d_k$ all in one residue class modulo $W$. Choose distinct primes $p_i$ larger than $W$ and every selected offset, and write

```math
A_i=p_i^{d_i/2-1},\qquad M=W\prod_{i=1}^k p_i A_i .
```

By the Chinese remainder theorem there is an $R$ satisfying $R\equiv d_1+1\pmod W$ and $R\equiv d_i+A_i\pmod{p_iA_i}$ for every $i$. For $N=Mt+R$, consider the integral linear forms $L_i(t)=(N-d_i)/A_i$. Their leading coefficients are positive. Their roots over the rationals are pairwise distinct because the $d_i$ are distinct.

The forms are admissible. For $p\mid W$ each $N-d_i$ is 1 modulo $p$. At $p_i$ the form $L_i$ is 1 modulo $p_i$. The other forms are nonzero modulo $p_i$ because $N-d_j\equiv d_i-d_j\not\equiv0\pmod{p_i}$ and their denominators are units there. Every remaining prime exceeds $k$, divides no leading coefficient, and can be avoided by the whole tuple because there are at most $k$ forbidden residues.

The fixed linear-forms version of Maynard–Tao now yields infinitely many $t$ at which at least $m$ forms are prime. For any such prime value, coprimality with $A_i$ gives $\tau(N-d_i)=2\tau(A_i)=d_i$. Thus each corresponding input maps to $N$. There are finitely many choices of $m$ indices, so one subset works infinitely often. The common targets and all the inputs are odd, since 2 divides $W$. For odd $z$, divisor multiplicativity gives $h(2z)=2h(z)$, producing the even targets. [Banks, Pollack and Pomerance, Theorem 3.3](https://pollack.uga.edu/symmetric-20190826.pdf) · [Maynard's sieve](https://arxiv.org/abs/1311.4600)

**Bounded gaps.** Let $H$ consist of even $e>0$ for which $h(n)=h(n+e)$ for infinitely many $n$. Apply the theorem with $m=2$ to any $K(2)$ distinct even nonnegative offsets after translating them by 4. Two of the original offsets have positive difference in $H$. Consequently an even set avoiding all differences in $H$ has at most $K(2)-1$ elements. Start with 0 and extend to a maximal such set $F$ inside the nonnegative even integers. This takes only finitely many additions. Every even $x>\max F$ must then have $x-f\in H$ for at least one $f\in F$. Thus $[x-\max F,x]$ contains a member of $H$ for every sufficiently large even $x$.

**Remaining gap.** The theorem selects offsets and translates the starting positions. It does not assert that a prescribed pair merges, or that any particular old orbit enters one of the constructed sets of predecessors. The square-predecessor result has control over the target shape; this argument has control over how many inputs meet. [Square-predecessor proof](square-predecessors.md)
