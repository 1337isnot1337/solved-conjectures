# Congruences that force long stretches of equal numerator jumps

Erdős worker 15, December 1, 2026. Partial theorem on the full rational-tail dynamics of [Erdős problem 243](https://www.erdosproblems.com/243). Write $u_i/v_i$ for the tail in lowest terms, $G_i$ for the cancelled common divisor in the product-cleared coordinates, and $h_i=G_{i+1}/G_i$. Assume a counterexample exists and, for this obstruction, that the actual upward jumps $u_{i+1}-u_i$ are eventually bounded by a fixed positive integer $K$. Decreases and cancellation factors can be arbitrarily large.

**Theorem.** For any prescribed length there is an arithmetic progression of starting heights such that crossing a sufficiently late interval of the specified width at one of these heights forces a long stretch of strictly increasing reduced numerators. All its jumps have the same squarefree part. If $K\le8$, the jumps on the stretch are **equal**. In particular arbitrarily long arithmetic progressions occur consecutively in the actual reduced-numerator sequence. Both the modulus of starting heights and the width depend only on the prescribed length and $K$.

**Consequences for primes, when $K\le8$.** For every fixed squarefree integer $M>K$ there is an integer $W=W(K,M)$ with the following property. If $M\mid v_n$ at a sufficiently late index, some prime dividing $M$ must disappear completely from the reduced denominator before $u$ first reaches $u_n+W$, or at that crossing. No such $M$ can divide every sufficiently late reduced denominator. With $U_n=\min_{i\ge n}u_i$ and $p^e\parallel v_n$ denoting an exact prime power, we also have

```math
 U_n\min_{p^e\parallel v_n,\ p\mid M}p^{e+1}
 \ \le\ (1+o(1))(u_n+W) \qquad(M\mid v_n).
```

Consequently, for each fixed bound $P$, at every sufficiently late index with $u_n=U_n$, the product of the distinct primes at most $P$ dividing $v_n$ is at most $K$. Such indices exist arbitrarily late since $u_i\to\infty$. Each fixed bound here is taken before the late-index limit.

## Two local tests

On a stretch with $h_i=1$ the primitive coordinates satisfy $v_{i+1}=a_i v_i$ and $u_{i+1}=a_i u_i-v_i$. Thus $v_i(v_i+u_{i+1})=u_i v_{i+1}$. At a middle value $u_i$ put $x=u_i-u_{i-1}$, $y=u_{i+1}-u_i$, and, when available, $w=u_{i-1}-u_{i-2}$. For any odd prime $p\mid u_i$ we have

```math
 v_i\equiv-y,\qquad v_{i-1}^2\equiv xy,\qquad
 (2v_{i-2}-x)^2\equiv x^2-4(x+w)v_{i-1}\pmod p.
```

These are the [backward-square identities](quadratic-tails.md) expressed using adjacent jumps. Earlier uses prescribe a polynomial profile and test a root. Here the center is selected in advance to exclude multiple possible jump patterns, without an assumed profile.

If $xy$ is a nonsquare integer, an odd prime can be chosen at which it is a quadratic nonresidue. If $xy=m^2>0$ and both $x^2\pm4(x+w)m$ are nonsquares in $\mathbb Q$, choose a single odd prime at which both are nonresidues. Indeed the two nontrivial quadratic characters of the compositum have proper kernels, and two proper subgroups cannot cover a group. An element outside both kernels occurs at infinitely many primes by Chebotarev, omitting finitely many bad primes. This also covers coincident quadratic fields. All primes in the construction can therefore be distinct. [Chebotarev's theorem](https://doi.org/10.1007/BF03027290)

## Placing the tests along an entire crossing

Choose an integer width $L$ much larger than $K$ times the requested number of jumps. At each offset $0\le j<L$, and for each pair of nonzero signed jumps of magnitudes at most $L+2K$ with nonsquare product, choose a separate obstructing prime as above. Impose $H+j\equiv0$ modulo that prime. At the same offsets impose the second tests for all positive triples $w,x,y\le K$ having $xy$ square and both second radicands nonsquare. The Chinese remainder theorem gives a common progression for $H$.

Take the first passage to $H+L$ following a visit below $H$, and retain the part from the last index below $H$ to this passage. All its interior heights lie in $[H,H+L)$, the starting height is at least $H-K$, and the last height is less than $H+L+K$ or equal to it. Every step has $h_i=1$ for sufficiently late passages. Indeed $h_i u_{i+1}/u_i=C_{i+1}/C_i\to1$, whereas the displayed interval of fixed width has all its heights asymptotic to $H$. Equal consecutive heights on this part would imply $C_{i+1}=C_i$, impossible on the late non-Sylvester tail. The first step is positive. At each interior center the imposed congruences force the product of its two adjacent jumps to be a positive square. Induction makes every step positive and fixes its squarefree part. These conclusions include passages with arbitrary earlier downward excursions. [Tail estimate and absorption](few-prime-numerators.md)

For $K\le8$, within a single square class the only possible unequal positive sizes are $s,4s$, where $s$ is one or two. Divide $w,x,y$ by $s$; the radicands scale by $s^2$. If $x=1,y=4$, the radicands are $17,-15$ for $w=1$, and $41,-39$ for $w=4$. If $x=4,y=1$, they are $56,-24$ for $w=1$, and $80,-48$ for $w=4$. Both are nonsquares in every case. Thus $y=x$ whenever there is also a preceding jump $w$ on the passage. Discarding the first edge gives the asserted constant-step stretch. Its length tends to infinity with the chosen width because each step is at most $K$.

## Why prime powers have to be lost

Choose the requested stretch length greater than every prime divisor of $M$. For any possible step $1\le d\le K$, there is a prime $p\mid M$ with $p\nmid d$, since $M$ is squarefree and exceeds $K$. A progression of the guaranteed length and step $d$ therefore contains a multiple of $p$. The reduced denominator at that index is prime to the numerator, so $p$ is absent there. For any sufficiently late $n$, take the next starting height $H>u_n$ from the constructed progression. If its modulus is $Q$, one may take $W=Q+L+1$. Passage from $u_n$ to $u_n+W$ includes the required stretch. This proves the loss assertion including after decreases.

At the first decrease of any of the initial exponents of primes in $M$, the exponent immediately before the decrease is at least its initial value $e$. The reduced update shows that a drop from exponent $f>0$ at a prime $p$ requires $p^{f+1}\mid h_i$: if the valuations of $a_i$ and $v_i$ differ the new valuation of $v$ is their maximum, and if they are equal to $f$ it is $2f-\nu_p(h_i)$. Since $u_{i+1}=u_i(C_{i+1}/C_i)/h_i$ and before the crossing $u_i<u_n+W$, this gives the stated bound with $U_n$. This uses the [valuation transition in Cook's paper](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex). At an index where $U_n=u_n$, the bound prevents divisibility by this fixed $M$ for all sufficiently large $n$. There are only finitely many products of primes at most $P$, so the small-prime statement follows.

The full problem allows unbounded rises, and the bounded-rise case here still permits the required prime losses. The constructed modulus need not be small relative to a changing prime $p$. The loss bound is uniform over late starting indices for each fixed $M$.
