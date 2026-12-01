# Squarefree-gap starts below the covering modulus by a stretched exponential

**Status:** Unconditional bound on actual first occurrence for Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The uniform upper bound on the largest gaps remains open.

For a positive integer $H$, let $M_{\min}(H)$ be the least product of distinct prime squares for which a choice of one residue class per square covers $[1,H]$. There is an absolute $c>0$ such that, for every sufficiently large $H$, there is a positive integer $n$ with

```math
n\le M_{\min}(H)\exp\!\left(-c\frac{\sqrt H}{\log H}\right),
\qquad n+1,\ldots,n+H\ \text{all nonsquarefree}.
```

For one set of witnesses, this range contains at least $m!\exp(-C\sqrt H/\log H)$ distinct starts for a constant $C$, where $m$ is the number of offsets left by the small primes in a minimum-modulus cover. The proof extends the [one-witness argument](varying-witness.md). A product of varying witnesses allows simultaneous bin constraints to be counted by CRT and unique factorization.

## Fixed and varying witnesses

Keep the selected small prime squares at most $H$ and their phases from a cover of modulus $M_{\min}(H)$. Let $Q_0$ be their product and let $T$ be the set of the $m$ offsets they leave. The [uniform small-square bound](density-expansion.md#uniform-small-square-count), applied after arbitrarily filling any missing small-prime phases, gives $H/2\le m\le H$ for large $H$. As in the [one-witness comparison](varying-witness.md#comparison-to-the-least-modulus), the remaining witnesses of the minimizing cover are precisely the first $m$ primes above $\sqrt H$, denoted by $p_1,\ldots,p_m$.

Fix a small positive constant $b$ and put $k=\lfloor b\sqrt H/\log H\rfloor$. Hold the first $m-2k$ witnesses fixed. Uniformly choose a set $S$ of $2k$ distinct primes in $[p_m,2p_m]$ and put

```math
U=\prod_{r\in S}r,\qquad
M_0=Q_0\prod_{i\le m-2k}p_i^2,\qquad M=M_0 U^2 .
```

The candidate set has size $P\asymp H$ and upper endpoint $B=2p_m\ll H\log H$, by the prime number theorem. The first removed prime $p_{m-2k+1}$ has ratio $1+o(1)$ to $p_m$, because both indices are $m+\pi(\sqrt H)+o(H)$ in the full sequence of primes. In particular $B/p_{m-2k+1}\le 4$ for large $H$, so

```math
M/M_{\min}(H)
\le 4^{4k}.
```

For each such witness set, assign its $m$ large prime squares to $T$ by every bijection. Let $\mu$ be the uniform measure on the resulting CRT representatives divided by $M$. For each fixed witness with $q_i=p_i^2$, write $a_i$ for the inverse of $M_0/q_i$ modulo $q_i$. Its Fourier phase at an integer frequency $h$ is the residue $h a_i U^{-2}\bmod q_i$, divided by $q_i$. We use the $H$ bins of length $1/H$ from the [weighted permanent bound](crt-phase-crowding.md#actual-coefficients-and-occupancy).

## Simultaneous phase constraints

For a fixed $h$ and a set $I$ of $k$ fixed witnesses with $p_i\nmid h$, prescribe a bin for each of their phases. A bin contains at most $q_i/H+1$ possible residues. For each of these, the equation for $U$ has at most two unit solutions modulo $q_i$, since $p_i$ is odd. Thus there are at most $4q_i/H$ permissible classes for $U$ modulo $q_i$.

Let $R=\prod_{i\in I}q_i$. CRT gives at most $(4/H)^k R$ classes for $U$ modulo $R$. Each contains at most $1+B^{2k}/R$ possible positive integers up to $B^{2k}$. Since $R\le B^{2k}$ and a product uniquely determines its chosen set of primes, the number of permissible sets is at most $2(4/H)^k B^{2k}$. Divide by the number $\binom P{2k}\ge(P/(2k))^{2k}$ of candidate sets. There is an absolute $C_0$ such that the probability of the prescribed constraints is at most

```math
2\left(\frac{C_0 k^2\log^2 H}{H}\right)^k .
```

This estimate holds for every $h$ and every bin choice with the stated coprimality. It uses the count of integers representing the product in simultaneous congruences, without an equidistribution estimate for primes.

## Uniform control up to exponential frequencies

Fix $A=10$ and $K=\lfloor e^{Ak}\rfloor$. For $1\le h\le K$, the number of fixed witnesses dividing $h$ is at most $2\log K/\log H$, since every fixed prime exceeds $\sqrt H$. Set these and the $2k$ varying rows aside. Together they are $o(H)$ rows, uniformly in $h$.

Fix a constant $t\in(0,1)$ so small that $2e\sqrt{(1+4\pi)t}\le1/2$. If a bin contains at least $tH$ phases, then it contains at least $tH/2$ fixed rows with $p_i\nmid h$, for large $H$. That bin and its fixed rows provide at least $\binom{\lfloor tH/2\rfloor}{k}$ choices of $I$ counted by the preceding estimate. Sum the expected number of qualifying pairs of a bin and a set $I$, then divide by this lower bound. The probability that some bin at a specified frequency contains at least $tH$ phases is at most

```math
2H\frac{\binom{m}{k}}{\binom{\lfloor tH/2\rfloor}{k}}
\left(\frac{C_0 k^2\log^2 H}{H}\right)^k
\le 2H\left(\frac{C_1 k^2\log^2 H}{H}\right)^k
```

for an absolute $C_1$, because the binomial ratio is at most $(4/t)^k$ once $k=o(H)$. Choose the constant $b$ so that $C_1 b^2\le e^{-A-2}$. A union bound over the $K$ frequencies shows that a proportion $1-o(1)$ of the sets have every occupancy less than $tH$ at every frequency in that range, since $2H e^{-2k}=o(1)$.

## From the bins to actual starts

For any such set, the crowding entropy satisfies $E(h)\le m\log(tH)$. The [weighted permanent bound](crt-phase-crowding.md#actual-coefficients-and-occupancy) and $m!\ge(m/e)^m$ give

```math
|\widehat\mu(h)|
\le \frac{((1+4\pi)t)^{m/2}H^m}{m!}
\le (2e\sqrt{(1+4\pi)t})^m
\le 2^{-m}
\qquad (1\le h\le K).
```

By the [Erdős–Turán inequality](https://public.websites.umich.edu/hlm/math775/ch16.pdf#page=6), the discrepancy is $O(K^{-1}+2^{-m}\log(2K))=O(e^{-Ak})$. An origin arc of length $C_2 e^{-Ak}$ therefore contains at least $C_3 e^{-Ak}m!$ representatives, for suitable positive absolute constants $C_2,C_3$. The representatives are distinct by CRT and positive because every assigned large-square residue comes from an offset in $[1,H]$ and differs from zero. The actual starts in this arc satisfy

```math
n \le C_2 e^{-Ak} M
\le C_2\exp\!\left(-(A-4\log 4)k\right)M_{\min}(H).
```

Since $A>4\log 4$ and $k\asymp\sqrt H/\log H$, this proves both assertions. The subtraction from the proved upper bound on $\log n$ is on the scale of $\sqrt H/\log H$. The first-moment constant would require a subtraction on the scale of $H\log H$. In the present count the factor $k^2\log^2 H/H$ limits the size of the prescribed set of rows.

Run [the exact diagnostic](check_witness_product_mixing.py) with Python 3 for finite simultaneous CRT bin counts and the product-to-modulus and occupancy bounds.
