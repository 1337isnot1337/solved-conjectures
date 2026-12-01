# Actual squarefree-gap starts below the minimum covering modulus

**Status:** Unconditional result on the first occurrence of a gap for Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). This gives a power-of-$`H`$ saving in the size of the starting point. The leading logarithmic constant and the maximum-gap conjecture remain open.

For a positive integer $H$, let $M_{\min}(H)$ be the smallest product of distinct prime squares for which a choice of one class modulo each square covers $[1,H]$. For every fixed $0<\eta<1/15$ and all sufficiently large $H$, there is a positive integer $n$ such that

```math
n\ll_\eta H^{-\eta}M_{\min}(H),
\qquad n+1,\ldots,n+H\ \text{are all nonsquarefree}.
```

In fact, for one choice of witnesses there are $\gg_\eta H^{-\eta}m!$ distinct such starts in this range, where $m$ is the number of offsets left by the small primes in a minimum-modulus cover. We vary just the largest prime witness and count when two of the Fourier phases attached to the other primes nearly coincide. The bound concerns the actual representatives. [Grimmett's permutation construction](https://www.statslab.cam.ac.uk/~grg1000/papers/USsieve.pdf#page=14) and [Jiang's first-occurrence question in Section 5](https://arxiv.org/html/2609.09221v4#S5) provide the context.

## A short-box inverse-square count

Let $p,q$ be distinct primes of size $H^{1+o(1)}$, put $M=p^2q^2$, and let $a$ be any unit modulo $M$. Uniformly for these data, the number of primes $r$ of size $H^{1+o(1)}$ in any interval of length at most $H^{1+o(1)}$, with $r\nmid M$, for which there is a $y$ satisfying

```math
|y|\le M/H,\qquad r^2y\equiv a\pmod M
```

is $O(H^{14/15+o(1)})$. The size notation assumes uniform upper and lower exponent errors tending to zero. In the application all primes lie between $H/\log^2 H$ and $O(H\log H)$.

Partition the interval for $r$ into pieces of length $H^{1/10}$ and write $r=r_0+x$ on a piece. The parameters of the [first CRT determinant](higher-degree-triple-determinant.md) are now $\kappa=4+o(1)$, $\nu=3+o(1)$ and $\lambda=1/10$, using $H$ as the scale. The sign of the cofactor $y$ does not affect the minor size. With degree ratio $49/9$, its limiting width capacity is

```math
\frac{4I-3J}{K}=\frac{171}{1627}>\frac1{10},
\qquad I=\frac{37}{18},\quad J=\frac{43}{18},\quad K=\frac{1627}{162}.
```

Choose the degree parameter sufficiently large and fixed. The modular divisibility and the minor size then force a nonzero auxiliary polynomial, with bounded degree and coefficient height $H^{O(1)}$. Factor it over the rationals. A factor irreducible over the rationals but reducible over the algebraic closure contributes a bounded number of rational points, by intersecting distinct conjugate factors. A factor independent of $y$ contributes a bounded number of $r$, and each $r$ determines at most one $y$ since the cofactor interval is shorter than $M$. For factors linear in $y$ the [resultant or modular-root argument](higher-degree-triple-determinant.md#counting-points-on-the-factors) gives $H^{o(1)}$ points. Its modular-root case applies because the piece is shorter than $p$ and $a$ is a unit modulo $p$.

For a geometrically irreducible quadratic factor use the [combined CRT and local determinant](combined-modulus-determinant.md) with lengths $14,16$ in the scalar and linear cofactor layers. Here the number of columns is $30$, the weight of $H^\lambda$ in the minor is $211$, the weight of $H^\nu$ is $16$, and the power of $M$ extracted is $14$. Choose the auxiliary prime of size $H^{1/30}$. At the limiting exponents the determinant inequality is strict:

```math
211/10+3\cdot16=69.1
\quad<\quad
4\cdot14+\binom{30}{2}/30=70.5 .
```

Thus the quadratic factor contributes $O(H^{1/30})$ points in the piece. A factor of cofactor degree at least three contributes $H^{1/30+o(1)}$ by the usual [affine determinant bound](higher-degree-triple-determinant.md#counting-points-on-the-factors). Summing over $H^{9/10+o(1)}$ pieces proves the short-box estimate. Its constants are independent of $a$.

## Varying the last witness

Fix any phases on selected square moduli at most $H$, and let $Q_0$ be their product. Let $T\subseteq[1,H]$ be the surviving offsets, with $m=|T|$. Extending the phases to all small primes, the [uniform small-square bound](density-expansion.md#uniform-small-square-count) leaves at least $(6/\pi^2-o(1))H$ survivors. Hence $m\asymp H$ even if only some small-prime phases were used.

Let $p_1,\ldots,p_m$ be the first $m$ primes exceeding $\sqrt H$. Hold $p_1,\ldots,p_{m-1}$ fixed and choose the last witness $r$ among the primes in $[p_m,2p_m]$. By the prime number theorem $p_m\asymp H\log H$ and the candidate set has size $\asymp H$. Deem fixed witnesses below $H/\log^2 H$ exceptional and set them aside for this calculation. There are $o(H)$ such witnesses. All other fixed witnesses are of size $H^{1+o(1)}$ uniformly.

Write $q_i=p_i^2$ and $M_0=Q_0\prod_{i<m}q_i$. For each $r$, the full modulus is $M_r=M_0r^2$. Consider the uniform measure $\mu_r$ on representatives divided by $M_r$, obtained by assigning the $m$ chosen witnesses bijectively to $T$. For a fixed row $i<m$ let $b_i$ be an integer inverse of $M_0/q_i$ modulo $q_i$. The Fourier phase of this row at frequency $h$ is

```math
\theta_i(h;r)=\frac{h b_i\overline r^{\,2}\pmod {q_i}}{q_i}.
```

Take $1\le h\le H^\eta$. Then $h$ is coprime to the nonexceptional witnesses for large $H$. For two such rows $i,j$ the difference of phases modulo one is

```math
\frac{h(b_i q_j-b_j q_i)\,\overline r^{\,2}\pmod{q_iq_j}}{q_iq_j}.
```

The numerator coefficient $h(b_i q_j-b_j q_i)$ is a unit modulo $q_iq_j$. If the two phases lie in the same bin of a subdivision into $H$ bins, there is an integer $y$ of absolute value at most $q_iq_j/H$ in that residue. The short-box estimate therefore bounds the number of candidate primes $r$ making this pair collide by $H^{14/15+o(1)}$, uniformly in the rows, $h$, phases, and offsets.

Let $Z_h(r)$ count the unordered pairs of nonexceptional rows that collide. Sum the bound over all pairs and divide by the number of candidate primes. The mean of $Z_h(r)$ is at most $H^{2-1/15+o(1)}$. For a fixed $0<\delta<1/15-\eta$, Markov's inequality and a union bound over $h$ show that for a proportion $1-o(1)$ of the candidate primes,

```math
Z_h(r)\le H^{2-\delta}\qquad(1\le h\le H^\eta).
```

Fix such a prime. If $g_b$ is the occupancy of the nonexceptional rows and $g$ their total number, then $\sum_b g_b^2=g+2Z_h(r)$. Jensen's inequality bounds their crowding entropy by $g\log(\sum_b g_b^2/g)\le (1-\delta)g\log H+O(g)$. The remaining $m-g=o(m)$ rows add $o(m\log H)$, since separating the two parts costs at most $m\log 2$ and the smaller part has entropy at most $(m-g)\log m$. The [weighted permanent estimate](crt-phase-crowding.md#actual-coefficients-and-occupancy) gives

```math
|\widehat\mu_r(h)|\le
\exp\!\left(-(\delta/2-o(1))m\log H\right)
\qquad(1\le h\le H^\eta).
```

By the [Erdős–Turán inequality](https://public.websites.umich.edu/hlm/math775/ch16.pdf#page=6), the interval discrepancy is $O(H^{-\eta})$. Consequently a sufficiently long arc of length $C H^{-\eta}$ beginning at zero has mass $\gg H^{-\eta}$, with $C$ independent of the phase. The CRT permutations give distinct representatives and none is zero because at least one offset belongs to $[1,H]$ and requires a square exceeding $H$. We obtain $\gg H^{-\eta}m!$ positive starts at most $C M_r H^{-\eta}$.

## Comparison to the least modulus

In a minimum-modulus cover keep its selected small primes and their residues. If $m$ offsets survive, every square above $H$ hits at most one of them. Minimality eliminates unnecessary primes, so there are exactly $m$ distinct large witnesses, one per survivor. Replacing any of them by a smaller unused prime above $\sqrt H$, with its residue chosen for the same offset, would still be a cover by CRT. Thus the $m$ witnesses are exactly the first $m$ such primes, and $M_{\min}(H)=M_0p_m^2$ for this phase. The new modulus $M_r$ is at most $4 M_{\min}(H)$, proving the stated bound.

The polynomial factor improves the first-occurrence estimate in terms of the minimum covering modulus. It saves $\eta\log H-O_\eta(1)$ in the proved upper bound on $\log n$. Reaching $\exp((6/\pi^2+o(1))H\log H)$ by this construction would require a saving on the scale of $H\log H$. The present argument only controls a polynomial range of frequencies.

Run [the exact diagnostic](check_varying_witness.py) with Python 3 for the phase-difference congruence, the modulus and entropy bookkeeping, and the determinant exponent inequalities.
