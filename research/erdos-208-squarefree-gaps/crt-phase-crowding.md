# Phase crowding in the Fourier coefficients of CRT permutations

**Status:** Partial result on the positions of CRT representatives for Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The maximum-gap conjecture remains open.

Fix a small-prime phase, a set $T\subseteq[1,H]$ of $m\asymp H$ surviving integer offsets, and distinct witness primes $p_i$ with $q_i=p_i^2>H$. Write $M$ for the full modulus, including the fixed small-prime part, and assume that the latter is coprime to the $q_i$. The construction gives one representative $n_\pi$ of $M$ for each bijection $\pi$ between the witnesses and the offsets. Let $\mu$ be the uniform measure on the classes $n_\pi/M$ in the circle.

We give an entropy bound on the actual Fourier coefficients of $\mu$, retaining the phases of the individual assignments. When the witness primes have size $H^{1+o(1)}$ uniformly, this implies, for every fixed $s\ge1$ and $c_0>0$,

```math
\sum_{1\le h\le K}|\widehat\mu(h)|^s
\le K^{1/2+o(1)}
\qquad
\left(e^{c_0H}\le K\le H^m\right).
```

We also obtain a sufficient condition for a representative in a prescribed arc near the first-moment range. It isolates the arithmetic problem of phases with substantial crowding.

## Actual coefficients and occupancy

Put

```math
\beta_i=\frac{\overline{M/q_i}\pmod {q_i}}{q_i},\qquad
\theta_i(h)=h\beta_i\bmod 1.
```

By CRT, up to multiplication by a phase of absolute value one, $m!\widehat\mu(h)$ is the permanent of the $m\times m$ matrix $A$ with entries $e(-\theta_i(h)t_j)$, where $e(u)=\exp(2\pi i u)$. This is the same permutation measure as in the [earlier resonance calculation](../erdos-open-problem-screening/208-permutation-fourier-resonance.md).

Partition the circle into $H$ half-open intervals of length $1/H$. Let $n_b(h)$ be the occupancy of bin $b$ and put

```math
E(h)=\sum_b n_b(h)\log n_b(h),
```

with empty-bin terms zero. Weight row $i$ of $A$ by $n_{b(i)}(h)^{-1/2}$, where $b(i)$ is its bin, and call the weighted matrix $B$. For any vector $u$ on the columns, take $P(x)=\sum_j u_j e(-t_j x)$. Then

```math
\|Bu\|_2^2
\le \sum_b\sup_{x\in b}|P(x)|^2
\le H\int_0^1|P|^2+2\int_0^1|P||P'|
\le (1+4\pi)H\|u\|_2^2.
```

For the second inequality, in each bin start at a point where the squared absolute value is at most its mean and integrate its derivative. The last inequality uses Parseval and $1\le t_j\le H$. Distinct offsets are necessary here for the Parseval norm in the column coefficients.

The permanent of any complex square matrix $B$ is a matrix coefficient of $B^{\otimes m}$ on the unit vector $(m!)^{-1/2}\sum_\pi e_{\pi(1)}\otimes\cdots\otimes e_{\pi(m)}$. This gives $`|\mathop{\mathrm{per}} B|\le\|B\|^m`$. Undoing the row weights yields the pointwise bound

```math
|\widehat\mu(h)|
\le \frac{((1+4\pi)H)^{m/2}}{m!}\exp(E(h)/2)
\le \exp\!\left(-\frac{m\log H-E(h)}2+O(m)\right).
```

Thus substantial loss from the square-root scale requires a positive fraction of the phases to lie in bins with polynomially many occupants. This bound does not discard the phases by conditioning on independent swaps.

## Counting the crowding frequencies

Suppose $\log p_i=(1+o(1))\log H$ uniformly. For any fixed $0<\delta\le1$ and $c_0>0$, uniformly for $e^{c_0H}\le K\le H^{2m}$,

```math
\#\{1\le h\le K:E(h)\ge\delta m\log H\}
\le K^{1-\delta/2+o(1)}.
```

Fix small positive constants $\epsilon,\xi$ and put $k=\lfloor(1-\epsilon)\log K/(2\log H)\rfloor$. For large $H$ we have $1\le k\le m$ and the product of $q_i$ over any $k$ indices is at most $K$. If $E(h)\ge\delta m\log H$, choose the $k$ indices with largest values of $\log n_{b(i)}(h)/\log H$. Their mean is at least $\delta$. Round these values down to multiples of $\xi$, so the rounded sum is at least $(\delta-\xi)k$.

At level $j\xi>0$ the chosen indices can only lie in bins of size at least $H^{j\xi}$, and there are at most $m H^{-j\xi}$ such bins. Enumerate a set of at most that many bins for each level, with all bins allowed at level zero. For each positive level the number of possible sets is at most $\exp(O(H^{1-\xi}\log H))$. The number of levels is bounded for fixed $\xi$. The choices of the $k$ indices and their levels cost $\exp(O_\xi(k)+k\log(em/k))$. All these factors together are $\exp(o(\log K))$ because $k\gg H/\log H$ and $\log K\gg H$.

For any fixed choices, a selected phase at level $j\xi$ lies in at most a proportion $O(H^{-j\xi})$ of the residues modulo $q_i$. Indeed, multiplication by the inverse defining $\beta_i$ permutes those residues and each bin contains at most $q_i/H+1$ of them. The constraints are independent over a complete period of the selected moduli by CRT. The period is at most $K$, so the number up to $K$ is at most twice $K$ times the product of their allowed proportions. This is at most

```math
2K\exp\!\left(-(\delta-\xi)k\log H+O(k)\right).
```

Taking $\epsilon,\xi$ arbitrarily small proves the claimed exponent.

On a full period of $\prod_i q_i$ the same crowding event, for fixed $0<\delta<1$, has proportion $\exp(-\delta m\log H+O(m))$. For the upper bound the probability of a given occupancy vector is at most $m!H^{-m}\exp(o(m))/\prod_b n_b!$, because the bin probabilities for every prime are $1/H+O(1/q_i)$. There are only $\binom{m+H-1}{H-1}=\exp(O(m))$ occupancy vectors. Stirling's inequality bounds the contribution when $E\ge\delta m\log H$. For the lower bound, require a designated $\lceil\delta m+C m/\log H\rceil$ phases to lie in one bin. With $C$ a sufficiently large fixed constant this forces the desired entropy, at the claimed probability.

## Moment bound and a criterion for early representatives

For fixed $0\le u<1/2$, the pointwise bound and the incomplete crowd count show

```math
\#\{1\le h\le K:|\widehat\mu(h)|\ge H^{-um}\}
\le K^{1/2+u+o(1)} .
```

To bound the $s$-moment for $K\le H^m$, split $u\in[0,1/2]$ into bins of a fixed small mesh. In a bin $[u_0,u_1]$, the moment contribution is at most $K^{1/2+u_1+o(1)}H^{-su_0m}\le K^{1/2+u_1-u_0+o(1)}$. The tail of coefficients of magnitude at most $H^{-m/2}$ contributes at most $K^{1/2}$. Shrinking the mesh proves the moment assertion.

The [Erdős–Turán inequality](https://math.rice.edu/~michael/teaching/426_Spr14/Kuipers_Nied_UD.pdf#page=128) gives the following direct criterion. Fix $0<\rho<1/2$ and positive $\epsilon,\delta$ with $2\rho+\delta<1$. Suppose for every $1\le h\le H^{(\rho+\epsilon)m}$ one has

```math
E(h)\le (1-2\rho-\delta)m\log H .
```

Then the discrepancy is $o(H^{-\rho m})$, by summing $|\widehat\mu(h)|/h$ and taking the cutoff $H^{(\rho+\epsilon)m}$. Consequently every arc of length $H^{-\rho m}$, including the one beginning at the origin, contains representatives. The same conclusion holds if exceptional frequencies violating the entropy condition have weighted sum of $|\widehat\mu(h)|/h$ equal to $o(H^{-\rho m})$.

For a modulus of size $H^{(2+o(1))m}$, the arc in this criterion would reach starts of size $H^{(2-\rho+o(1))m}$. It is necessary to control the crowded frequencies at the actual CRT coefficients. The incomplete frequency count above is too large on its own to supply the needed weighted bound. The result gives neither a matching lower bound at the first-moment scale nor an exclusion of unusually early representatives.

Run [the diagnostic](check_crt_phase_crowding.py) with Python 3 for finite CRT counting, entropy sampling, and permanent identity checks.
