# Uniform growth of reduced numerators at the harmonic boundary

Erdős worker 15, December 1, 2026. Assume the original hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243) and the additional one-sided bound $\limsup n(a_n^2/a_{n+1}-1)\le1$. Cook proved an infinite limsup for $u_n/n$ under a finite harmonic upper envelope, where $u_n$ is the numerator in lowest terms of the actual reciprocal tail. At the limiting coefficient one, the ratio must **tend to infinity** in a counterexample. This remains true while factors of earlier denominators are cancelled. [Cook's critical-rate corollary](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex) and [the open limiting-coefficient question](https://github.com/erenciracioglu-dotcom/erdos-243-rate-variants)

Let $C_n,D_n$ be the product-cleared coordinates and $G_n=\gcd(C_n,D_n)$, so $u_n=C_n/G_n$ is coprime to $v_n=D_n/G_n$. Set $G=G_{n^2}$ in the following estimate. All logarithms without a base are natural.

**Theorem.** On any counterexample subject to the one-sided bound, $\log G_{n^2}=o(\log n)$ and

```math
 \liminf_{n\to\infty}
 \frac{u_n/n}{\log_2\big(\log n/(1+\log G_{n^2})\big)}\ge1.
```

In particular $u_n/n\to\infty$. The [local bound for the cleared numerators](rises-on-every-crossing.md) does not give this by division when $G_n$ grows. Here a short part of the early product supplies enough separate moduli that survive into the particular crossing being examined.

## The size of the available cancellation

Write $r_n=C_{n+1}/C_n$. The [rate comparison](prime-supply-at-harmonic-drift.md) gives $r_n\le1+(1+o(1))/n$ and $u_{n+1}\le r_nu_n$. Also $u_n\to\infty$ on a counterexample. For every $d>1$ we have $u_n\ge n/d$ eventually. In fact, if $u_n<n/d$ once the upper bound $u_{j+1}\le (1+d/j)u_j$ is in force, integer values make the next term at most $u_n$ and the same argument repeats indefinitely. Multiplying the upper bounds on $r_j$ gives $C_n\le n^{1+o(1)}$ (equivalently $C_n=O_d(n^d)$ for every $d>1$). Hence $u_n=n^{1+o(1)}$ and $G_n=n^{o(1)}$.

Put $W=\sqrt{u_n}$, and let $t$ be the first index after $n$ where $u_t\ge u_n+W$. It occurs by $m=\lceil4u_n\rceil\le n^2$ for large $n$, since $m>n$ and $u_m\ge m/2$. Every positive reduced rise up to this crossing is at most $(1+o(1))u_n/n$, using $u_j<u_n+W$ before the crossing and $j\ge n$.

## Selecting the moduli

Choose $s$ largest with $P_{s+1}=\prod_{j\le s}a_j\le W/4$. The [doubly exponential growth estimate](powers-modulo-the-prefix.md) gives $2^s\asymp\log W$ and $\log a_j\asymp2^j$ for all sufficiently large $j$. Thus for a sufficiently large fixed constant $B$ we may take

```math
 k=\left\lfloor\log_2\frac{\log W}{1+\log G}\right\rfloor-B
```

and all of the last $k$ selected terms $a_{s-k+1},\ldots,a_s$ exceed $G^2$. Indeed $2^{s-k+1}$ is at least a fixed constant times $2^B(1+\log G)$, and $B$ can also ensure the starting index is past the threshold for the growth estimate. The fact $G=n^{o(1)}$ guarantees $k\to\infty$. All selected terms occur before $n$.

For each prime appearing among these $k$ terms assign its full largest prime power to a term attaining that largest exponent, breaking ties arbitrarily. Let $b_j$ be the product assigned to $a_j$. These divisors are pairwise coprime. The product of the discarded factors $a_j/b_j$ is the quotient of the block product by its least common multiple. This divides $`D_{s+1}/\mathop{\mathrm{lcm}}(q,a_1,\ldots,a_s)`$, by comparing prime valuations after additional factors are included. The latter quotient divides $G_{s+1}$ by the partial-sum clearing argument in the [crossing proof](rises-on-every-crossing.md). Since $G_{s+1}\mid G$, each $b_j\ge a_j/G>G$.

Now set $d_j=b_j/\gcd(b_j,G)>1$. These are still pairwise coprime and their product is at most $W/4$. Every $d_j$ divides all $v_i$ for $n\le i\le t$: at each prime, $b_j\mid D_i$ and $G_i\mid G$ give this by subtracting valuations. Consequently $u_i$ cannot be a multiple of any $d_j$ during the crossing. Assign the $k$ moduli in turn to $k$ consecutive integers by the Chinese remainder theorem. The resulting block repeats with period at most $W/4$, so it occurs strictly between $u_n$ and $u_n+W$. The crossing requires a positive jump of at least $k+1$, even if the reduced numerator decreases at earlier steps.

Combining this with the upper bound for a rise gives $(1+o(1))u_n/n\ge k+1$. Since $\log W=(1/2+o(1))\log n$, replacing $\log W$ by $\log n$ in the formula for $k$ costs only $O(1)$. Its logarithmic main term tends to infinity, proving the theorem. The remaining boundary case allows both a diverging factor $u_n/n$ and the subpower growth $u_n=n^{1+o(1)}$.
