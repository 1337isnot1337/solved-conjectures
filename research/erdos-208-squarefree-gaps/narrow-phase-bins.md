# Narrow phase bins and earlier squarefree gaps

**Status:** Unconditional first-occurrence bound for Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The largest-gap conjecture remains open.

Let $M_{\min}(H)$ be the least product of distinct prime squares with one residue class per square covering $[1,H]$. There are absolute constants $c,C>0$ such that, for every sufficiently large $H$, one choice of witnesses gives at least $m!\exp(-C(H/\log H)^{5/7})$ actual positive starts of $H$-term nonsquarefree runs at or below

```math
M_{\min}(H)\exp\!\left(-c(H/\log H)^{5/7}\right).
```

Here $m$ is the number of offsets left by the small squares of a minimum-modulus cover. The proof uses the density of the surviving offsets to bound the characteristic function of a random permutation through pair swaps. This permits phase bins shorter than $1/H$. The corresponding fourth-moment estimate for the shorter residue intervals controls the new bins. [Previous first-occurrence bound](witness-product-fourth-moment.md)

## Cancellation from separated phase pairs

Let $R\subseteq[1,H]$ with $|R|\ge 57H/100$. Write $e(u)=\exp(2\pi i u)$ and let $`\vartheta=\|\Delta\|`$ be the distance of $\Delta$ from the nearest integer. For some absolute $c_0>0$,

```math
1-\left|\frac{1}{|R|}\sum_{t\in R}e(\Delta t)\right|^2
\ge c_0\min(1,H^2\vartheta^2).
```

To prove this when $\vartheta>0$, take $d=\min(\lfloor H/40\rfloor,\lfloor1/(2\vartheta)\rfloor)$, which is positive for large $H$. Then $d\vartheta\le1/2$ and $d\vartheta\gg\min(1,H\vartheta)$. There are at least $2|R|-(H+d)\ge H/10$ pairs $(t,t+d)$ inside $R$, by comparing $R$ and its translate in an interval of length $H+d$. Write $\bar z=|R|^{-1}\sum_{t\in R}e(\Delta t)$. For each such pair, the squared distance between their two unit complex numbers is at most twice the sum of their squared distances from $\bar z$. Each offset occurs in at most two pairs. Since $|e(d\Delta)-1|\ge4d\vartheta$, summing and using $\sum_{t\in R}|e(\Delta t)-\bar z|^2=|R|(1-|\bar z|^2)$ gives the bound.

For a uniform ordered pair of distinct offsets $a,b$ from $R$, the bound implies

```math
\mathbb E\left|\cos\bigl(\pi\Delta(a-b)\bigr)\right|
\le 1-c_1\min(1,H^2\|\Delta\|^2)
```

for an absolute $c_1>0$. In fact $1-|\cos(\pi x)|\ge(1-\cos(2\pi x))/4$, and the conditional mean of $1-\cos(2\pi\Delta(a-b))$ on distinct offsets is $|R|(1-|\bar z|^2)/(|R|-1)$.

Keep the small-square phases of a minimum-modulus cover and let $T$ be the surviving offsets. The uniform small-square bound gives $m=|T|\ge 3H/5$ for large $H$, by extending the phases to any missing small prime squares. Consider the CRT permutation measure $\mu$ obtained by assigning $m$ large witness squares bijectively to $T$. At frequency $h$, let $\theta_i$ be its row phases on the circle. Suppose there are $\lfloor H/100\rfloor$ disjoint pairs of rows with circular phase distance at least $w$, where $0<w\le1/H$. Condition on the unordered pair of offsets on each selected row pair and on the remaining assignments. Averaging the independent orientations of the selected pairs gives

```math
|\widehat\mu(h)|\le
\mathbb E\prod_{(i,j)}
\left|\cos\bigl(\pi(\theta_i-\theta_j)(t_{\pi(i)}-t_{\pi(j)})\bigr)\right|,
```

where $\pi$ is a uniform assignment. Expose the offset pairs in order. Before each choice the remaining set has size at least $57H/100$, as only $2\lfloor H/100\rfloor$ offsets can have been removed. Thus each conditional expectation is at most $1-c_1H^2w^2$. Iterating gives $|\widehat\mu(h)|\le\exp(-c_2 H^3w^2)$ for an absolute $c_2>0$. [Uniform small-square bound](density-expansion.md#uniform-small-square-count) · [Earlier conditioning identity for swaps](../erdos-open-problem-screening/208-independent-swap-barrier.md#the-permutation-measure)

For $D$ equal bins take $w=1/D$. If the required number of pairs cannot be found by greedy pairing, at least $m-2\lfloor H/100\rfloor$ phases are left with all pair distances less than $w$. They lie in one circular arc of length $2w$, which intersects at most four of the $D$ bins. Thus some bin has at least $H/10$ phases. In particular, if all bin occupancies are less than $H/10$, then

```math
|\widehat\mu(h)|\le\exp(-c_2 H^3/D^2)
\qquad(D\ge H).
```

## Fourth moment for a shorter residue interval

Let $p$ be an odd prime, $q=p^2$, and $J$ an interval of $N$ consecutive residues with $1\le N\le p$. Write $G=(\mathbb Z/q\mathbb Z)^\times$. For $\lambda\in G$ let $A_\lambda$ count ordered unit pairs in $J^2$ with $x\equiv\lambda y\bmod q$. The planar lattice estimate gives $A_\lambda\ll 1+N^2/p^2+N/\ell_\lambda$, where $\ell_\lambda$ is the shortest nonzero length of the congruence lattice of determinant $p^2$. It also gives $\sum_{\lambda\in G}\ell_\lambda^{-2}\ll\log p$. [Lattice estimates](witness-product-fourth-moment.md#fourth-moment-in-one-square-modulus)

When $\ell_\lambda>N$, the bound is $O(1)$, so the sum of $A_\lambda^2$ over those $\lambda$ is at most a constant times $\sum_\lambda A_\lambda\le N^2$. When $\ell_\lambda\le N$, the bound for $A_\lambda^2$ is $O(N^2/\ell_\lambda^2)$. Thus the multiplicative energy of the unit interval is at most $O(N^2\log p)$.

For a unit $d$, the bin function $f(u)={\bf 1}_{J}(d u^{-2}\bmod q)$ on $G$ has principal coefficient at most $2N/|G|$. Its support has multiplicative energy at most sixteen times that of $J\cap G$. Indeed, an equality of two products in this support maps to such an equality in $J\cap G$, with at most two preimages per coordinate. Character orthogonality therefore gives

```math
\left(\sum_{\chi\in\widehat G}|\widehat f(\chi)|^4\right)^{1/4}
\ll N^{1/2}p^{-3/2}(\log p)^{1/4}.
```

For $D$ phase bins and fixed row primes $\rho H\log H\le p\ll H\log H$, we use $N\le q/D+1$ and $L=\log H$. At $D=\lceil H^{8/7}L^{5/14}\rceil$, one has $q/D\to\infty$ and $q/D+1\le p$. Hence the principal coefficient is $O(D^{-1})$ and the fourth norm is $O_\rho((HD)^{-1/2}L^{-1/4})$.

## Choosing witnesses without heavy bins

Put $k=\lfloor b(H/L)^{5/7}\rfloor$ for a small positive absolute $b$. Starting with a minimum-modulus cover, keep its small-square phases and its first $m-s$ large witnesses, with $s=4k$. Vary the last $s$ as a uniform subset of $s$ distinct primes in $[p_m,2p_m]$, where $p_m$ was the largest prime of the minimizing cover. There are $P\asymp H$ candidate primes with upper bound $B=2p_m\asymp HL$. The resulting modulus $M$ satisfies $M\le4^{8k}M_{\min}(H)$ for large $H$. [Witness construction](witness-product-characters.md#the-witness-distribution)

For a fixed $h$, take any $k$ fixed rows with $p_i\ge\rho H\log H$ and $p_i\nmid h$, and prescribe a bin for each. If $U$ is the product of the varied witnesses, the event of all $k$ constraints is $F(U)=1$ for the product $F$ of their bin functions. For a character $\chi$ on the product of the $k$ unit groups, write $z(\chi)$ for its mean on the candidate primes. The distinct-subset bound is $|\mathbb E\chi(U)|\le C_0^s(|z(\chi)|^s+(s/P)^{s/2})$. On a fixed support of $t\ge1$ nonprincipal components, the sum of $|z(\chi)|^{4t}$ is at most $2(CkL)^{2t}$. [Character moments](witness-product-characters.md#character-moments-for-products-of-distinct-primes)

Expand $\mathbb E F(U)$ in multiplicative characters. Hölder on a support of size $t$ bounds the contribution from $|z(\chi)|^s$ by the fourth norm of the corresponding coefficients times $(2(CkL)^{2t})^{3/4}$, since $4s/3\ge4t$. The coefficient norm is at most $(C/D)^{k-t}(C(HD)^{-1/2}L^{-1/4})^t$, by factoring across rows. Sum over supports, include the principal term and $C_0^s$, and obtain a bound of

```math
\left(C_1(D^{-1}+k^{3/2}(HD)^{-1/2}L^{5/4})\right)^k .
```

For the contribution from $(s/P)^{s/2}$, Cauchy–Schwarz and Parseval give $\sum_\chi|\widehat F(\chi)|\le(CB/\sqrt D)^k$, because $F$ is an indicator of mean at most $(C/D)^k$. This contribution is at most $(C_2 k^2 L/(H\sqrt D))^k$. At the chosen $D$ and $k$, the first base is $O(D^{-1}+b^{3/2})$ and the second tends to zero.

Take $\rho=1/1000$. For every $h\le K=\lfloor e^{20k}\rfloor$, the number of rows excluded from the preceding count is less than $H/20$ for large $H$. At most $2\rho H$ fixed primes are below the cutoff, at most $2\log K/\log H$ divide $h$, and $s=o(H)$ are varying rows. A bin containing at least $H/10$ phases therefore supplies at least $\binom{\lfloor H/20\rfloor}{k}$ eligible row subsets. Summing over bins and row subsets and dividing by this quantity multiplies the prescribed-bin bound by at most $D\cdot40^k$. Choose $b$ so small that the probability of a heavy bin at a given frequency is at most $2D e^{-23k}$ for large $H$. The union over $h\le K$ costs $o(1)$ of the witness sets.

Choose one of the remaining sets of witnesses. By the separated-pair bound its CRT measure satisfies $|\widehat\mu(h)|\le \exp(-c_2H^3/D^2)$ for $1\le h\le K$. Since $H^3/D^2\asymp (H/L)^{5/7}$, decreasing $b$ by an absolute constant ensures $c_2H^3/D^2\ge40k$. Erdős–Turán gives discrepancy $O(e^{-20k})$. A sufficiently long arc of length $O(e^{-20k})$ beginning at zero therefore contains $\gg m!e^{-20k}$ distinct CRT representatives. All are nonzero, because every large-witness residue specifies a nonzero offset smaller than its square modulus. Their actual positive starts are at most

```math
O(M e^{-20k})
\le M_{\min}(H)\exp\bigl(-(20-8\log4)k+O(1)\bigr).
```

This proves both assertions. The logarithm of the saving is smaller than the $H\log H$ scale of the constant in Erdős #208. [Erdős–Turán inequality](https://public.websites.umich.edu/hlm/math775/ch16.pdf#page=6) · [First-moment scale](https://arxiv.org/html/2609.09221v4#S5)

The [exact arithmetic diagnostic](check_narrow_phase_bins.py) checks the dense offset shifts, the bin grouping, and the power balances. The [lattice diagnostic](check_witness_product_fourth_moment.py) includes intervals shorter than $p$.
