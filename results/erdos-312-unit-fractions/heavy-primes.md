# How small must the primes be in a counterexample to Erdős 312?

**Partial result, 12 December 2026.** For a finite multiset $\mathcal A$ of positive integers put
```math
 K=\sum_{n\in\mathcal A}\frac1n,\qquad
 \Delta=1-\max_{S\subseteq\mathcal A,\ \sum_{n\in S}1/n\le 1}\sum_{n\in S}\frac1n .
```
Submultisets respect multiplicities. Let $P(L)$ count the **distinct** primes below $e^L$ that divide any member of $\mathcal A$. All logarithms are natural.

**Theorem.** If $\Delta>0$ and $x=\max(x_0,\log(1/\Delta))$ for a sufficiently large absolute $x_0$, then for every $L>0$,
```math
 K \le P(L)+ C\left(x+\frac{x^2}{L^2}\right)
 \tag{1}
```
with an absolute $C$. In particular, for large $K$, if $P(L)\le K/2$ then
```math
 \Delta\le \exp\left(-c\min(K,L\sqrt K)\right).
```
Thus the requested linear exponent holds whenever $P(\sqrt K)\le K/2$. The denominators may be composite and their multiplicities arbitrary. At $L=\log(K/2)$ one recovers the [previous general bound](prime-spectrum.md).

A second conclusion below is a product bound for the heavy primes after compression. It needs an additional probability law because the number of available primes can be smaller than the logarithm of the inverse gap. This builds on [Korsky, v2](https://arxiv.org/pdf/2607.04157v2) and the repository's prime argument. It does not settle [the unrestricted question](https://www.erdosproblems.com/312). The [1980 source, p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=36) asks for a strict gap inequality, obtained from an exponential upper bound by reducing its constant.

## A uniform estimate for the heavy primes

Apply the [compression and composite estimate](frequency-count.md#consequences-for-the-question) to the remainder after removing an optimal subsum. The resulting denominators are below $e^x$, each prime $p$ occurs fewer than $p$ times, and all compressed subsums lift. The only contribution outside an $O(x)$ bound comes from the set
```math
 \mathcal H=\{p\text{ prime}:m_p/p>(\log p)/x\}
```
where $m_p$ is the compressed multiplicity. We prove
```math
 \#\{p\in\mathcal H:\log p\ge L\}\ll(x/L)^2
 \qquad (16\log x\le L\le x).
 \tag{2}
```

Write $D=x/L\ge1$, $N=e^x$, $s=AD$, where $A$ is a sufficiently large absolute constant. Suppose that we can choose a set $\mathcal P$ of
```math
 T=\lceil C_0 A D^2\rceil
```
such primes. Choose a large absolute $C_0$ first, then $A$, then $x_0$. In particular $T\le x^3$ and $p\ge x^{16}$ throughout. Put $`H_*=\exp(L/2)`$.

### Packing over an exponential range of scales

For $r_p(z)=z-p\lfloor z/p+1/2\rfloor$, set
```math
 \mathcal B(H)=\{0\le z\le N^3:
  \#\{p\in\mathcal P:|r_p(z)|\le H\}\ge T/2\}.
```
Here are the changes to [the packing proof, Section 1](prime-spectrum.md#1-packing-almost-simultaneous-residues). The same sampling and volume bounds give
```math
 |\mathcal B(H)|\le 4s\exp(C_1 D\log(2+H/s))
 \qquad(s\le H\le 2H_*).
 \tag{3}
```

**Separation.** A positive integer at most $2N^3$ has at most $4D$ different prime divisors of size at least $e^L$, by taking their product. At most $(2s+1)4D$ primes can therefore have residue difference at most $s$ in absolute value for any two frequencies separated by more than $2s$. Increasing $C_0$ makes this at most $2^{-12}T$. The same count shows that for $0<\kappa<1$ and $2\kappa s\le z\le N^3$ at least half the primes have $|r_p(z)|\ge\kappa s$.

**Rank.** Put $k=\lceil32D\rceil$. For any sampled rows and retained columns in that proof the absolute value of each integral quotient minor of order $k$ is at most
```math
 (1+kN^3)(\sqrt k\,H e^{-L})^k
 \le (1+kN^3)e^{-kL/4}\lt 1 .
```
Indeed $k\le33x$, $H\le2e^{L/2}$ and $L\ge16\log x$. Thus the residue matrix has rank at most $k\le33D$. These are the only two inputs involving the prime size or maximum scale in the packing argument.

### An independent uniform choice at every prime

A final scale of order $x$ with a fixed share of the mean in [the earlier mixture](prime-spectrum.md#2-a-subsum-using-several-scales) would require activation probabilities of order $x/T$, possibly much larger than one. Instead take all random variables at different primes independent. At each prime choose two independent numbers of copies $V_p,W_p$.

Take $V_p$ uniform on $0,\ldots,\lfloor p/T\rfloor$. Let $\mu=\sum_p\mathbb E V_p/p\le1/2$. Use the scales $s_j=2^js$ through the first $s_J\ge T/64$, so $J\ge1$ and $s_J\lt T/32$. Set $b_j=(j+1)2^{-j}/8$ and add the remaining mass to $b_J$ so that $\sum b_j=1$. In particular $b_J\ge1/2$. Put
```math
 u_{pj}=\lfloor p/s_j\rfloor,\qquad
 G_j=\sum_{p\in\mathcal P}u_{pj}/p,\qquad
 \theta_j=2(1-\mu)b_j/G_j .
```
With probability $\theta_j$ take $W_p$ uniform on $0,\ldots,u_{pj}$. Use at most one scale, taking zero with the remaining probability. Since $T/(2s_j)\le G_j\le T/s_j$,
```math
 b_js_j/T\le\theta_j\le4b_js_j/T,\qquad
 \sum_j\theta_j\le4s_J/T\lt1/2 .
```
Every outcome uses at most $p/T+p/s\le p/D\lt m_p$ copies. The sum $Y=\sum_p(V_p+W_p)/p$ has mean one and variance $\sigma^2\asymp1/s$. Indeed each summand is in $[0,2/s]$ and the conditional variances from scale zero contribute $\gg T\theta_0/s^2\gg1/s$.

### Fourier integral

Write $\psi(t)=\mathbb E\exp(it(Y-1))$ and $z=|t|/(2\pi)$. As in [the weighted frequency test](frequency-count.md#a-weighted-frequency-test), there is an absolute $\eta>0$ such that
```math
 |\psi(t)-e^{-\sigma^2t^2/2}|\ll |t|^3 s^{-2}e^{-c_1t^2/s}
 \qquad (|t|\le\eta s).
```
This uses only the summand and variance bounds. The integral of this error is $O(1)$. We bound the remaining integral of $|\psi|$ through $N^3$ by an absolute constant, uniformly even for bounded $D$.

Fix $0<\kappa<\min(1,\eta/(4\pi))$. In the range $\eta s\le|t|\le N^3$, choose the last $i\le J$ for which at least half the primes have $|r_p(z)|\ge\kappa s_i$. Such $i$ exists by separation. The $W_p$ factors alone, by [the mixture bound (5)](prime-spectrum.md#2-a-subsum-using-several-scales), give
```math
 |\psi(t)|\le e^{-c_2T\theta_i}\le e^{-c_2b_i s_i}.
```

**Case one.** For $i\lt J$, $z\in\mathcal B(s_{i+1})$. By (3) the integral over these cases is at most a constant times $\sum_{i\ge0}s\exp(C_2(i+1)D-c_3(i+1)s)$. This is bounded for sufficiently large $A$.

**Case two.** For $i=J$ in $\mathcal B(T)$, the integral is $O(s\exp(C_1 D\log(2+T/s)-c_4 T))$. This is bounded as $T/s\asymp C_0D$ and $T\ge C_0 A D^2$.

**Case three.** Outside $\mathcal B(T)$ we use the $V_p$ factors. For $r_p(z)\ne0$, the geometric sum and $|\sin(\pi z/p)|\ge 2|r_p(z)|/p$ give a factor of modulus at most $T/(2|r_p(z)|)$. For $`H=2^jT\lt H_*`$, denote the integral with $z\in\mathcal B(2H)\setminus\mathcal B(H)$ by $I_j$. Thus
```math
 I_j\ll s\exp\left(C_1D\log(2+2H/s)-\tfrac T2(j+1)\log 2\right).
```
The sum is bounded since $\log(2+2H/s)\ll j+1+\log(2+C_0D)$ and $A$ can be chosen large independently of $D$.

**Tail.** Outside $`\mathcal B(H_*)`$ the modulus is at most $`(T/(2H_*))^{T/2}\le e^{-TL/8}`$, by $T\le x^3$ and $L\ge16\log x$. This covers any remaining region, and $TL\ge C_0 A x$ dominates the interval length on the logarithmic scale.

Thus for the tent $g(y)=\max(0,1-2|y+1/2|)$ and $Z$ Gaussian with mean one and variance $\sigma^2$, the same Fourier inversion gives
```math
 \mathbb E g(N(Y-1))=\mathbb E g(N(Z-1))+O(1/N).
```
Indeed the discarded tails cost $O(N^{-2})$ for the tent transform beyond $N^3$ and $`O(\sqrt s\,e^{-c_5s}/N)`$ for the Gaussian beyond $\eta s$. The Gaussian expectation is $\gg\sqrt s/N$ since $s\le Ax\ll N$. All constants in the error and lower bound can be taken absolute once $C_0$ is fixed and $A$ is above an absolute threshold. Take $A$ large enough that $s\ge A$ makes the expectation positive. The resulting subsum lies strictly between $1-1/N$ and $1$, contradicting the definition of $\Delta$. This proves (2).

## Product bound and the remaining obstruction

The [previous proof, Section 4](prime-spectrum.md#4-assembling-the-estimate) also gives $`\#\mathcal H\ll(x/\log x)^2`$, including the primes below $x^{7/4}$ by their number. Integrating (2) above $16\log x$ and using the total count below it gives
```math
 \sum_{p\in\mathcal H}\log p
  =\int_0^x\#\{p\in\mathcal H:\log p\ge L\}\,dL
  \ll x^2/\log x .
```
This saves a factor of $\log x$ over the earlier product estimate.

For (1), each compressed heavy prime below $e^L$ costs less than one unit of mass, and divides some original denominator. The remaining heavy primes cost $O(x^2/L^2)$ by (2), by the total count when $L\lt16\log x$, or by absence when $L>x$. Adding the other contributions proves (1). If $P(L)\le K/2$ then either $x\gg K$ or $x\gg L\sqrt K$. When the minimum is bounded by a constant depending on $x_0$, reduce $c$ and use $\Delta\le1/2$ for $K>1$.

In particular a sequence violating every linear exponent must, along a subsequence with $x=o(K)$, have at least $(1-o(1))K$ distinct prime divisors below $e^{\epsilon\sqrt K}$ for **each fixed** $\epsilon>0$. No argument here rules out that case. The [finite check](check_heavy.py) verifies the two independent choices, checking legal counts, mean one and variance bounds by exact arithmetic for 257, 512 and 1,027 primes. It tests the probability laws at finite parameters, outside the asymptotic size requirements of the packing argument. The proof of the uniform bound is analytic. No independent review. A [partial Lean formalization](FORMALIZATION.md) derives the theorem from the analytic estimates, which it assumes.

A related inverse-sieve statement is [Croot, Mao and Yip, Theorem 1.3](https://arxiv.org/pdf/2510.08862v2#page=3). It gives an interval when all prime constraints hold and there are sufficiently many primes relative to the interval length. Here the intermediate levels can have only a half-proportion of the constraints, varying with the frequency. We bound their measure by (3) and use geometric decay from every prime with a large residue. The [December 12 search](https://github.com/1337isnot1337/solved-conjectures/issues/1343#issuecomment-7647370933) and subsequent inverse-sieve searches found no matching general resolution. This was a bounded search.

[Source screen](prior-art.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1343#issuecomment-7647370933)
