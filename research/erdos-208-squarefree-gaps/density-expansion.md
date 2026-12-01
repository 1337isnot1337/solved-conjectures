# A higher-order expansion for the density of long runs

**Status:** Unconditional partial result for Erdős #208. The maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Let $\Delta_H$ denote the natural density of starts of length-$`H`$ runs without squarefree integers. Put $\alpha=6/\pi^2$ and $C_2=\alpha(1+\log(\pi^4/24))$. Then

```math
\begin{split}
\log\Delta_H={}&-\alpha H\log H-2\alpha H\log\log H+C_2H
\\ &-\frac{2\alpha H}{\log H}\bigl(\log\log H+\log(2\alpha/\pi)-1\bigr)
+O\!\left(\frac{H(\log\log H)^2}{(\log H)^2}\right).
\end{split}
```

The same expansion holds for the natural density of exact gaps of size $H+1$, with both endpoints squarefree. The first line is [Jiang's three-term theorem](https://arxiv.org/abs/2609.09221v4). The error here resolves the next two orders in the logarithm.

## Uniform small-square count

Fix arbitrary residues at primes up to $W\asymp\sqrt H$. Let $m$ be the number of survivors among $H$ consecutive offsets. Then

```math
m=\alpha H+O(H^{2/3})
```

uniformly over all the residues. Set $y=z=H^{1/3}$. First sieve the primes at most $y$. For each offset write $I_p$ for its indicator of lying in the forbidden residue modulo $p^2$. For squarefree products of these primes write $I_d=\prod_{p\mid d}I_p$. Expand $\prod_{p\le y}(1-I_p)$ and keep products $d\le z$. Group every omitted product by its shortest initial segment, in increasing prime order, whose product $a$ exceeds $z$. The grouped term for $a$ is $\mu(a)I_a\prod_{p\le y,\ p>P^+(a)}(1-I_p)$. Its absolute value is at most $I_a$, and every such $a$ lies in $(z,zy]$.

Here $P^+(a)$ is the largest prime in the initial segment. The CRT gives $\sum I_d=H/d^2+O(1)$, with summation over the offsets, for every fixed squarefree $d$ in the expansion. Thus the sum of the absolute remainder terms is $O(H/z+zy)$. The retained terms give $H\prod_{p\le y}(1-p^{-2})+O(H/z+z)$. Adding the primes between $y$ and $W$ changes the number by at most $H\sum_{p>y}p^{-2}+\pi(W)=O(H/y+\sqrt H)$. Together these give the estimate. The same argument yields $O(H^{2/3}+W)$ when $W\ge H^{1/3}$.

## Removing the phase from the saddle point

Choose $W\asymp\sqrt H$ with $W^2\ge H+1$. For each phase the [relative sieve formula](phase-density.md) gives conditional run density $(1+O(\log^{-2}H))F_m$, where $F_m=m!e_m$ and $e_m$ is the elementary symmetric function of $p^{-2}$ over $p>W$. Put $m_0=\lfloor\alpha H\rfloor$. The [coefficient ratio at the saddle](phase-density.md#coefficient-ratios-at-the-saddle-point) gives $\log(F_{m+1}/F_m)=O(\log H)$ throughout the phase range. Therefore averaging changes the log relative to the central value by at most $O(H^{2/3}\log H)$:

```math
\log\Delta_H=\log F_{m_0}+O(H^{2/3}\log H).
```

For exact gaps the same estimate holds because the fraction of phases where both endpoints survive is $\prod_{p\le W}(1-\nu_p/p^2)$ with $\nu_p\le2$, bounded below by an absolute positive constant. The phase formula for exact gaps applies on those phases.

## Expanding the saddle sums

Write $m=m_0$, $L=\log y$, where $y$ is the unique positive solution of $m=\sum_{p>W}(1+(p/y)^2)^{-1}$. Put $\Psi(y)=\sum_{p>W}\log(1+y^2/p^2)$ and $\ell=\log m$. The [coefficient identity](phase-density.md#coefficient-ratios-at-the-saddle-point) gives

```math
\log F_m=m\ell-m+\Psi(y)-2mL+O(\log m).
```

The prime number theorem with its usual logarithmic error savings gives, to the orders needed here,

```math
m=\frac{\pi y}{2L}\left(1+O(L^{-2})\right),\qquad
\Psi(y)=\frac{\pi y}{L}\left(1+L^{-1}+O(L^{-2})\right).
```

For the calculation, replace the prime sums by integrals against $du/\log u$ and use $u=yt$. On $y^{-1/2}\le t\le y^{1/2}$ expand $(L+\log t)^{-1}$ in powers of $\log t/L$. The outer tails contribute only $O(y^{1/2}\log y)$ before normalization, and omitting $p\le W$ costs $O(W\log y)$. The two Mellin integrals are

```math
\int_0^\infty\frac{t^s}{1+t^2}\,dt=\frac{\pi}{2\cos(\pi s/2)},\qquad
\int_0^\infty t^s\log(1+t^{-2})\,dt=\frac{\pi}{(1+s)\cos(\pi s/2)}
\quad(-1\lt s\lt1).
```

The second follows from the first by integration by parts. The zeroth and first moments are respectively $(\pi/2,0)$ and $(\pi,-\pi)$. All higher logarithmic moments are finite, so this step can be continued to any fixed order. The survivor error $O(H^{2/3}\log H)$ and the logarithmic coefficient error are smaller than $H/(\log H)^A$ for each fixed $A$.

With $a=\log(2/\pi)$ the saddle equation now gives

```math
L=\ell+\log\ell+a+\frac{\log\ell+a}{\ell}
+O\!\left(\frac{(\log\ell)^2}{\ell^2}\right),\qquad
\Psi(y)=2m+2m/L+O(m/L^2).
```

Substitution gives

```math
\log F_m=-m\ell-2m\log\ell+(1-2a)m
-\frac{2m}{\ell}(\log\ell+a-1)
+O\!\left(\frac{m(\log\ell)^2}{\ell^2}\right).
```

Putting $m=\lfloor\alpha H\rfloor$ proves the expansion. The [relative arithmetic theorem](finite-range-density.md) transfers it to the log of the actual finite count after adding $\log X$, when $H\sim c\log X/\log\log X$ and $\alpha c<(25+4\sqrt{10})/93$.

## First-moment prediction for the length

Let $`H_*(X)`$ be the largest integer $H$ with $X\Delta_H\ge1$. Write $T=\log X$, $\ell_X=\log\log X$, $v=\log\ell_X$ and $A=1+2\log(\pi/2)$. Inverting the expansion in $m=\alpha H$ gives

```math
H_*(X)=\frac{T}{\alpha\ell_X}\left(
1+\frac{A-v}{\ell_X}
+\frac{(A-v)^2+v+1}{\ell_X^2}
+O\!\left(\frac{v^3}{\ell_X^3}\right)\right).
```

For example, on substituting $m=(T/\ell_X)(1+u_1/\ell_X+u_2/\ell_X^2)$, the coefficients at orders $1/\ell_X$ and $1/\ell_X^2$ in $-\log F_m/T$ are $u_1+v-A$ and $u_2+u_1(v-A)+u_1+2a-2$. Setting them to zero gives the displayed coefficients. Monotonicity of $\Delta_H$ and the uniform expansion bound give the same estimate for the integer threshold. The prediction concerns natural density. Controlling the first actual representative at this scale remains open.

Run [the phase-density diagnostic](check_phase_density.py) for exact checks of the stopped expansion and the two inversion coefficients.
