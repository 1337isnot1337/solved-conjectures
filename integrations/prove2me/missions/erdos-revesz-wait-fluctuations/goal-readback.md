# Gumbel and starvation limits

The statement of `Prove2MeErdosReveszNewSite.gumbel_and_starvation_limits` is as follows. Named functions, types and predicates retain their given meanings.

For every natural number $d$ and every witness $h_d$ that $3\le d$, set
```math
\begin{aligned}
\mu &= \mathop{\mathrm{walkLaw}}(d,h_d), &
q &= \mathop{\mathrm{containment}}(\mu),
\\ \rho(s)&=q(s)-q(s+1) \quad (s\in\mathbb N), &
\alpha &= (d-2)/d,
\\ c &= \frac{d-2}{2}\,\mathop{\mathrm{toReal}}\bigl(\mathop{\mathrm{volume}}(B_{\text{Space }d}(0,1))\bigr).
\end{aligned}
```
Here $B_{\text{Space }d}(0,1)$ is the open unit ball centered at zero in `Space d`, and $\rho$ denotes `rate`. Natural numbers start at zero and are cast to reals in real expressions. Every sequence limit below is along the natural numbers tending to infinity.

There exist three real numbers $g,\lambda,I$, a function $R:\mathbb N\to\mathbb R$, and a function $k:\mathbb R\to\mathbb N$ for which **all** the conditions below hold simultaneously. Use these same choices to define, for every $s,n\in\mathbb N$,
```math
u(s)=\frac{R(s)^2}{\alpha I},\qquad
B(n)=(d-2)^{2/(d-2)} I^{-1/\alpha}\mathop{\mathrm{waitScale}}(d,n),
```
where both powers in $B$ are real powers. For every $s\in\mathbb N$ and $\omega$ of type `Steps d`, write $`L_s(\omega)=\mathop{\mathrm{lifetime}}(\omega,s)`$ and put
```math
\begin{aligned}
T_s(\omega)&=\rho(s)L_s(\omega),
\\ N_s(\omega)&=g\rho(s)\,
\#\{\mathop{\mathrm{position}}(\omega,i):i\in\mathbb N,\ 0\le i\le L_s(\omega)\},
\\ Y_s(\omega)&=\left(T_s(\omega),\sqrt{\rho(s)}\,\cdot\mathop{\mathrm{asVector}}\bigl(\mathop{\mathrm{position}}(\omega,L_s(\omega))\bigr)\right).
\end{aligned}
```
The count in $N_s$ counts distinct values, including both endpoints of the index interval. The dot in $Y_s$ denotes scalar multiplication.

## Constants and functions

**1.** $g>0$, and the family indexed by $j\in\mathbb N$ with terms
$`\mathop{\mathrm{toReal}}(\mu\{\omega:\mathop{\mathrm{position}}(\omega,j)=0\})`$
has sum $g$ in the sense of `HasSum`.

**2.** $\lambda>0$ and $\lambda$ is the greatest lower bound of $`\mathop{\mathrm{ballEnergies}}(d)`$.

**3.** $I>0$ and $I$ is the least element of the set
```math
   \left\{2gc\,r^{d-2}+\frac{\lambda}{r^2}:r\in\mathbb R,\ r>0\right\}.
```
Thus this value must be attained. The exponent $d-2$ here is a natural number.

**4.** For every natural $s>0$, one has $\rho(s)>0$, $R(s)>1$ and $R(s)^d\log R(s)=s$.

**5.** For every real $v>0$, $k(v)$ is the least natural $s$ such that $s>0$ and $v\rho(s)\le 1$.

## Ratio limits

One has
```math
\frac{\rho(s)u(s)}{q(s)}\longrightarrow 1.
```
For every real $x$ and every function $t:\mathbb N\to\mathbb N$, if
```math
\frac{t(s)-s}{u(s)}\longrightarrow x,
```
where the subtraction takes place in $\mathbb R$, then both limits hold
```math
\frac{q(t(s))}{q(s)}\longrightarrow e^{-x},
\qquad
\frac{\rho(t(s))}{\rho(s)}\longrightarrow e^{-x}.
```

## Waiting sequences and maxima

For $\mu$-almost every $\omega$, both of the following hold for that same $\omega$.

For every natural $a\le 1$, the predicate $`\mathop{\mathrm{IsWaitSequence}}(\omega,a,\mathop{\mathrm{waitAt}}(\omega,a))`$ holds.

For every natural $s>0$ there exists a natural $j$ with $`s<\mathop{\mathrm{waitAt}}(\omega,0,j)`$.

For every natural $a\le 1$, that is, for each of $0$ and $1$, the following two instances of `GumbelLimits` hold. Each row gives the pair of arguments $Z,K$ in $`\mathop{\mathrm{GumbelLimits}}(\mu,Z,K,u,B,\alpha)`$, with $n\in\mathbb N$ and $\omega$ of type `Steps d`.

| $Z(n,\omega)$ cast to a real | $K(n)$ |
| --- | --- |
| $`\mathop{\mathrm{runningMax}}(a,\mathop{\mathrm{waitAt}}(\omega,a),n)`$ | $k(n)$ |
| $`\mathop{\mathrm{gapMax}}(\omega,a,n)`$ | $k(gn)$ |

## Remaining limits and measurability

Both $`\mathop{\mathrm{ExponentialLimits}}(\mu,T)`$ and $`\mathop{\mathrm{ExponentialLimits}}(\mu,N)`$ hold. For every natural $s>0$, $Y_s$ is measurable.

For every function $f:\mathbb R\times\text{Space }d\to\mathbb R$, if $f$ is continuous and there exists a real $C$ such that $|f(y)|\le C$ for every $y$ in its domain, then
```math
\int f(Y_s(\omega))\,d\mu(\omega)\longrightarrow \mathop{\mathrm{mixedMean}}(d,f).
```

Finally, writing $y_2$ for the second component of a pair $y$, the required moment predicate is
```math
\mathop{\mathrm{MomentLimits}}\left(
\mu,\ (s,\omega)\mapsto\|(Y_s(\omega))_2\|,
\ p\mapsto\mathop{\mathrm{mixedMean}}\bigl(d,y\mapsto\|y_2\|^p\bigr)
\right).
```
