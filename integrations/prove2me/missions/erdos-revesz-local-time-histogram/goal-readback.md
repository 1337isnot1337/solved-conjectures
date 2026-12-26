# Almost sure lower limit of the scaled maximum multiplicity

Let $`\mathbb N=\{0,1,2,\ldots\}`$ and let
$`\Omega=\{\mathrm{false},\mathrm{true}\}^{\mathbb N}`$ carry the product
$\sigma$-algebra and the product probability measure $\mathbb P$ under which the coordinates are independent and each bit takes either value with probability $1/2$.

For $\omega\in\Omega$, set $S_0(\omega)=0$ and, for each $i\in\mathbb N$, put
```math
S_{i+1}(\omega)=S_i(\omega)+
\begin{cases}
1 & \text{if }\omega_i=\mathrm{true},
\\ -1 & \text{if }\omega_i=\mathrm{false}.
\end{cases}
```
For $n\in\mathbb N$ and $x\in\mathbb Z$, define
```math
\begin{aligned}
L_n(\omega,x)&=\#\{k\in\mathbb N:1\le k\le n,\ S_k(\omega)=x\},
\\ V_n(\omega)&=\{S_k(\omega):k\in\mathbb N,\ 1\le k\le n\},
\\ M_n(\omega)&=\max_{\substack{r\in\mathbb N\\1\le r\le n}}
\#\{x\in V_n(\omega):L_n(\omega,x)=r\}.
\end{aligned}
```
Time zero is excluded. The maximum counts distinct sites sharing a positive local time, with $M_0=0$ for the empty maximum. Define the real quantity
```math
A_n(\omega)=\frac{M_n(\omega)\,\log(\log n)}{\log n}
```
using natural logarithms and real arithmetic. The conventions $\log 0=0$ and $a/0=0$ extend the formula to $n=0,1$. Only $n\ge3$ occurs in the assertion.

**Theorem.** For $\mathbb P$-almost every $\omega\in\Omega$, for every real $\varepsilon>0$, both of the following hold.

**1.** There exists $N\in\mathbb N$ with $N\ge3$ such that for every $n\in\mathbb N$ with $n\ge N$,
```math
   \frac12-\varepsilon\lt A_n(\omega).
```

**2.** For every $N\in\mathbb N$ with $N\ge3$ there exists $n\in\mathbb N$ with $n\ge N$ such that
```math
   A_n(\omega)<\frac12+\varepsilon.
```

The same set of paths of probability one works for every positive $\varepsilon$. The threshold in the first assertion may depend on $\omega$ and $\varepsilon$, and the time in the second may also depend on the prescribed $N$. Equivalently,
```math
\liminf_{n\to\infty} A_n(\omega)=\frac12
\qquad\text{for }\mathbb P\text{-almost every }\omega.
```
