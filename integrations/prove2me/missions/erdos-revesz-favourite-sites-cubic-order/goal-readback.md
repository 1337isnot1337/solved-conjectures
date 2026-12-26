# Growth of the number of distinct favourite sites

Let $`\mathbb N_0=\{0,1,2,\ldots\}`$ and equip
$`\Omega=\{\mathrm{false},\mathrm{true}\}^{\mathbb N_0}`$ with the product
$\sigma$-algebra and the probability measure $\mathbb P$ of independent fair
bits. For each path $\omega$, start at $S_0=0$ and, for each $i\in\mathbb N_0$,
set $S_{i+1}=S_i+1$ if $\omega_i$ is true and $S_{i+1}=S_i-1$ otherwise.
For every $n\in\mathbb N_0$ and $x\in\mathbb Z$, let
```math
L_n(x)=\#\{k\in\mathbb N_0:k\le n,\ S_k=x\},
\qquad
F_n=\{x\in\mathbb Z:L_n(x)=\max_{y\in\mathbb Z}L_n(y)\}.
```
Only finitely many sites have positive local time, and $L_n(0)\ge 1$.
Thus the maximum exists and all ties count. Write
```math
D_n(\omega)=\#\bigcup_{k=0}^{n}F_k.
```
A site counts once, however often it has been a favourite. In particular,
$`F_0=\{0\}`$ and $D_0=1$. Regard the counts as real numbers in the statements
below, and let $\log$ denote the natural logarithm.

The claim is the conjunction of the following four assertions.

**1.** For every $n\in\mathbb N_0$, the function $\omega\mapsto D_n(\omega)$
is integrable with respect to $\mathbb P$. It is almost everywhere
strongly measurable and $`\int_\Omega |D_n|\,d\mathbb P<\infty`$.

**2.** There exist real constants $a>0$ and $b>0$ and an integer $N\ge 3$ such
that for every integer $n\ge N$,
```math
a(\log n)^3\le \int_\Omega D_n(\omega)\,d\mathbb P(\omega)
\le b(\log n)^3.
```
The threshold is deterministic. The statement allows $a=b$.

**3.** There exist real constants $0<c<C$ such that for $\mathbb P$-almost
every $\omega$ there exists an integer $N(\omega)\ge 3$ for which every
integer $n\ge N(\omega)$ satisfies
```math
c(\log n)^3\le D_n(\omega)\le C(\log n)^3.
```
The same $c,C$ work for almost all paths. The threshold may depend on
the path, and these constants need not coincide with the bounds in mean.

**4.** For $\mathbb P$-almost every $\omega$,
```math
\lim_{\substack{n\to\infty\\ n\in\mathbb N_0}}
\frac{\log D_n(\omega)}{\log(\log n)}=3.
```
On each such path, for every real $\varepsilon>0$ there is an integer
$m\ge 3$ such that for every integer $n\ge m$ the displayed quotient
differs from $3$ by less than $\varepsilon$ in absolute value.

The two almost-sure assertions may be taken on the intersection of their
full-measure sets. The numerator is defined in the ordinary sense for all
$n$ since $D_n\ge 1$. For $n\ge 3$ the denominator is strictly positive.
With the conventions $\log 0=0$ and division by zero equal to zero, the
quotient at $n=0,1$ is zero. At $n=2$ the denominator is negative. These
initial terms have no effect on the limit.
