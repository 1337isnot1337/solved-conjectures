# D1 · Blind English readback of the definitions

Namespace `Prove2MeErdosReveszCubeDeadlines`. Natural numbers include zero. Unless restricted below, the dimension $`d`$ is any natural number. Write $`I_d=\{0,\ldots,d-1\}`$. Natural numbers in real expressions are cast to reals. Logs are Lean's real natural logarithms, with $`\log 0=0`$ and $`\log x=\log|x|`$ for negative $`x`$. Division by zero in the reals returns zero.

## Walk and sets of sites

`Steps d` is the space of all sequences $`\omega:\mathbb N\to I_d\times\{\mathrm{false},\mathrm{true}\}`$. A `Site d` is a map $`I_d\to\mathbb Z`$. The space `Space d` is the real Euclidean space with coordinates indexed by $`I_d`$. The map `asVector` sends a site to its coordinatewise real embedding in that space.

For $`d\ge3`$, `walkLaw` is the infinite product measure on steps, with independent coordinates indexed by time. Each time has the uniform law on the $`2d`$ axis and Boolean pairs.

Write $`\omega(k)=(a_k,b_k)`$, with $`\sigma(\mathrm{true})=1`$ and $`\sigma(\mathrm{false})=-1`$. For every sequence and every natural $`n`$, `position` is the site
```math
  S_n(\omega)_i=\sum_{0\le k\lt n}\mathbf 1_{a_k=i}\,\sigma(b_k)\qquad(i\in I_d).
```
Thus $`S_0=0`$, and step $`k`$ takes the walk from time $`k`$ to time $`k+1`$.

`visited` is the finite set $`V_n=\{S_j:1\le j\le n\}`$ of distinct sites. It is empty for $`n=0`$. The origin counts only if visited at one of those positive times.

For any site $`z`$ and natural $`r`$, `cube` is
```math
  Q_r(z)=\{x\in\mathbb Z^{I_d}: z_i-r\le x_i\le z_i+r\text{ for every }i\in I_d\}.
```
Both endpoints are included in each coordinate, giving $`2r+1`$ integer choices per coordinate.

## Coverage and exponential bounds

For any measure $`\mu`$ on steps, natural $`r`$, predicate $`H`$ on natural times and starting site $`y`$, `coverProb` is
```math
\left(\mu\{\omega:\ \forall x\in Q_r(0),\ \exists j\in\mathbb N,\ H(j)\ \land\ y+S_j(\omega)=x\}\right).\mathrm{toReal}.
```
The visit time may depend on the site. Time zero is eligible exactly when $`H(0)`$ holds. The conversion gives the real value of a finite measure of the event and gives zero for infinite measure.

For natural $`d,r`$ and real $`u`$, `costScale` and `timeScale` respectively are
```math
K_d(r)=r^{d\mathbin{\dotminus}2}\log r,\qquad T_d(u)=u^d\log u,
```
where $`d\mathbin{\dotminus}2=\max(d-2,0)`$ is natural subtraction.

For any real-valued function $`p(r,y)`$ on natural radii and sites, and any real $`c`$, `HasLogCost p c` means that for every real $`\varepsilon>0`$ there is a natural $`R`$ such that for every natural $`r\ge R`$, both
```math
e^{-(c+\varepsilon)K_d(r)}\lt p(r,0)
\quad\text{and}\quad
\forall y\in\mathbb Z^{I_d},\quad p(r,y)\lt e^{-(c-\varepsilon)K_d(r)}.
```
The threshold applies simultaneously to all starting sites in the upper bound.

## Energies and real sets

For real $`s`$, `cubeEnergies d s` consists of exactly those real $`e`$ for which there exists a compactly supported real-valued $`C^1`$ function $`f`$ on the entire Euclidean space $`E=\mathrm{Space}\ d`$ satisfying
```math
\forall x\in E,\quad (\forall i\in I_d,\ |x_i|\le1)\ \Longrightarrow\ f(x)=1,
\qquad
e=\int_E\left(\frac{\|Df(x)\|_{\rm op}^2}{2d}+s f(x)^2\right)\,dx.
```
Here $`Df`$ is the real Fréchet derivative, its norm is the operator norm, and the integral uses Euclidean volume. The factor $`1/(2d)`$ applies only to the derivative term.

For any $`A:\mathbb R\to\mathbb R`$ and real $`\alpha`$,
```math
\mathrm{dualValues}(A,\alpha)=\{A(s)-s\alpha:s\in\mathbb R,\ s\ge0\},
\qquad
\mathrm{secantSlopes}(A)=\{(A(s)-A(0))/s:s\in\mathbb R,\ s>0\}.
```

## Radius scale and windows

For real $`a`$ and natural $`n`$, `radiusScale d a n` is
```math
B_d(a,n)=\mathop{\mathrm{Real.rpow}}\!\left(
\frac{(d-2)\log n}{a\log(\log n)},\ \frac{1}{d-2}\right).
```
Both occurrences of $`d-2`$ use real subtraction. The formula uses Lean's real power on its full domain, with no positivity or large-$`n`$ restriction in the definition.

For a sequence $`\omega`$ and natural $`n,w,r`$, `windowCentres` is the set $`C_{n,w,r}`$ of sites $`z\in V_n`$ for which there exist natural times $`i,j`$ with
```math
1\le i\le j\le n,\qquad j-i\le w,\qquad Q_r(z)\subseteq\{S_k:i\le k\le j\}.
```
The window includes both endpoints, can have $`i=j`$, and contains at most $`w+1`$ time indices. Each centre may use its own window.

The natural number `windowRadius` is
```math
R_{n,w}=\sup\{r\in\{0,\ldots,n\}:C_{n,w,r}\ne\varnothing\},
```
using zero for the empty supremum. The finite set `maxCentres` is $`M_{n,w}=C_{n,w,R_{n,w}}`$.

For any sequence $`\omega`$, real sequence $`b:\mathbb N\to\mathbb R`$, natural sequence $`w:\mathbb N\to\mathbb N`$ and real $`u`$, `WindowLimit ω b w u` is the conjunction of these two assertions.

**1.** As natural $`n\to\infty`$, the real ratios $`R_{n,w(n)}/b(n)`$ tend to $`u`$.

**2.** For every real $`\varepsilon>0`$ there is a natural $`N`$ such that for every natural $`n\ge N`$ and every $`z\in M_{n,w(n)}`$,
```math
   \left|\frac{\log(1+\|\mathrm{asVector}(z)\|_2)}{\log n}-\frac12\right|<\varepsilon.
```
The same threshold works for every maximizing centre at each such time.
