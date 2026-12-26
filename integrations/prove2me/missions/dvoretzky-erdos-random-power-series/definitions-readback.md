# D1 · Definitions in `Prove2MeDvoretzkyErdosSeries`

Use $`\mathbb N=\{0,1,2,\ldots\}`$. The index $k$ labels term number $n=k+1$.

**`fairBits`** is the countable product probability measure on $`\Omega=\{\mathrm{false},\mathrm{true}\}^{\mathbb N}`$. Each discrete factor gives probability $1/2$ to each Boolean value. The coordinates are independent.

For any $b\colon\mathbb N\to\mathbb R$ and $k\in\mathbb N$, **`prefixEnergy`** is
```math
E_b(k)=\sum_{j=0}^{k} b(j)^2.
```
The current term is included. **`sublogEnergy`** holds for $b$ precisely when for every real $\varepsilon>0$ there exists $K\in\mathbb N$ such that for every $k\in\mathbb N$ with $k\ge K$ and $b(k)\ne 0$,
```math
E_b(k)\le \varepsilon\,\log\!\left(\frac{1}{b(k)}\right).
```
Zero terms are skipped in testing this inequality. Nonnegativity and convergence to zero are not part of the predicate. The logarithm is Lean's real natural logarithm, equal to $\ln |x|$ at nonzero $x$ and $0$ at zero.

For any $c\colon\mathbb N\to\mathbb R$ and $k\in\mathbb N$, **`majorant`** is the nonnegative square root
```math
M_c(k)=\sqrt{c(k)^2+\frac{1}{(k+1)\log(k+2)}}.
```
The arithmetic under the radical is real. **`positivePowers`** maps each $k\in\mathbb N$ to the integer $k+1$.

For $a\colon\mathbb N\to\mathbb C$, $f\colon\mathbb N\to\mathbb Z$ and $\omega\in\Omega$, put $s_k(\omega)=+1$ if $\omega(k)=\mathrm{true}$ and $s_k(\omega)=-1$ otherwise. For $u\in\mathbb C$ and $N\in\mathbb N$ put
```math
S_N(u)=\sum_{0\le k\lt N}s_k(\omega)\,a(k)\,u^{f(k)}.
```
The signs are complex scalars, the powers are integer powers, and $S_0(u)=0$.

**`fullFibers`** holds for $(a,f,\omega)$ precisely when for every $w\in\mathbb C$, every $z\in\mathbb C$ with $|z|=1$, and every real $r>0$,
```math
\dim_{\mathrm H}
\left\{u\in\mathbb C\ \middle|\ |u|=1,\quad |u-z|\lt r,\quad
\lim_{N\to\infty}S_N(u)=w\right\}=1.
```
Here $\dim_{\mathrm H}$ denotes Hausdorff dimension in the usual complex metric. The ball is open. The limit means convergence in $\mathbb C$ along all natural $N$ tending to infinity, with terms in their given order.
