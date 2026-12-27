Let $`\mathbb N=\{0,1,\ldots\}`$. For $`d\in\mathbb N`$ put $`I_d=\{i\in\mathbb N:i<d\}`$, $`L_d=\mathbb Z^{I_d}`$, and $`E_d=\mathbb R^{I_d}`$ with the Euclidean norm. The step space is
```math
\Omega_d=(I_d\times\{\mathrm{false},\mathrm{true}\})^{\mathbb N}.
```
For $`d\ge3`$, let $`\mathbb P_d`$ be the countable product on $`\Omega_d`$ of the uniform probability measure on the $`2d`$ possible pairs.

For $`\omega=((i_k,b_k))_{k\ge0}\in\Omega_d`$, set $`\epsilon(\mathrm{true})=1`$, $`\epsilon(\mathrm{false})=-1`$. With $`e_i`$ the coordinate unit vectors, define for $`n\in\mathbb N`$
```math
S_n(\omega)=\sum_{0\le k\lt n}\epsilon(b_k)e_{i_k},
\qquad V_n(\omega)=\{S_k(\omega):1\le k\le n\}.
```
Thus $`S_0=0`$. The set $`V_n`$ counts distinct sites, including the origin only if visited at positive time through $`n`$. Suppress $`\omega`$ in the following pathwise definitions.

For $`z\in L_d`$ and $`r,n\in\mathbb N`$, let
```math
Q_r(z)=\prod_{i\in I_d}([z_i-r,z_i+r]\cap\mathbb Z),
\qquad C_n(r)=\{z\in V_n:Q_r(z)\subseteq V_n\}.
```
Put
```math
R_n=\max\bigl(\{0\}\cup\{r\in\mathbb N:r\le n,\ C_n(r)\ne\varnothing\}\bigr),
\qquad C_n^*=C_n(R_n).
```
In particular $`R_0=0`$ and $`C_0^*=\varnothing`$. The first attainment of threshold $`r`$ at time $`n`$ means
```math
n\ge1\quad\land\quad R_n\ge r\quad\land\quad
\forall k\in\mathbb N\ (1\le k\lt n\ \Longrightarrow\ R_k\lt r).
```

Write $`\iota(z)=(z_i)_{i\in I_d}\in E_d`$ for the real coordinate embedding. Define
```math
x_n(z)=(\sqrt n)^{-1}\iota(z),\qquad
H_n(z)=\{k\in\mathbb N:1\le k\le n,\ S_k\in Q_{R_n}(z)\},
\qquad
T_n(z)=
\begin{cases}
\min H_n(z)&H_n(z)\ne\varnothing,
\\ 0&H_n(z)=\varnothing.
\end{cases}
```
For any $`f:\mathbb R\times E_d\to\mathbb R`$, the average over distinct maximizing centres is
```math
A_n(f,\omega)=\frac{1}{|C_n^*|}
\sum_{z\in C_n^*} f\!\left(\frac{T_n(z)}{n},x_n(z)\right).
```
All quotients here are real, with the reciprocal of zero defined as zero.

Finally, let $`\nu_d=(\lambda|_{[0,1]})\otimes\gamma_d`$ on $`\mathbb R\times E_d`$, where $`\lambda`$ is Lebesgue measure and $`\gamma_d`$ is the standard Gaussian measure on $`E_d`$. Its two coordinates are independent.
