# Walk, waiting times and scale

Write $`\mathbb N=\{0,1,2,\ldots\}`$. For $`d\in\mathbb N`$, let $`I_d=\{i\in\mathbb N:i<d\}`$. A site is an element of $`\mathbb Z^{I_d}`$, and a step sequence is an element of

```math
\Omega_d=(I_d\times\{\mathrm{false},\mathrm{true}\})^{\mathbb N}.
```

For $`d\ge3`$, give $`\Omega_d`$ the product probability law under which the pairs $`\omega_k=(A_k,B_k)`$ are independent and each of the $`2d`$ possible pairs has probability $`1/(2d)`$ at each time.

Let $`s(\mathrm{true})=1`$ and $`s(\mathrm{false})=-1`$. For any step sequence and any $`n\in\mathbb N`$, its position has coordinates

```math
X_n(\omega)_i=\sum_{0\le k\lt n}\mathbf 1_{\{A_k=i\}}s(B_k),
\qquad i\in I_d.
```

Thus $`X_0=0`$ and step $`k`$ takes the walk from time $`k`$ to time $`k+1`$.

For $`a\in\mathbb N`$, a function $`W:\mathbb N\to\mathbb N`$ is a waiting-time sequence for $`\omega`$ from $`a`$ if, for every integer $`j\ge a`$,

```math
W(j)=\min\{k\in\mathbb N:k>0,\ X_{j+k}(\omega)\notin\{X_t(\omega):a\le t\le j\}\}.
```

The set minimized over must be nonempty for every such $`j`$. If any of these sets is empty, no such sequence exists. Values of $`W`$ before $`a`$ are unrestricted. The comparison set includes both endpoints and ignores all visits before $`a`$.

For any function $`W:\mathbb N\to\mathbb N`$ and $`a,n\in\mathbb N`$, put

```math
M_a(W,n)=
\begin{cases}
\max_{a\le j\le n} W(j),&n\ge a,
\\ 0,&n\lt a.
\end{cases}
```

The bound $`n`$ applies only to starting times. A wait starting at $`j\le n`$ may end after $`n`$.

For $`d,n\in\mathbb N`$, the real scale is

```math
S_d(n)=\frac{(\log n)^{d/(d-2)}}{(\log(\log n))^{2/(d-2)}}.
```

All arithmetic here is real. Division by zero gives zero, $`\log 0=0`$, and $`\log x=\ln|x|`$ for $`x\ne0`$. For $`y\in\mathbb R`$, the power $`0^y`$ is one if $`y=0`$ and zero otherwise. For $`x<0`$, use $`x^y=|x|^y\cos(\pi y)`$. In particular, $`S_2(n)=1`$ for all $`n`$. For $`d\ge3`$, $`S_d(0)=S_d(1)=0`$, the inner value $`\log(\log 2)`$ is negative, and both bases are positive for $`n\ge3`$.
