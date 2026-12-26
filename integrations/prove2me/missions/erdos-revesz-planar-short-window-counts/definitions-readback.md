# A planar walk and counts of visited sites

## Paths and probability

Take $`\mathbb N=\{0,1,2,\ldots\}`$ and index the two coordinates of $\mathbb Z^2$ by $0$ and $1$. A path is an infinite sequence $`\omega=((A_k,B_k))_{k\in\mathbb N}`$ of pairs consisting of an axis and a Boolean. Use the product probability measure $\mathbb P$ under which the pairs are independent and each of the four pairs has probability $1/4$ at every step. Set $\sigma(\mathrm{true})=1$ and $\sigma(\mathrm{false})=-1$. With $e_i$ the unit vector on axis $i$, the position at time $n$ is

```math
S_n(\omega)=\sum_{k=0}^{n-1}\sigma(B_k)e_{A_k}.
```

The empty sum gives $S_0=(0,0)$. Step $k$ takes the walk from time $k$ to time $k+1$.

## Three counts

For $n,m\in\mathbb N$, write $`V[a,b]=\{S_j:a\le j\le b\}`$ and $`V(a,b]=\{S_j:a<j\le b\}`$, with integer times throughout. Define

```math
\begin{aligned}
F(n,m)&=\bigl|V(n,n+m]\setminus V[0,n]\bigr|,
\\ R(n,m)&=\bigl|V[n,n+m]\bigr|,
\\ L(n)&=\bigl|\{j:0\le j\le n,\ S_j=S_n\}\bigr|.
\end{aligned}
```

The fresh count $F$ counts each site reached in the next $m$ steps once if it was absent through time $n$. The window range $R$ counts distinct sites including the starting site of the window, even if visited earlier. In particular $F(n,0)=0$ and $R(n,0)=1$. The endpoint count $L$ counts times, including $n$ itself and also $0$ whenever $S_n=(0,0)$.

## Scales and convergence

For any $n,m\in\mathbb N$ and $u\in\mathbb R$, put

```math
\ell(n)=\log n,\qquad
h(n,u)=\left\lfloor\exp\!\left(u\sqrt{\ell(n)}\right)\right\rfloor,\qquad
C(n,m)=\log\bigl(1+F(n,m)\bigr).
```

Use natural logarithms of real arguments, with the convention $\log 0=0$. The floor is a nonnegative integer and the count is converted to a real before taking the logarithm.

For a set of paths, use the real value of its measure under $\mathbb P$. A sequence of real functions $X_k$ on paths vanishes in probability if for every real $\varepsilon>0$,

```math
\lim_{k\to\infty}\mathbb P\{\omega:|X_k(\omega)|>\varepsilon\}=0
```

along the natural numbers. This definition imposes no separate measurability hypothesis on the functions.

## A mixed normal mean

For $f:\mathbb R^2\to\mathbb R$, define the iterated Lebesgue integral

```math
M(f)=\int_{(0,\infty)} e^{-x}
\left(\int_{\mathbb R} f\bigl(x,\sqrt{2x}\,z\bigr)
\frac{e^{-z^2/2}}{\sqrt{2\pi}}\,dz\right)dx.
```

The inner integral is taken first. Each integral has value zero by convention if its integrand is not integrable on the indicated domain. For integrable test functions under the resulting law, this is $`\mathbb E[f(E,\sqrt{2E}\,Z)]`$, where $E$ is exponential of rate one and $Z$ is an independent standard normal.
