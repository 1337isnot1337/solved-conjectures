# A weighted spanning-tree bound with vertex parameters

Here is the proof of (3) in the [main argument](README.md). It is independent of the estimates for orientations.

Let $H$ be a connected cubic graph, with $n$ vertices and positive edge weights $w_e\in[1/3,3]$. Put $\tau(H,w)=\sum_B\prod_{e\in B} w_e$, summing over spanning trees. A bundle of size $k$ contributes weight $k$ if the core edge is used and one otherwise. A path of length $\ell$ contributes weight one if used in full and $\ell$ otherwise, since precisely one edge must then be omitted. Full paths and selected bundle edges project to a core spanning tree, and all the indicated choices lift such a tree. Consequently the capped graph has

```math
 T(G_0)=\tau(H,w)\prod_{e\in S} j_e.
```

This also shows separate affinity with nonnegative coefficients in each size before capping. We bound $\log\tau(H,w)$ by a vertex sum and a two-variable function on the edges.

## Incidence variables

Use directed edges $e=uv$ and write $\bar e=vu$. We first construct numbers $x_e\gt0$ satisfying

```math
 \sum_{e\text{ out of }u}x_e=1,\qquad
 r_e=1-x_e-x_{\bar e}\gt0.
 \tag{T1}
```

The construction will give, with $f(x)=-x\log x+(1-x)\log(1-x)$,

```math
 \log\tau(H,w)\le
 \sum_{uv\in E(H)}\big[
 f(x_{uv})+f(x_{vu})-r_{uv}\log r_{uv}
 +(x_{uv}+x_{vu})\log w_{uv}\big]+O(1).
 \tag{T2}
```

All edge sums in the bound take one term per **undirected** edge. The constant is absolute.

For $\mu=1/n$ and each directed edge $uv$, take positive messages $K_{uv}$ solving

```math
 K_{uv}=\mu+\sum_{z\sim u,\ z\ne v}
            \frac{w_{uz} K_{zu}}{w_{uz}+K_{zu}}.
```

Starting with all entries $1/3$ gives an increasing iteration since there are two terms each at least $1/6$. It is bounded above by $\mu+6$, so a solution follows by continuity. Put

```math
 d_u=\mu+\sum_{z\sim u}\frac{w_{uz}K_{zu}}{w_{uz}+K_{zu}},
 \qquad x_{uv}=\frac{w_{uv} K_{vu}}{d_u(w_{uv}+K_{vu})}.
```

For now the outgoing sum is $1-\mu/d_u$. On an edge abbreviate $x=x_{uv}$, $y=x_{vu}$, $w=w_{uv}$, $r=1-x-y$. Since $K_{uv}=d_u(1-x)$, substitution gives

```math
 x=\frac{w K_{vu}}{K_{uv}K_{vu}+w(K_{uv}+K_{vu})},
 \qquad
 d_u x(1-x)=w r=d_v y(1-y).
 \tag{T3}
```

In particular $r\gt0$. All $x,y,r$ are bounded below by absolute positive constants from the bounds on $K,w,\mu$.

## A determinant identity

Let $L$ be the weighted Laplacian. On the directed edges form the nonnegative matrix $B$ whose entry in row $e$ and column $h$ is $b_h=x_h/(1-x_{\bar h})$ when $h$ follows $e$ without immediately reversing it, zero otherwise. Then

```math
 \det(I-B)
 =\prod_{uv\in E(H)}(1-b_{uv}b_{vu})
   \frac{\det(L+\mu I)}{\prod_u d_u}.
 \tag{T4}
```

For a direct verification let $U_{e,u}$ mark the head of $e$ and $V_{e,u}$ its tail. Let $J$ reverse edges and $D$ be diagonal with entries $b_e$. Thus $I-B=I+JD-UV^T D$. Factor out $I+JD$ and use $\det(I-XY)=\det(I-YX)$. The first determinant is the product in (T4). In the remaining vertex matrix $I-V^TD(I+JD)^{-1}U$, inversion of the blocks of order two gives off-diagonal entries $-b_{uv}/(1-b_{uv}b_{vu})$ and diagonal entries $1+\sum_{v\sim u} b_{uv}b_{vu}/(1-b_{uv}b_{vu})$. By (T3),

```math
 \frac{b_{uv}}{1-b_{uv}b_{vu}}=\frac{x(1-x)}{r}=\frac{w}{d_u},
 \qquad
 \frac{b_{uv}b_{vu}}{1-b_{uv}b_{vu}}=\frac{xy}{r}=\frac{w}{d_u}-x.
```

Together with the outgoing sum this proves (T4).

The positive vector with entries $1-x_{\bar e}$ is strictly decreased coordinatewise by $B$, since the outgoing sum at every vertex is less than one. Thus the spectral radius is less than one by a diagonal scaling. In particular

```math
 \log\det(I-B)=-\sum_{k\ge1}\frac{\mathop{\mathrm{tr}}(B^k)}k\le0 .
```

The matrix-tree theorem gives $\det(L+\mu I)\ge\mu n\tau(H,w)=\tau(H,w)$ by expanding in the eigenvalues of $L$. Consequently (T4) implies

```math
 \log\tau(H,w)\le \sum_u\log d_u
 +\sum_{uv\in E(H)}\log\frac{(1-x)(1-y)}r .
```

The summand in (T2) is exactly

```math
 x\log d_u+y\log d_v+\log\frac{(1-x)(1-y)}r
```

by (T3). Replacing $1$ by $1-\mu/d_u$ as the coefficient of $\log d_u$ in the bound costs at most $O(n\mu)=O(1)$, since $d_u$ is bounded above and away from zero. Finally add $\mu/(3d_u)$ to each outgoing $x_{uv}$. This enforces (T1) and changes the right side by $O(1)$ because all the original $x,y,r$ stay away from zero. Here and in (T2) it suffices to consider all large $n$. This proves (T2).

## Bounding each edge

Attach arbitrary parameters $c_i,c_j\gt0$ to the two endpoints, where $i=a_u$ and $j=a_v$ in the application. Let $U=w/c_i$, $V=w/c_j$ and assume $|U-V|\lt1$. With $r=1-x-y$ as before, maximize

```math
 f(x)+f(y)-r\log r+(x+y)\log w
      -x(\log c_i-1)-y(\log c_j-1)
 \tag{T5}
```

over $x,y\gt0$, $x+y\lt1$. The Hessian has diagonal entries $-1/x+1/(1-x)-1/r$ and its analogue for $y$, and off-diagonal entries $-1/r$. The first diagonal entry is negative, and the determinant equals

```math
 \frac{r+2xy}{x(1-x)y(1-y)} .
```

Thus the function is strictly concave. Its stationary equations are $x(1-x)=Ur$ and $y(1-y)=Vr$. Put $h=(\sqrt{1+4UV}-1)/2$. Then $x=U-h$, $y=V-h$ solve both equations. They are positive since $|U-V|\lt1$ and $h(1+h)=UV$. Also $1+2h\gt U+V$ by squaring, so $r\gt0$.

At this maximum the value is $\log((1-x)(1-y)/r)+x+y$, which equals $M(w;i,j)$ because $xy=hr$. Summing the upper bound for (T5) and using (T1) gives (3). The [numerical comparisons](check.py) also verify $|U-V|\lt1$ for every edge type used.
