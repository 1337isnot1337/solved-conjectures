# A component-size interpolation on locally tree-like graphs

The proof uses independent edge retention with probability $p$. A factor $1+c z^s$ is assigned to each component of order $s$. For fixed $z\lt1$, a component reaching a distant vertex has a factor exponentially close to one. The point of the argument below is to exploit this fact **without** summing errors over a full layer of a growing tree.

## Statement

Let $d\ge2$ be fixed. Let $G$ run along a sequence of finite simple $d$-regular graphs, with $n=|V|\to\infty$, having $o(n)$ cycles of length at most $L$ for every fixed $L$. Write $\mathcal C(A)$ for the components of $(V,A)$, including isolates. Fix $0\lt p\lt1$, put $b=1-p$, and take $-1\le c\le1$. For $0\le z\lt1$ define

```math
 W_G(z)=\mathbb E_p\prod_{X\in\mathcal C(A)}(1+c z^{|X|}),
```

where edges belong to $A$ independently with probability $p$. Use the functions

```math
\begin{aligned}
 D(t)&=1+bc t,& N(t)&=b+(bc+p)t,
 \\ f(t)&=N(t)/D(t),&
 E(t)&=D(t)+c t N(t)=b(1+c t)^2+p(1+c t^2).
\end{aligned}
```

There is a unique $r=r(z)\in[0,1]$ satisfying $r=z f(r)^{d-1}$. We prove

```math
 \lim_{n\to\infty}\frac1n\log W_G(z)
 =\log\frac{D(r)^d+c z N(r)^d}{E(r)^{d/2}}.
 \tag{1}
```

Only $r\le z\lt1$ enters the right side. In particular $E(r)\gt0$, even when $c=-1$. There is no connectivity or expansion assumption on $G$.

## A recursion with an error tending to zero

Fix $0\lt z\lt1$ for now. We allow auxiliary graphs $H$ of maximum degree at most $d$. To specify the boundary conditions, mark any set of vertices. For each nonempty connected vertex set $X$ let its factor be $g_X=1+a_X z^{|X|}$, with

```math
 -1\le a_X\le 1+p/b,\qquad
 a_X=c\ \text{if }X\text{ contains no mark}.
```

The coefficients may depend arbitrarily on the set $X$ within these rules. In particular the factor need not split over different marks.

At a vertex $v$ define $W_i(H,v)$, for $i=0,1$, by using the factor $z^{i|X|}$ on its component in place of $g_X$, retaining all the other factors and the independent edge law. Put

```math
 \rho(H,v)=W_1(H,v)/W_0(H,v).
```

This ratio lies in $[0,z]$ by comparing each configuration separately.

Suppose the radius-$`L`$ ball about $v$ in $H$ is a tree and contains no mark. Write $u_1,\ldots,u_k$ for the neighbors of $v$. We claim that for some admissible coefficients on $H-v$ for each $j$, with new marks allowed only at the *other* neighbors, we have

```math
 \rho(H,v)=z\prod_{j=1}^k f\big(\rho(H-v,u_j)\big)+O(z^L).
 \tag{2}
```

The constant here and below may depend on $d,p,c,z$, but is independent of $H,L$ and all the exterior data. The different ratios on the right may have different coefficients. No independence of those branches in $H-v$ is assumed.

**Delete the vertex.** Condition on the edges retained in $H-v$. Let $X$ be a component there, of order $s$, containing $h$ of the $k$ neighbors. The $h$ edges joining $v$ to $X$ are all absent with probability $b^h$. If at least one is present, $X$ joins the distinguished component. Thus the factors to use in computing $W_0$ and $W_1$ are respectively

```math
 b^h g_X+1-b^h,\qquad b^h g_X+(1-b^h)z^s.
```

The latter product also has an overall factor $z$ for $v$ itself. Pull $b^h$ out of the second factor, giving $b^k$ in total. The two coefficients of $z^s$ in the resulting factors are

```math
 b^h a_X,\qquad a_X+b^{-h}-1.
 \tag{3}
```

When $h=0$ both are the old $a_X$. When $h=1$ and $X$ contains no old mark, they are

```math
 a_0=bc,\qquad a_1=c+p/b.
```

Both are admissible. For **every** $X$ with $h\ge1$ replace the coefficients (3) by $a_0,a_1$ respectively. This costs a factor $\exp(O(z^L))$ in each of the two expectations. Indeed any affected $X$ either reaches an old mark or joins two neighbors by a path avoiding $v$. In the first case $s\ge L$ by the distance to the mark. In the second a path with $s\lt L$ would lie in the tree ball and create a cycle. The coefficients before and after replacement are bounded in absolute value by a constant since $h\le d$, and all factors are at least $1-z$. Hence the absolute log error is $O(z^L)$ per affected component and there are at most $k$ of them in any configuration.

**Change one neighbor at a time.** In $H-v$ let $U_j$ be the expectation with coefficient $a_1$ on any component meeting the first $j$ neighbors, $a_0$ on any other component meeting the neighbors, and the old coefficient on all others. By the preceding computation

```math
 \rho(H,v)=z b^k\frac{U_k}{U_0}\exp(O(z^L)).
```

For $U_j/U_{j-1}$, give the component of $u_j$ coefficient $a_1$ in the numerator and $a_0$ in the denominator, even if it meets an earlier neighbor. This last change again costs $\exp(O(z^L))$ by the two-neighbor bound. All other components have identical coefficients in the numerator and denominator. They use the old marks and the other $k-1$ neighbors as new marks. They specify an admissible system by choosing, for example, coefficient $c$ on sets containing $u_j$, since this choice disappears in $W_i(H-v,u_j)$. Therefore, with $\rho_j$ the corresponding distinguished ratio at $u_j$,

```math
 b\frac{U_j}{U_{j-1}}
 =b\frac{1+(c+p/b)\rho_j}{1+bc\rho_j}\exp(O(z^L))
 =f(\rho_j)\exp(O(z^L)).
```

This proves (2). In a radius-$`L`$ regular tree ball each new root has a regular forward tree ball of radius $L-1$ with no mark. This holds even if the remainder of the graph connects the outer branches. Thus the same argument may be iterated for a fixed number of levels.

## Uniqueness and convergence

On $[0,1]$ the map $f$ is increasing from $b$ to $1$, since $f'(t)=p(1+bc)/D(t)^2$. Set $k=d-1$. For $-1\le c\le0$, the map $t\mapsto z f(t)^k$ is convex, is positive at zero and takes value $z\lt1$ at one. Subtracting $t$ shows there is exactly one fixed point, with derivative of the map strictly less than one there.

For $0\lt c\le1$ consider $h(t)=t/f(t)^k$. The sign of its derivative is the sign of

```math
 D(t)N(t)-k p(1+bc)t.
 \tag{4}
```

This is a quadratic with positive constant and leading coefficients. The product of its roots is $1/(c(p+bc))\ge1$. So it has at most one root in $(0,1)$ and is positive at zero. In particular $h$ either increases or increases and then decreases to $h(1)=1$. It starts at zero, so $h(t)=z$ has a unique solution and $h'$ is positive there. This too gives a simple fixed point. The case $z=0$ is immediate.

Iteration of $t\mapsto z f(t)^k$ from zero and one therefore converges to the same $r$. Indeed both iterations are monotone, bounded and have fixed points as limits. It follows that whenever the radius of an unmarked regular tree ball tends to infinity around a root of degree $d$,

```math
 \rho(H,v)\longrightarrow z f(r)^d .
 \tag{5}
```

For detail, apply (2) through a **fixed** number $m$ of levels. All remaining ratios lie in $[0,1]$. Monotonicity bounds the result between the two tree iterations from zero and one, using $k$ children at nonroot vertices and $d$ at the root. For fixed $m$, all errors tend to zero as $L\to\infty$, since there are finitely many applications of continuous maps and each error is $O(z^{L-m})$. Now send $m$ to infinity. This proves (5) uniformly over the allowed exterior data.

## Integrating the component weights

Return to $G$ without marks. A component of order $s$ occurs at $s$ vertices, so differentiation gives

```math
 \frac1n\frac{d}{dz}\log W_G(z)
 =\frac1n\sum_v \frac{c}{z}\frac{\rho(G,v)}{1+c\rho(G,v)} .
 \tag{6}
```

For every fixed radius all but $o(n)$ vertices have regular tree balls, by the short-cycle hypothesis and bounded degree. Hence by (5) the right side tends to

```math
 \frac{c f(r)^d}{1+c z f(r)^d}.
 \tag{7}
```

For $0\lt z\le z_0\lt1$ the terms in (6) have absolute value at most $1/(1-z_0)$ because $\rho\le z$. Thus we can integrate from zero, where $W_G(0)=1$, by bounded convergence.

Here is the primitive. Put $B(t,z)=D(t)^d+c z N(t)^d$. At $t=r$ we have

```math
 B(r,z)=D(r)^{d-1}E(r),\qquad
 \partial_t B(r,z)=d c D(r)^{d-1}N(r),\qquad
 E'(r)=2c N(r).
```

These follow by substituting $z N(r)^{d-1}=r D(r)^{d-1}$. Thus the derivative in $t$ of $\log(B(t,z)/E(t)^{d/2})$ vanishes at $r$. The fixed point is differentiable for $0\lt z\lt1$ by simplicity. Consequently the total derivative of the right side of (1) is its partial derivative in $z$, exactly (7). As $z\to0$, $r\le z$ tends to zero and the logarithm tends to zero. This proves (1).
