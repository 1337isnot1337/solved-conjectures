# When can a comparison tie infinitely often?

Let $X$ be any bounded integer-valued random variable. For independent copies $X_1,X_2,\ldots$, put

```math
 S_n=X_1+\cdots+X_n,\qquad T_n=\Pr(S_n>0)-\Pr(S_n\lt0).
```

**Theorem.** If $T_n=0$ for infinitely many positive integers $n$, then $X$ and $-X$ have the same distribution. In that case $T_n=0$ for every $n$. Otherwise $T_n$ has eventually constant nonzero sign on each residue class modulo the lattice span of $X$, with the constant-variable case understood separately.

For two dice take $X$ to be the difference of independent rolls. Even one pair cannot have infinitely many tied comparisons and a single strict comparison. This distinguishes the [finite realization of all partial tournaments](proof.md) from the infinitely recurrent version of Buhler, Graham and Hales's question. The latter is impossible for two or more dice. Their theorem for strict tournaments is unaffected.

The proof treats every order of the expansion at zero at once. The decisive step is to continue a local cancellation identity along the **positive real** axis of the generating function. The kernel at the two extremes then forces the residue to be special.

## Reduction to one integral

The cases of a constant variable and of a nonzero mean follow directly or from the law of large numbers. So assume the mean is zero and $X$ is nonconstant. Both signs occur. Let $h$ be the greatest common divisor of the differences of support points, let $a$ be one support point, and write

```math
 F(u)=\mathbb E e^{uX}.
```

Fix a residue class of $n$ modulo $h$, so that $b=na\bmod h$ is fixed in $[0,h-1]$. Use the kernel

```math
 K_b(u)=
 \begin{cases}
 h(e^{hu}+1)/(e^{hu}-1), & b=0,
 \\ 2h e^{(h-b)u}/(e^{hu}-1), & 0\lt b\lt h.
 \end{cases}
```

Both kernels have principal part $2/u$ at zero. We claim

```math
 T_n=\frac{1}{2\pi i}\mathop{\mathrm{PV}}\int_{-i\pi/h}^{i\pi/h} K_b(u)F(u)^n\,du. \qquad (1)
```

First use the full circle $-\pi\le\theta\le\pi$, $u=i\theta$, with kernel $(e^u+1)/(e^u-1)$. Its principal-value average against $e^{i\ell\theta}$ is $\mathrm{sgn}(\ell)$. Indeed it is $-i\cot(\theta/2)$, of average zero. For $\ell\ge1$ subtract 1 from $e^{i\ell\theta}$ before integrating, and expand the geometric sum. The constant term is 1. Reflection gives the negative indices. Applying this identity term by term yields $T_n$.

Fold the circle into $h$ arcs centered at the $`h`$th roots of unity. Write $\omega=e^{2\pi i/h}$ and $z=e^u$. The translates of $F^n$ acquire factors $\omega^{jb}$. Summing the translated kernels gives

```math
 \sum_{j=0}^{h-1}\omega^{jb}\frac{\omega^j z+1}{\omega^j z-1}=K_b(u).
```

For $|z|>1$ expand in negative powers of $z$. Only positive exponents of $z^{-1}$ congruent to $b$ survive, with an extra constant $h$ when $b=0$. The rational identity extends to the integration arc. This proves (1).

On the arc away from zero, $|F(i\theta)|\lt1$. Equality would require all the support phases to agree, hence $h\theta$ to be a multiple of $2\pi$. Consequently, outside any fixed small neighborhood of zero the integral is exponentially small.

## What vanishing would require

Near zero choose the analytic coordinate

```math
 w=u\sqrt{(F(u)-1)/u^2},\qquad u=s(w),
```

with the square root positive at zero, since $F''(0)>0$. Both maps have real Taylor coefficients and positive derivative at zero. Thus $F(s(w))=1+w^2$. Write

```math
 G(w)=K_b(s(w))s'(w)=\frac{2}{w}+\sum_{\ell\ge0}c_\ell w^\ell .
```

For some $0\lt\delta\lt1$ and $0\lt\rho\lt1$ we have

```math
 T_n=\frac{1}{2\pi}\mathop{\mathrm{PV}}\int_{-\delta}^{\delta}
      G(iy)(1-y^2)^n\,dy+O(\rho^n). \qquad (2)
```

Here are details of the contour change. The image of the imaginary axis is tangent to that axis at zero. Cut this image at a small fixed radius $\delta$ on each side. Join the endpoints to $\pm i\delta$ by short circular arcs. For sufficiently small $\delta$ these arcs are in $|1+w^2|\lt1$ because their arguments approach $\pm\pi/2$. The original portion outside the cut is exponentially small as well. Deform the two inner pieces separately, staying in the disk of analyticity except at zero. The original symmetric principal-value cut has conjugate endpoints of equal radius in the new coordinate. The small joining arcs there have angles tending to zero, so even the simple pole contributes a vanishing error for each fixed $n$. This proves (2).

Only the even part of $G$ contributes in (2). If $c_{2j}$ is the first nonzero even coefficient, then

```math
 n^{j+1/2} T_n \longrightarrow
 \frac{(-1)^j c_{2j}}{2\pi}\int_{\mathbb R} y^{2j}e^{-y^2}\,dy\ne0.
```

Indeed the even part at $iy$ is $(-1)^j c_{2j}y^{2j}+O(y^{2j+2})$. Rescale by $\sqrt n$ and use $(1-y^2)^n\le e^{-ny^2}$ on this interval. We obtain eventual nonzero constant sign unless **every** even coefficient vanishes.

## Oddness forces symmetry

Suppose then that $G$ is odd. For real $v>1$ let $u_-(v)\lt0\lt u_+(v)$ solve $F(u)=v$. The two solutions exist, are unique on their respective sides and are real analytic for $v>1$. Indeed $F$ is strictly convex on the whole real line, has its minimum 1 at zero and tends to infinity at either end.

For $v$ just above 1 the two branches are $s(\pm\sqrt{v-1})$. Oddness and cancellation of the pole in principal value give

```math
 \mathop{\mathrm{PV}}\int_{u_-(v)}^{u_+(v)} K_b(u)\,du=0. \qquad (3)
```

The principal value here is unchanged by the analytic substitution. The radii of the omitted intervals on the two sides have ratio tending to 1. The left side is real analytic on $1\lt v\lt\infty$, as one sees by subtracting $2/u$ inside the integral and adding $2\log(u_+(v)/|u_-(v)|)$. Therefore (3) holds for **all** $v>1$.

If $0\lt b\lt h$, the tails of $K_b$ are integrable. Send $v$ to infinity in (3) and pair $u$ with $-u$ to get

```math
 0=\int_0^\infty 2h\,
 \frac{e^{(h-b)u}-e^{bu}}{e^{hu}-1}\,du.
```

The integrand has a strict constant sign unless $b=h/2$. The only remaining possibilities are $b=0$ and $b=h/2$. In both cases $K_b$ is odd and strictly positive on the positive half-line. Thus (3) forces $u_+(v)=-u_-(v)$ for every $v>1$. This says exactly that $F(u)=F(-u)$ on the real axis. Coefficient comparison in the Laurent polynomial in $e^u$ proves that $X$ is symmetric.

For nonsymmetric $X$ the exceptional alternative is therefore excluded on every residue class. There are finitely many classes. Conversely, symmetry of the summands makes every sum symmetric, proving the theorem.
