# A logarithmic comparison for Audenaert's two-row problem

**Research theorem, 12 December 2026.** The global comparison proposed below would imply the full conjecture. We prove a local version with an explicit second-variation certificate valid for every pair of positive singular scales. The global step is open.

The problem is [Audenaert, Conjecture 1, equations (1)–(2)](https://arxiv.org/pdf/math/0702186v2#page=2), [issue 213](https://github.com/1337isnot1337/solved-conjectures/issues/213). For any complex two-row block matrix $T$, put $`C_p(T)_{ij}=\|T_{ij}\|_p`$ using Schatten norms. The conjecture asks for $`\|T\|_p\ge\|C_p(T)\|_p`$ for $1\le p\le2$ and the reverse inequality for $p\ge2$.

## A sufficient inequality without an exponent

Fix an entrywise positive two-row real matrix $C$ of rank two, with singular value decomposition $`C=\sum_{k=1}^2 d_k u_k v_k^T`$, $`d_1\gt d_2\gt0`$. The strict gap follows from positivity of the off-diagonal entry of $CC^T$. Set

```math
 h(z)=z-\log(1+z),\qquad
 \psi_{ij}(z)=\sum_{k=1}^2
 \frac{C_{ij}(u_k)_i(v_k)_j}{d_k}
 h\left(\frac{d_k z}{C_{ij}}\right),\qquad z\ge0 .
```

The coefficients may have either sign. Define

```math
 \mathcal F_C(T)=\mathrm{Tr}\,h(|T|)-
       \sum_{i,j}\mathrm{Tr}\,\psi_{ij}(|T_{ij}|).
 \tag{1}
```

Here $|T|$ denotes the positive square root of $`T^*T`$.

**Reduction.** If (1) is nonnegative for every $C,T$ of compatible block count, Audenaert's conjecture holds. Indeed, apply (1) to $aT$ and integrate against $`a^{-p-1}\,da`$ on the positive axis. For $1\lt p\lt2$ the integral with numerator $h(a)$ is finite and positive by the quadratic behavior at zero and linear growth at infinity. By changing scale separately in each term and canceling that integral,

```math
 \|T\|_p^p\ge
 \sum_{i,j}\frac{[(CC^T)^{p/2-1}C]_{ij}}{C_{ij}^{p-1}}\,
                \|T_{ij}\|_p^p .
```

Take $`C=C_p(T)`$, giving $`\|C\|_p^p`$ on the right. It suffices to do this for strictly positive compressions of rank two, by perturbing the blocks and using continuity. A zero extra block column can first be adjoined in the one-column case. Continuity gives the endpoints and [Audenaert, Section 2](https://arxiv.org/pdf/math/0702186v2) gives the upper range by duality. For $2\lt p\lt3$ one can also use the same integral directly after replacing $h(z)$ by $z^2/2-h(z)$ and reversing the inequality. The quadratic terms cancel since $`\sum_k d_k(u_k)_i(v_k)_j=C_{ij}`$.

## The local theorem

Take square blocks of any fixed positive size $d$. Let $`\mathcal M_C`$ consist of

```math
 T_{ij}=C_{ij}U_i D V_j
```

with $`U_i,V_j`$ unitary and $D$ positive definite. Then $`\mathcal F_C`$ vanishes on $`\mathcal M_C`$. At each point its real Hessian is positive semidefinite with kernel exactly the tangent space of $`\mathcal M_C`$. In a neighborhood of each such point there is $b\gt0$ with

```math
 \mathcal F_C(T)\ge b\,\mathrm{dist}(T,\mathcal M_C)^2
```

in the Frobenius metric. These are local statements for fixed $C,d$ and a fixed nonsingular model. They give no uniform neighborhood as the model tends to a singular one.

The organization by pairs of internal singular coordinates, elimination by a two-by-two test matrix and use of weighted Cauchy–Schwarz follow [Yicen Ma's local stability argument for Schatten powers, Sections 2–6](https://doi.org/10.5281/zenodo.24860975). Here the kernel and scalar weights are different. We give the full calculation, including the rational identity specific to (1).

### Two internal coordinates

Rescale $C$ so $`d_1=1`$, which leaves (1) and the manifold unchanged. Put $`d_2=t\in(0,1)`$, $G=(CC^T)^{1/2}$, $`k=G_{12}\gt0`$, $`H_x=(I+xG)^{-1}`$. The columns of $C$ are denoted $`m_j=(a_j,b_j)^T`$ and we write $`n_j=(b_j,-a_j)^T`$. Thus

```math
 \sum_j m_jm_j^T=G^2,\qquad \sum_j a_j b_j=(1+t)k.
```

It suffices to work at $C\otimes D$ with $D$ positive diagonal. On each singular layer $xC$ the gradient of the first trace is $`x H_x C`$. Direct differentiation gives $`\psi'_{ij}(x C_{ij})=x(H_x C)_{ij}`$, so the gradient of (1) vanishes. Equality of values follows by summing the defining expression for $`\psi_{ij}`$.

Reorder by internal coordinates. On two layers $xC,yC$ with $x,y\gt0$, take an off-diagonal variation with upper block $X$, lower block $\overline Y$, having respective column lists $`u_j,\overline{v_j}`$. In what follows $`u_j,v_j`$ denote variations, independently of the singular vectors used to define (1). Put

```math
 z_j=y u_j+x v_j,\qquad
 L=\sum_j(y u_jm_j^T+x m_jv_j^T),\qquad
 W=G H_x H_y/(x+y).
```

Use $`*`$ for adjoint and $T$ in superscripts for ordinary transpose. In the eigenbasis of $G$, with eigenvalues $`g_1=1,g_2=t`$, define the positive operator $\mathcal K$ on matrices by entrywise multiplication by

```math
 \mathcal K_{i\ell}=
 \frac1{(xg_i+yg_\ell)(1+xg_i)(1+yg_\ell)}.
```

The Hessian on this variation is

```math
\begin{aligned}
 Q={}&\sum_j\left(
 z_j^*Wz_j+
 \frac{k}{a_j b_j}
  \left[A |n_j^T y u_j|^2+B|n_j^T x v_j|^2+
               \frac{W_{12}}k |n_j^T z_j|^2\right]\right)
 -\langle L,\mathcal K L\rangle,
 \\ D_x={}&(1+x)(1+tx),\quad D_y=(1+y)(1+ty),\quad
 A=\frac{x}{y^2 D_x},\quad B=\frac{y}{x^2 D_y}.
\end{aligned}
\tag{2}
```

Here $`W_{12}`$ is in the original basis, and the inner product is Hilbert–Schmidt. To see (2), differentiate $`\mathrm{Tr}\, f(TT^*)`$ with $f(w)=h(\sqrt w)$ and $2 f'(w)=1/(1+\sqrt w)$. In the eigenbasis of $`TT^*`$, the derivative of $2f'$ multiplies entry $i,\ell$ by the divided difference of $2 f'$ at the corresponding eigenvalues, with the derivative for equal eigenvalues. This follows by differentiating the resolvent in Cauchy's integral formula around the positive spectrum. The off-diagonal block of the first variation of $`TT^*`$ is $L$, so the two opposite blocks give the last term of (2). The second variation of $`TT^*`$ gives $`u_j^*H_x u_j+v_j^*H_y v_j`$ per column.

For the cell traces the corresponding diagonal weights are $`(H_xm_j)_i/(m_j)_i`$ and $`(H_ym_j)_i/(m_j)_i`$. Their divided difference gives the negative of $`(Wm_j)_i/(m_j)_i`$, since $`H_x-H_y=(y-x)G H_xH_y`$. The off-diagonal variation of the cell Gram matrix is $`(m_j)_i(z_j)_i`$. This cancels the squared entry in the denominator of the divided difference. Use, for any real symmetric two-by-two $R$,

```math
 R-\mathrm{diag}\left(\frac{(Rm_j)_i}{(m_j)_i}\right)
   =-\frac{R_{12}}{a_j b_j} n_jn_j^T .
```

Together with $`(H_x)_{12}=-kx/D_x`$ this proves (2). The same differentiation shows that distinct unordered pairs of layers and the single-layer variations have no mixed terms.

### Completing the squares

All coefficients of (2) are real. Work with real variables and apply the same calculation to the real and imaginary parts. Write

```math
 \alpha=\frac{B}{A+B},\quad \beta=\frac A{A+B},\quad
 M=\frac{AB}{A+B}+\frac{W_{12}}k,\qquad
 e_j=y u_j-\alpha z_j.
```

The bracket in (2) is $`(A+B)(n_j^T e_j)^2+M(n_j^T z_j)^2`$. In particular $M$ is strictly positive. Indeed let

```math
\begin{aligned}
 K&=x^3 D_y+y^3 D_x,\qquad D_0=(1+x)(1+y),\qquad E_0=(1+tx)(1+ty),
 \\ M_0&=[x+y+(1+t)xy]\,[2tx^2y^2+(1+t)xy(x+y)+x^2+y^2].
\end{aligned}
```

Substituting $`W_{12}/k=(1-txy)/[(x+y)D_x D_y]`$ gives

```math
 M=\frac{M_0}{(x+y)D_0 E_0 K}.
```

Use the variational identity for the last term of (2),

```math
 \langle L,\mathcal K L\rangle
 =\max_U \big(2\langle U,L\rangle-\langle U,\mathcal K^{-1}U\rangle\big),
```

over real two-by-two matrices. Put $`B_U=\alpha U+\beta U^T`$, $V=W^{-1}$. Each column contributes $`(B_U m_j)^T z_j+(U_{12}-U_{21})n_j^T e_j`$ to $\langle U,L\rangle$. Minimizing the completed squares in $`z_j`$ and $`n_j^T e_j`$ thus reduces nonnegativity to

```math
 \sum_j (B_U m_j)^T
  \left(W+\frac{kM}{a_jb_j}n_jn_j^T\right)^{-1} B_U m_j
 +\frac{1+t}{A+B}(U_{12}-U_{21})^2
 \le \langle U,\mathcal K^{-1}U\rangle .
 \tag{3}
```

The minimizing variables are unique apart from each $`e_j`$ component along $`m_j`$.

Rotate to a positively oriented orthonormal eigenbasis of $G$. This preserves the rule for $`n_j`$ and the skew coordinate $`U_{12}-U_{21}`$. The products $`a_j b_j`$ continue to refer to the original basis. Now $`V=\mathrm{diag}(v_1,v_2)`$ with

```math
 v_1=(x+y)D_0,\qquad v_2=(x+y)E_0/t.
```

Invert the rank-one update in (3). Its contribution in the sum equals the contribution with $V$ minus

```math
 \frac{(n_j^T V B_U m_j)^2}{a_j b_j/(k M)+n_j^T V n_j}.
```

By weighted Cauchy–Schwarz the total subtraction is at least

```math
 \frac{[t^2v_1 (B_U)_{12}-v_2(B_U)_{21}]^2}
      {(1+t)/M+t^2v_1+v_2}.
 \tag{4}
```

Indeed the numerator before squaring comes from summing and using $`\sum_j m_jm_j^T=\mathrm{diag}(1,t^2)`$. This also gives the denominator by summing.

### The remaining two-by-two matrix

The diagonal terms on both sides of (3) now agree. Put

```math
 P=(\alpha,\beta)^T,\quad R=(\beta,\alpha)^T,\quad E=(1,-1)^T,\quad
 Z=t^2v_1 P-v_2 R .
```

On $`(U_{12},U_{21})`$ the right side minus the upper estimate for the left side is represented by

```math
\begin{aligned}
 H={}&\mathrm{diag}\big((x+ty)(1+x)(1+ty),(tx+y)(1+tx)(1+y)\big)
 \\ &-\frac{1+t}{A+B}EE^T-t^2v_1 PP^T-v_2 RR^T
    +\frac{ZZ^T}{(1+t)/M+t^2v_1+v_2}.
\end{aligned}
```

It has the following factorization.

```math
\begin{aligned}
 w&=\big((y-tx)(1+x)(1+ty),(x-ty)(1+tx)(1+y)\big)^T,
 \\ J&=2t^2x^2y^2+2t(1+t)xy(x+y)+(1+t^2)xy+t(x+y)^2,
 \\ L_0&=(1+t)tD_0E_0K+(t^3D_0+E_0)M_0,
 \\ H&=\frac{J}{L_0} ww^T .
\end{aligned}
\tag{5}
```

This is a polynomial identity after substitution of $`\alpha=y^3D_x/K`$ and multiplication by $`(x+y)L_0 K^2`$. For a short check, combine the last three terms involving $P,R,Z$ over their common denominator. Their negative numerator is

```math
 \frac{1+t}{M}(t^2v_1 PP^T+v_2 RR^T)
     +t^2 v_1 v_2(P+R)(P+R)^T .
```

Expanding gives (5). The [symbolic check](check_logarithmic.py) uses integer polynomial arithmetic for all four entries. Both scalar coefficients in the ratio are positive. The vector cannot vanish because $t\lt1$. This proves (3).

### Null space and local bound

Equality in (2) requires equality in (3) at $U=\mathcal K L$, including (4) and (5). There are at least two independent linear constraints on $U$. One is $`w^T(U_{12},U_{21})^T=0`$. The other comes from equality in weighted Cauchy–Schwarz. To see independence, take $U=\mathrm{diag}(1,0)$ in the eigenbasis. The individual numerators before squaring in (4) sum to zero, yet at least one is nonzero. Indeed every column has strictly positive first coordinate after choosing the leading eigenvector positive, and at least one has nonzero second coordinate since $C$ has rank two. Thus this diagonal test fails the equality condition in (4) while satisfying the first constraint.

With $N$ columns, each real pair calculation has nullity at most $N+2$, counting the free components of $`e_j`$. The full complex pair calculation has real nullity at most $2(N+2)$. To handle a single layer $x$, use the pair calculation with $y=x$ and $Y=\overline X$. A unitary on the two layers diagonalizes the off-diagonal perturbation into $X$ and $-X$, so its second variation is twice that for the single layer. The complex kernel in $(X,Y)$ has complex dimension at most $N+2$. Its intersection with $Y=\overline X$ has real dimension at most $N+2$, since that real subspace intersects its multiple by the imaginary unit only in zero. Summing all contributions gives total real nullity at most $(N+2)d^2$.

The model is a smooth embedded manifold of that dimension. Absorb $`U_1`$ into $`D,V_j`$ to set $`U_1=I`$, then recover $D$ as the positive square root of $`T_{11}T_{11}^*`$ divided by $`C_{11}`$. The first row recovers the $`V_j`$ and the second recovers $`U_2`$. This gives a smooth inverse to the parametrization. Since the gradient vanishes throughout the manifold, its tangent space is in the kernel. The dimension bound proves equality. Continuity and Taylor expansion along normal segments in a local tubular neighborhood give the asserted quadratic estimate.

## Scope and checks

Written research by OpenAI Codex in Cinna Davis's project. No independent mathematical review or Lean run. The [prior audit](SOURCE_AUDIT.md) and the [issue screen](https://github.com/1337isnot1337/solved-conjectures/issues/213#issuecomment-7648582750) cover the exact mathematical target. In particular Ma's [interval preprint](https://doi.org/10.5281/zenodo.24859135) reports a two-column reduction through $p=3/2$ and a proof on $398/299\le p\le3/2$ and the dual interval. The existing local theorem for the original powers is prior work. We have not found a global resolution or an earlier proof of the logarithmic comparison in a bounded search including signed support, logarithmic and resolvent formulations.

Run `python3 research/audenaert-norm-compression/check_logarithmic.py` with SymPy from the repository root. On homelab this verified the coefficient $M$ and the full identity (5) as polynomials. The only comparison asserted here is local. In particular integrating the neighborhood estimate without control at all positive scales would not establish the global norm conjecture.
