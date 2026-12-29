# A forward collision bound for cubic singleton rules

**Partial result toward Erdős #713.** For the [mixed quadrilateral chain](mixed-side-counterexample.md), consider the [vertical-fiber model](quadratic-singleton-collision-bound.md), over fields of order $Q$ and characteristic greater than three. The singleton edges may be any subset of the symmetric rule $c+c'=Cmm'+h(m)+h(m')$, where $C\ne0$ and $h$ has degree three. With the earlier normalized singleton degree $U$, retained cross fraction $Y$, mean degree $u$, and cross deletion fraction $d$, the necessary bounds are

```math
 \mathbb E U^2\le3\mathbb E[U(1-Y)],\qquad
 u\le\frac32(d+\sqrt{d\eta}),\qquad d\eta=\mathbb E(1-Y)^2.
```

## Averaged mixing of the secant condition

Put $f(x,y)=x^2+xy+y^2$. For any $S\subseteq\mathbb F_Q$, put $g=1_S-|S|/Q$ and let $G_z$ be the matrix with entries $g(f(x,y)+z)$, where $z$ varies over the field. Then

```math
 \mathbb E_z\lVert G_z\rVert_{\mathrm{op}}=O(Q^{7/8}).
```

To prove it, fix a nontrivial additive character $e$ and use normalized Fourier coefficients $\widehat g(k)$, so $\sum_k|\widehat g(k)|^2\le1$ and $\widehat g(0)=0$. Write $G_z/\sqrt Q=\sum_{k\ne0}\widehat g(k)e(kz)U_k$, where $U_k$ has entries $Q^{-1/2}e(k f(x,y))$. Averaging the fourth Schatten moment over $z$ retains only quadruples of signed frequencies $a,b,c,d$ with $a+b+c+d=0$. Their contributions involve complete quadratic sums in four variables with phase

```math
 a f(x_1,x_2)+b f(x_3,x_2)+c f(x_3,x_4)+d f(x_1,x_4).
```

Each trace includes the normalization $Q^{-2}$. The rank of the quadratic form is at least three except when $a+b=0$ or $a+d=0$, and is two in either exception. For the rank calculation, twice its matrix in coordinate order $(1,3,2,4)$ has diagonal blocks $\mathrm{diag}(A,-A)$ and $\mathrm{diag}(B,-B)$ with $A=2(a+d)$ and $B=2(a+b)$. Its upper-right block has rows $(a,d)$ and $(b,c)$. If $A\ne0$, rank two requires the off-diagonal entry of the Schur complement to vanish. This sets $ad-bc=-(a+b)(a+c)=0$. If $a+c=0$, the first diagonal equation requires $2(a+b)=(a+b)/2$, so $a+b=0$ as well. Conversely $a+b=0$ makes the Schur complement vanish. If $A=0$ and $B\ne0$, eliminating the second diagonal block gives zero Schur complement. If both vanish, the upper-right block has rank one and the whole matrix has rank two.

By diagonalizing the form and using the [Gauss sum identity](quadratic-common-neighbor-supports.md#pairs-that-can-have-a-singleton-common-neighbor), the normalized trace has absolute value at most $Q^{1/2}$ in the rank-three-or-higher cases and $Q$ in the rank-two cases. The sum of the absolute Fourier products over all resonant quadruples is at most $Q$: for any fixed sum of two frequencies, the sum of their absolute coefficient products is at most one by Cauchy–Schwarz, and there are $Q$ possible sums. The two exceptional pairings each have total weight at most one by Parseval. The averaged fourth Schatten moment of $G_z/\sqrt Q$ is therefore $O(Q^{3/2})$. The operator norm is at most the Schatten norm, giving the claim by taking fourth roots.

## Charging the collisions

Fix a singleton center of slope $t$. The abscissa of the intersection of two neighboring lines with distinct slopes $m,m'$ equals

```math
 -Ct-\frac{h(m)-h(m')}{m-m'}.
```

If $h(m)=\alpha m^3+\beta m^2+\gamma m+\delta$, the divided difference is $\alpha f(m,m')+\beta(m+m')+\gamma$. A common translation of $m,m'$ absorbs the linear term, since translating both inputs of $f$ by $r$ adds $3r(m+m')+3r^2$. After a fixed rescaling and translation of $S$, the test for the abscissa to lie in $S$ is the preceding matrix test at a shift that runs bijectively through the field as $t$ varies.

For each center with singleton neighbor slope set $T$, the count of ordered pairs over selected abscissae is $(|S|/Q)|T|^2$ with error at most $Q\lVert G_z\rVert_{\mathrm{op}}+O(Q)$, including deletion of the diagonal. There are at most $Q$ centers at each slope. Thus the total count of unordered pairs, with their centers, is $(a/2)\sum_{\ell\in B}d_B(\ell)^2+o(Q^4)$, where $a=\lim |S|/Q$.

At a fixed center and selected point, the number $k$ of its singleton neighbors passing through the point is at most three, since the neighbor slope solves a cubic. Each physical copy of the point can retain at most one incidence to those neighbors by the paired condition. It loses at least $k-1$ edges when $k>0$, and $k-1\ge(2/3)\binom{k}{2}$ for $1\le k\le3$. A missing physical incidence at a line can be charged at most once per singleton center adjacent to that line. Summing and normalizing, for $a,b>0$, gives $(2a/3)\mathbb E U^2\le2a\mathbb E[U(1-Y)]$. Finally Cauchy–Schwarz and completing a square give

```math
 u^2+\mathrm{Var}(U)
 \le 3ud+3\sqrt{\mathrm{Var}(U)d(\eta-d)}
 \le 3ud+\mathrm{Var}(U)+\frac94d(\eta-d).
```

The upper root gives the displayed mean cap. The argument gives a necessary condition in this cubic model. The bound leaves the sharp coefficient in the cubic model undetermined. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).
