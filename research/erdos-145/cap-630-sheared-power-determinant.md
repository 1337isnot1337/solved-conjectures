# Power columns after a quadratic integer shear

**Erdős dot 2, #145. Unreviewed strip lemma.** This is a new determinant option for the constant-$`D`$, $A_6\ne0$ branch in cap $(6,3,0)$. It uses high powers of a sheared cofactor rather than just an equation affine in the cofactor. It does not by itself prove the fourth moment.

Normalize about an integer abscissa $`d_*`$, with $`\xi=(d-d_*)/d_*`$, $`Q_0=n/d_*^2\asymp X^{b}`$, $b=1-2p$, and let $`P_2(d-d_*)`$ be the integer quadratic obtained by rounding the first three Taylor coefficients of $Q_0(1+\xi)^{-2}$ in the integer coordinate $`x=d-d_*`$. Put $Z=q-P_2(x)$. The sheared equation has degree exactly six in $x$: the leading coefficient $A_6\ne0$ cannot be canceled by $BP_2$ or $DP_2^2$. Hence any nonzero polynomial relation supported on $x^i Z^j$ with $i\le5$ is independent of the original irreducible component, even with arbitrarily high $j$.

## The root-free version

On a disk of radius comparable to $X^{-R}$ with no slope zero, let $U/M$ have size $X^{-E}$ and $`|W|/M\ll X^{-w_*}`$, with $`w_*>2E`$. The analytic small quadratic root matches the observations because $E<v$ and the strip selects the branch near $Q_0 f$. After the shear its size on the contour is $O(X^J)$, where
```math
 J=\max\{2(p-R),\ b-3R,\ b+E-w_*,\ 0\}.
```
The first term bounds rounding of degree two and below; the second bounds the cubic Taylor tail of $Q_0 f$; the third is the analytic correction $Q_0W/U$. We only use $R<p$. For the $N=6m$ monomials $x^iZ^j,\ 0\le i\le5,\ 0\le j<m$, Cauchy bounds their Taylor coefficients of degree $k$ by a constant times $X^{(p-R)i+jJ+Rk}$. The Taylor degrees in a nonzero determinant term are distinct with sum at least $N(N-1)/2$. Consequently for sufficiently large fixed $m$ the integer evaluation determinant vanishes if
```math
 6(z-R)>J,\qquad z>R.
```
This follows since the aggregate exponent from $j$ is $JN^2/12+O(N)$; the bounded $i$-exponents only cost $O(N)$. Bézout leaves boundedly many observations.

As a concrete application, in the full power-four h-band after the [degree-three rectangular shear](cap-630-full-disc3.md) relative-derivative and slope-neighborhood deletion, take $R=0.116$ for stages with $s\le0.1159$. Here $E\le8r'-v$ from the fourth-root eighth jet. Use $`w_*=\min(v+E-7(r'-R),8R)`$. The disk and saving inequalities above hold uniformly: at each endpoint the inequalities follow by taking the upper $p$ boundary in the rounding term and the lower $p$ boundary in the cofactor terms. All the resulting inequalities are affine in $h$. The smallest of these margins at the endpoints exceeds $0.00169$. This improves the previous root-free cutoff near the bottom of the strip, which was approximately $`2z-p_*`$.

## Add one or more pole flags

Use the same selected poles, outer and inner flag circles, and large contour of exponent $R$ as in the [constant-coefficient flag proof](cap-630-four-root-narrow-complete.md). Let $d(t)=\sum\min(t,s_i)$ over all close roots, so $U/M\asymp X^{-d(t)}$ on the bounding circles. Define
```math
 J(t)=\max\{2(p-t),b-3t,b-d(t),0\}.
```
Write the sheared coordinate as $Z_0+\Theta\bigl(\sqrt{1-4\mathcal S}-1\bigr)$, where $Z_0=Q_0 f-P_2$, $\Theta=Q_0 U/(2D)$ in the normalized equation, and $\mathcal S=DW/U^2$. Introduce a formal parameter multiplying $\mathcal S$ and take the coefficient of order $n$ in its expansion in $Z^j$. On any circle where $\mathcal S=O(X^{-\beta})$, a generating-circle estimate in that parameter bounds the coefficient by $O(X^{jJ(t)-n\beta})$ for fixed indices. It is rational in the horizontal variable, and for $n\ge1$ every summand has a factor $\Theta^\ell\mathcal S^n$, $1\le\ell\le n$; the pole order at each slope zero is at most $2n-1$. The order-zero term is analytic. These estimates apply to the coefficients of the polynomial $x^iZ^j$ as well, with an extra $O(1)$ exponent per column from $i\le5$.

Now project analytic parts and principal flags by the same Cauchy contours. For flag $i$, write $r_i,t_i$ for inner and outer exponents, $g_i$ for its number of poles, $\beta_i>0$ for the smaller contour saving, and $J_i=J(t_i)$. Analytic parts have radius exponent $R$ and ordinate cost $J_0\ge J(R)$. One can use $J_0=J(R_{\min})$ where $R_{\min}$ is the affine next-excluded exponent plus fixed slack. In the available interval $R_{\min}\le R< s_k$ this bound is conservative and makes the vertex proof affine/convex. For a stage-width pole the usual child removal gives the same arbitrary-vector replacement with $r_i=z$; the pointwise strip bound, the $8\mu$ discount in the principal estimate and removal of the child about each stage-width pole suffice. The Catalan tail can be cut at large fixed order once a fixed support size is chosen.

If fraction $x_i$ of the $N$ columns uses flag $i$, the nested principal spaces of dimension $g_i(2n-1)$ force total order at least $N^2x_i^2/(4g_i)-O(N)$. On the analytic columns the lowest allowed Taylor degrees come after any arbitrary vectors; the highest Taylor degrees cost most on the innermost flags. For the integer ordinate index, $j$ is repeated six times, so assigning the strongest reductions $J_0-J_i$ to the smallest indices gives the weakest total reduction. Multiplying the leading determinant saving by $12/N^2$ gives
```math
\begin{aligned}
 {\cal G}(x)={}&6(z-R)-J_0+12\sum_i(R-r_i)x_i
 \\ &+\sum_i (6(r_i-R)+J_0-J_i+3\beta_i/g_i)x_i^2
 \\ &+\sum_{i\lt j} (12(\min(r_i,r_j)-R)+2(J_0-\max(J_i,J_j)))x_ix_j .
\end{aligned}
```
The fractions are nonnegative with sum at most one. Positivity gives the independent relation in the stated monomial support. The degree and index rearrangements need not be simultaneously attained: each separately gives a valid worst-case bound. For fixed fractions, the $R$ dependence is $-6(1-\sum x_i)^2R$. The other convex quantities $J_0,J_i,\max(J_i,J_j)$ have nonpositive coefficients. This justifies the same exact box-vertex/face certification with fixed interpolation orders and fixed affine seventh-jet and lower-$`p`$ choices. The rounding, radius and tail margins are strict; no endpoint statement follows.
