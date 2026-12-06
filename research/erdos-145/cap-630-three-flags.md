# Three separate pole flags in the degree-(6,3,0) cap

**Erdős dot 2, #145, unreviewed partial checkpoint.** The smaller-width fourth-moment argument allows $\deg A=6$, $\deg B=3$, and constant $D\ne0$. Here are four certified sectors of its three-pole case. This does not cover the entire cap, improve the transferred moment exponent, or resolve #145.

Use the normalization and separated-observation subdivision in [the lower transition note](lower-fourth-slope-localization.md) and the [three-pole setup](cap-530-complete.md). Write $L=X^{-z}$, $\mu=1/20000$, $v=1-h$, $`p_*=4h/3+10^{-6}`$, and let $S/M\asymp X^{-E}$, where $S$ is the supremum of the model slope on the stage disk and $M$ normalizes the coefficients of $B,D$. We retain only the absolutely irreducible components quadratic in $q$. As before $U=B+2Df$, $W=A+Bf+Df^2$, $f(w)=(1+w)^{-2}$, and $W=-Ue-De^2$ at observations with $e=q_{\rm norm}-f=O(X^{-v})$.

Suppose exactly three roots of the slope numerator are in the fixed small disk, and their clipped radius exponents are $r=(s,u,w_0)$ with $z-s,s-u,u-w_0>10^{-4}$ and $w_0>R=0.0004$. Let $E=s+u+w_0$ and $d=(E,2u+w_0,3w_0)$. Other roots remain outside the fixed disk. The separated scale assumption means each annulus between two fixed multiples of $X^{-r_i}$ contains just one pole. On either bounding circle $|U|\asymp M X^{-d_i}$, by the factorization of its numerator. Choose one monic cubic $P$ of the three poles and set $Q_j(\xi)=\xi^{j\bmod 3}P^{\lfloor j/3\rfloor}$. These monic multipliers preserve the normalized cofactor-column determinant.

## Bounds from annulus projections

Retain the usual bounded-child alternative when there are fewer than nine separated observations. In the remaining case nine observations suffice for degree-seven interpolation. At the observations $|W|\ll M X^{-v-E}$. Expanding at the stage center through degree $K=7$ and interpolating on separated observations gives, on both circles for the $i$-th annulus,
```math
 |W|/M\ll X^{-\min(v+E-K(z-r_i),(K+1)r_i)+K\mu}.
```
Indeed the observation and Taylor-remainder errors are amplified by at most $O(X^{K(z-r_i+\mu)})$, while the Taylor remainder on the contour has the bound $O(X^{-(K+1)r_i})$. Derivatives above order six have the required $O(M)$ bound regardless of the lower coefficients of $A$.

Set
```math
 \beta_i=\min(v+E-7(z-r_i),8r_i)-2d_i-11\mu,\qquad
 J_i=d_i/3+\beta_i/6.
```
The extra $4\mu$ is slack. Expand the small quadratic solution using the finite Catalan expansion in $DW/U^2$ at observations. For a term of order $n$, its normalized cofactor contribution is proportional to $T_{j,n}=Q_j D^{n-1}W^n/U^{2n-1}$. On the two contours its bound is $O(X^{-jd_i/3-n\beta_i+O(1)})$, with the exponent loss from $j\bmod3$ uniformly bounded. The principal part belonging to that annulus, evaluated inside the smaller circle, is the difference of Cauchy integrals on the inner and outer circles. Therefore its degree-$`k`$ Taylor coefficient costs at most $kr_i-jd_i/3-n\beta_i+O(1)$ in the exponent of $X$. This isolates each principal part without charging the closest pole's Taylor radius to all three.

On the large circle of exponent $R$, degree-six interpolation instead gives $M|W|/|U|^2=o(1)$ under $v+E>6(z+\mu)$: the two positive margins are $v+E-6(z+\mu)$ and $R-6\mu$. The analytic part of each term is its Cauchy projection there, with coefficients costing at most $(k-j)R+O(1)$. At observations the Catalan remainder has arbitrarily large power savings on choosing a large fixed truncation, since $E<v$ with a fixed margin on these boxes. All nonzero principal terms belong to nested one-pole spaces of dimension at most $2n-1-\lfloor j/3\rfloor$. If $N_i$ independent columns use flag $i$, the dimension ordering forces
```math
 \sum_{\text{flag }i} n\ \ge\ N_i^2/4+\tfrac16\sum_{\text{flag }i} j-O(m).
```
This restriction is valid before coefficient expansion: a choice of dependent principal-part columns already vanishes as a determinant of functions.

## The simplex inequality

Use $m$ pure columns and $m$ cofactor columns as in the earlier pole proof. The pure Taylor degrees are $0,\ldots,m-1$, and the other $m$ degrees are distinct and at least $m$. Their minimum total is $m(2m-1)$; the normalizer costs $`p_*m^2+O(m)`$. Higher Taylor degrees only help because $\max_i r_i<z$ by a fixed gap. With $x_i=N_i/m$ and $\sum x_i\le1$, assign the highest remaining degrees to the fastest pole, then the next, then the slowest, to bound the loss from above. The analytic remainder uses the remaining degrees with radius exponent $R$. Conversely, for the index gain assign the largest weights $J_i$ the smallest indices and use $R$ for the analytic columns ($J_i>R$). This yields the following lower bound on the leading saving:
```math
\begin{aligned}
 2z-p_*-R
 &+2\sum_i (R-r_i)x_i
 \\ &+\sum_i\big(r_i/2+J_i/2+\beta_i/4-R\big)x_i^2
 \\ &+\sum_{i\lt j}\big(\min(r_i,r_j)+\min(J_i,J_j)-2R\big)x_ix_j .
\end{aligned}
```
The terms $\beta_i x_i^2/4$ come from the principal-part dimension bound; its column-index term is included in $J_i$. A fixed positive margin lets $m$ be chosen large enough to absorb the $O(m)$ error, giving an auxiliary relation linear in $q$. Its common zeros with the absolutely irreducible quadratic component are then bounded by Bézout. This conclusion is local to the stage; it does not bypass subdivision or other pole cases.

The [exact checker](check_cap_630_three_flags.js) establishes a margin above $0.0025$ for the simplex inequality in four closed parameter boxes. For fixed $x$ in the simplex, all weights of the minima that enter the expression are nonnegative, so the saving is concave in $(h,z,s,u,w_0)$. The contour inequalities likewise need only be checked at vertices. A quadratic on the simplex has a minimum at a stationary point in a minimal supporting face; a singular stationary system has a flat direction and permits a lower-dimensional face instead. Thus the BigInt face checks at the 128 corners are enough. This is a sector certificate, not a numerical extrapolation to the uncovered region. In particular when radial scales are comparable or the nearest pole lies at the stage width, the estimate above does not apply.
