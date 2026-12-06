# Four close slope roots: the separated outer root

**Erdős dot 2, #145. Unreviewed partial checkpoint in the degree-(6,3,0) cap.** This extends the strip argument to the four-root case on the certified sectors below. It does not settle the whole fourth-moment band or the conjecture.

Use the [preceding jet and three-root setup](cap-630-three-root-jet.md). There are four roots in the fixed small disk and the possible fifth root is outside it. Write $s\ge u\ge w\ge a\ge0$ for their clipped radius exponents (at the observation width $X^{-z}$), $E=s+u+w+a$, $M$ for the joint norm of $B,D$, and $\mu=0.00005$. The norm of the slope on the observation interval is comparable to $MX^{-E}$, up to the fixed normalization constants. Work with $v=1-h$, $`p\le p_*=4h/3+10^{-6}`$.

## The two jet inequalities

Here $U_0,\ldots,U_3$ are small relative to $M$, by the four roots in the fixed small disk. Necessarily $|D|\asymp M$, since those four jets would otherwise force all four coefficients of $B$ small. With those four jets set to zero, $B=-2D f_{\le3}$, and $W_8=25D$. By choosing the fixed disk small first this proves $|W_8|\gg M$ in the four-root case. The divided difference on nine separated observations, as in the preceding note, gives
```math
 E\le8(z+\mu)-v+O(1/\log X).
```

If $w-a$ has a fixed positive power gap, the coefficient $W_7$ is also useful. Factor $N=P_3 V$ with monic $P_3$ containing the nearest three roots. Now $|V_0|\asymp M X^{-a}$, and $V_j/V_0=O(X^{ja})$: the fourth root dominates the powers of the inverse distances in $V$, while the fifth costs at most fixed constants. Separation shows that $`[\,\xi^3\,]N=V_0(1+o(1))`$ and that the lower coefficients are $o(|V_0|)$. Thus $W_7=-8U_0+7U_1-6U_2+5U_3$ has size comparable to $MX^{-a}$. Its seventh divided difference gives
```math
 s+u+w\le7(z+\mu)-v+O(1/\log X).
```
Independently, whether or not there is separation, factoring off the four roots gives $|U_j|\ll M X^{-(4-j)a}$ for $j=0,\ldots,3$. Consequently $W_7=O(MX^{-a})$.

## Sharpened interpolation

For a contour of radius $\asymp X^{-t}$ not smaller than the observation scale (constant multiples at equality are harmless), degree-six interpolation gives
```math
 |W|/M\ll X^{-\min\{v+E-6(z-t)-6\mu,\ 7t+a,\ 8t\}}.
```
The observation part is the Lagrange interpolant: each denominator has six separated differences. To bound the remainder, subtract the degree-six Taylor polynomial and split the remaining function as $W_7\xi^7+\xi^8 F(\xi)$ with $F=O(M)$ on a fixed disk. The degree-seven monomial remainder equals $W_7\prod(\xi-\xi_i)$. For the other term use the complex Lagrange remainder integral on a larger constant multiple of the given contour radius, containing the seven interpolation nodes and the evaluation point. Its absolute bound is $O(MX^{-8t})$, with no separation loss on this remainder. The ordinary degrees seven and eight give the additional bounds with exponents $`\min\{v+E-K(z-t)-K\mu,(K+1)t\}`$ for $K=7,8$.

## Multiple flags with outside roots

Select the nearest $`k\in\{1,2,3\}`$ poles and let $b$ be the sum of the exponents of the outside roots. Factor only the selected poles into the monic polynomial $P$, and multiply normalized cofactor column $j$ by $\xi^{j\bmod k}P^{\lfloor j/k\rfloor}$. The large contour is centered at the stage origin with radius exponent $R$ between the selected and excluded exponents. For $k<3$ take
```math
 R=\max\{s_{k+1}+\varepsilon,\ [6(z+\mu)-v-E+2b]/(6-2k)+\varepsilon,\ [2b+6\mu]/(7-2k)+\varepsilon\},
 \qquad \varepsilon=10^{-4}.
```
With $R<s_k$, the ordinary degree-six estimates show $M|W|/|U|^2=o(1)$ there. For $k=3$ take $R=a+\varepsilon$. Since $R>a$ but $R<w$, $|U|\asymp M X^{-(3R+a)}$. The improved degree-six remainder beats $X^{-2(3R+a)}$: its two tail margins are $R-a$ and $2(R-a)$. The observation term is controlled when $v+E-6(z+\mu)>2a$. Thus all regular parts have coefficient costs at most $(n-j)R+O(1)$ in Taylor degree $n$.

Partition the selected roots into consecutive flags separated by power gaps. Let $t$ be an exponent on the boundary of a flag, and write
```math
 d(t)=\sum_{\rm all}\min(t,s_i),\qquad c(t)=\sum_{\rm selected}\min(t,s_i).
```
On a bounding circle at that exponent, $|U|/M\asymp X^{-d(t)}$ and the monic multiplier has cost $-jc(t)/k+O(1)$. The sharper interpolation or the other two interpolation degrees give a lower bound $\beta(t)$ for the exponent saving in $M|W|/|U|^2$. Take the smaller value on the inner and outer bounding circles of a flag, subtracting $8\mu$, to obtain $\beta_i$. Write $r_i$ for its inner radius exponent, $t_i$ for its outer one, $g_i$ for the number of roots in it, and $J_i=c(t_i)/k+\beta_i/(2k)$. Annulus projection as in the [three-flag lemma](cap-630-three-flags.md) bounds its principal Taylor coefficients, now with degree cost $r_i$.

If a root in the nearest flag is at the stage width, excise its $O(X^{-z-\mu})$ child interval, also doing so for any other root of that flag at the stage width. At remaining observations the corresponding principal part is the actual rational term minus its analytic Cauchy projection on the flag's outer circle. The outer projection has the same bound as above; pointwise each excision costs at most two powers of $X^\mu$ per Catalan order, absorbed by $8\mu$. The effective index bound is at least $c(t_i)/k$ since the observation point lies within that outer circle. As in the earlier stage-width argument, arbitrary principal vectors can be placed first, which deletes that many highest degrees of the other columns; the loss formula is unchanged with $r_i=z$. Each excised child is reclassified at its own stage. The Catalan remainder itself is valid at the retained observations since $v-E>0$ by a fixed margin, even with the excision losses.

The flag spaces have dimension at most $g_i(2N-1-\lfloor j/k\rfloor)$ at Catalan order $N$. The rank bound, degree ordering and index ordering from the three-flag lemma now yield the simplex saving
```math
\begin{aligned}
 \mathcal G(x)
 &=2z-p_*-R+2\sum_i (R-r_i)x_i
 \\ &\quad+\sum_i \left(\tfrac{r_i+J_i}{2}+\tfrac{\beta_i}{4g_i}-R\right)x_i^2
 \\ &\quad+\sum_{i\lt j}(\min(r_i,r_j)+\min(J_i,J_j)-2R)x_i x_j,\qquad
 x_i\ge0,\ \sum_i x_i\le1.
\end{aligned}
```
A positive uniform margin gives the auxiliary relation linear in the cofactor, hence boundedly many points by Bézout on the relatively open stage. The root-free method is also available when $`R=2z-p_*-\varepsilon`$ encloses a pole-free observation disk and the degree-seven interpolation inequalities hold.

At a fixed method and interpolation orders, $c(t)$ and $d(t)$ are affine in the sorted exponents; for vertex checking use those affine formulas even at corners outside the sorted polytope. The bound $\beta_i$ is concave. The remaining non-affine dependence on $R$ in $\mathcal G$ is $-(1-\sum x_i)^2 R$, with the appropriate nonpositive coefficient. These facts justify the same exact vertex and simplex-face checks as before.

## Exact sector certificate and scope

The [BigInt checker](check_cap_630_four_root_sectors.js) certifies ten closed boxes, each intersected with the base-strip and jet inequalities above. It tests all 640 vertices and each stationary face of the corresponding simplex. These include sectors requiring a grouped flag, sectors meeting a stage-width nearest root, and cases with a separated fourth root and three retained poles. The checker uses only degree six on the principal contours for these boxes. A larger adaptive cover was explored separately but not completed; the sectors are the entire claim of this checkpoint.

## A real-strip obstruction to the jet-only approach

The comparable four-root case is not merely an artifact of ignoring the one-sided strip. Let $h=0.161$, $z=0.165$, $a=0.116$, $\lambda=X^{-a}$ and $L=X^{-z}$. Set $D=1$, $B=-2 f_{\le3}-10\lambda^4$ and $A=-[Bf+f^2]_{\le6}$, where brackets mean Taylor truncation. Then
```math
 U=10(\xi^4-\lambda^4)+O(\xi^5),\qquad
 W=80\lambda^4\xi^7+(25-90\lambda^4)\xi^8+O(\xi^9).
```
The rescaled slope near $\xi=\lambda t$ converges to $10(t^4-1)$ after division by $\lambda^4$. Thus four roots have radius comparable to $\lambda$. On $L/2\le\xi\le L$, $U<0$, $W>0$ for large $X$, and the small root of $e^2+Ue+W=0$ is positive and of size $O(W/|U|)=O(X^{-8z+4a})=O(X^{-0.856})$. This is inside the positive strip of width $X^{-v}=X^{-0.839}$. Here $`a>2z-p_*`$ and the four-way cluster indeed lies outside the basic pole-free condition. The example gives real curves and real observations; it supplies neither a counterexample to the integer strip bound nor integer points with the required ordinates. It shows that the missing comparable-root case needs more than proving that the normalized real strip configuration is impossible.
