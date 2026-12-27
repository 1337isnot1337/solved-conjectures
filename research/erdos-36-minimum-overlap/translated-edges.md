# A position-dependent odd change and its translates

**Partial theorem for Erdős #36.** Suppose a balanced word of at least eight cells has opposite end colors. If the cyclic exchange at distance one has nonpositive first variation at every maximizing integer shift, the word cannot attain the limiting minimum overlap. This conclusion has **no rank condition**. It includes the case where only equal initial weights work, even when the far end of a negative run and a positive change of color both obstruct the earlier constructions.

For ordinary nonnegative exchanges we prove the same strict improvement when the native even and odd distance spaces both have full possible rank. We give weaker sufficient linear tests as well. The [previous theorem](inner-contacts.md) gives ordinary exchanges at arbitrary ranks when there is no tight negative outer endpoint on a run of length at least three.

## Statement and notation

Use the conventions and [pulse](inner-contacts.md#notation-and-path) of the previous proof. Take $`L=2n\ge8`$, $`e=L-1`$, red indicators $`a`$ and blue indicators $`b`$ of mass $`n`$, with $`a_0=b_e=1`$. Extend each separately by zero. Write
```math
 [x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,
 \quad g_j=a_j+b_{e-j},\quad h_j=2-g_j .
```
Use $`g,h`$ on the board. Write $`F_s(i)=a_{i+s}-a_i`$ if both cells lie on the board, zero otherwise, and
```math
 V_s=F_s+F_{-s},\quad D_s=F_s-F_{-s},\quad U_s=V_s+V_{L-s},
 \quad T=V_e,\quad \sigma=b-a .
```
For $`1\le s\le e`$ let the $`V_s`$ span $`\mathcal V`$ and the $`D_s`$ span $`\mathcal D`$. These are contained in the orthogonal complements of $`\mathbf1`$ and $`\sigma`$ respectively, by pairing neighbors.

Call $`k=\pm j`$, $`j>0`$, a contact if $`C(k)=m`$. For native vectors use
```math
 B_x=[x,b]-[a,x],\qquad P_y=[y,b]+[a,y],\qquad H_k y=P_y(k+1)-P_y(k).
```
Assume $`B_{U_1}\le0`$ on the contacts. Equivalently every interior negative contact has $`g_j=0`$. Among contacts of zero slope, mark the positive ones with $`h_j>0`$ and the negative ones with $`g_j>0`$. By the [unit formulas](inner-contacts.md#first-variation), positive marks are interior with $`h_{j-1}=0`$ and negative marks are run endpoints with $`g_j=2`$ and deficit one beyond the endpoint. All other zero-slope contacts are called unmarked. They are interior, with $`h_{j-1}=h_j=0`$ on the positive side and $`g_j=0`$ on the negative side.

## Two linear requirements

Let $`M_1`$ be the support of $`U_1`$. Suppose there are native vectors $`y,d`$ with the following properties.

1. The vector $`y`$ is supported on $`M_1`$. On every edge $`k,k+1`$ of zero-slope contacts, $`H_k y`$ is zero if both ends are unmarked and strictly negative otherwise.
2. The vector $`d`$ has sum zero, $`\sigma_i d_i\ge0`$ off $`M_1`$, and $`B_d(k)\lt0`$ at every unmarked contact. There is no condition on $`B_d`$ at the marks.

Then a balanced profile strictly improves the full peak. If $`y\in\mathcal D`$ and $`d\in\mathcal V`$, ordinary distance exchanges give such an improvement.

Indeed use $`S=-1,+1`$ on successive halves of each cell and add to red
```math
 t\big(U_1+\epsilon S y+ f(V_1+S D_1)\big)+t^2(A d-3\tau T).
 \tag{1}
```
Choose $`\epsilon>0`$ small, then $`A`$ large, then $`\tau`$ large, then choose the earlier symmetric pulse $`f`$ with integral zero on each half, $`f\ge-1/8`$, $`\int f^2=\tau`$ and arbitrarily small $`\int |f|`$. Finally take $`t>0`$ small. We can keep the pulse cuts rational.

Before adding the pulse the first-order change at a midpoint is half the sum of the two native slopes, with the additional term $`\epsilon H_k y/2`$. Thus all open edges touching a mark or a strict endpoint decrease at first order, by taking $`\epsilon`$ small and interpolating on the half grid. This remains true after the pulse since its slope vanishes near either endpoint and is uniformly small elsewhere. On the other edges its slope vanishes identically.

At every unmarked knot or edge, the [pulse square is identically zero](inner-contacts.md#the-pulse-at-the-marked-knots) and so is the slope of $`T`$. The second-order change is strictly negative since $`A B_d`$ dominates the bounded autocorrelation of $`U_1+\epsilon S y`$ and the mixed pulse terms are uniformly small. At a mark the pulse square combined with $`-3\tau T`$ gives gain at least $`\tau`$ and the mixed terms vanish, so we can absorb the cost of $`A d`$. The support and signs in the two requirements give the box for small $`t`$. The odd terms and the pulse have integral zero within each cell. Interpolation on the final grid proves the claim for every real shift. Under the span conditions the same [mask and complement identities](inner-contacts.md#notation-and-path) give ordinary coefficients.

## Separating the edges

Put $`J_i=a_i-a_{i-1}`$ at internal cuts $`1\le i\le e`$, zero elsewhere, and $`R_j=[J,J]_j`$. Let $`x_i=i-e/2`$. Take
```math
 (e-1)/2\lt c\lt e/2,\qquad
 y=xV_1-cD_e+\lambda U_1+e(D_e-D_1),
 \tag{2}
```
where the product is pointwise. Choose $`\lambda`$ so that $`\sigma\cdot y=0`$, possible since $`\sigma\cdot U_1>0`$. Every summand is supported on $`M_1`$. If $`\dim\mathcal D=L-1`$ then $`y\in\mathcal D`$.

Fix an edge of zero-slope contacts at magnitudes $`j,j+1`$. Let $`H^+=H_j`$, $`H^-=H_{-j-1}`$ in increasing signed order. Their entries are
```math
 H^-_i=-J_{i+j+1}-J_{i-j},\qquad
 H^+_i=H^-_i-\mathbf1_{i=j}-\mathbf1_{i=e-j}.
```
Substitute $`V_1(i)=J_{i+1}-J_i`$. In the expansion of the second identity, a pair of jumps at distance $`j`$ has weights differing by $`j+1`$ and one at distance $`j+1`$ by $`-j`$, giving
```math
 H^- V_1=0,\qquad H^-(xV_1)=(j+1)R_j-jR_{j+1}.
 \tag{3}
```

On a positive edge $`h_{j-1}=h_j=0`$, so $`R_j=0`$, $`R_{j+1}=h_{j+1}`$ by the unit jump identity. The two extra entries in $`H^+`$ see $`V_1(j)=-b_{j+1}`$ and $`V_1(e-j)=a_{e-j-1}`$. Hence $`H^+(xV_1)=-e h_{j+1}/2`$. Directly $`H^+ U_1=0`$, $`H^+D_e=-h_{j+1}`$ and $`H^+(D_e-D_1)=0`$. Thus
```math
 H^+ y=(c-e/2)h_{j+1}.
```

On a negative edge $`g_j,g_{j+1}\in\{0,2\}`$. At each such magnitude $`i`$ the unit jump identity gives $`R_i=-g_i/2`$. We have $`H^- U_1=0`$ since $`J_{j+1}=J_{e-j}`$, and $`H^-D_e=g_{j+1}-g_j`$. Expanding $`D_1(i)=J_{i+1}+J_i`$ gives $`H^-D_1=-2(R_j+R_{j+1})`$, hence $`H^- D_1=g_{j+1}+g_j`$ since the deficits beyond this edge are $`g_j/2,g_{j+1}/2`$. Therefore
```math
 H^- y=(j/2-c)g_{j+1}+(c-(j+1)/2-2e)g_j .
```
Both coefficients are negative. This proves the first requirement.

## Turning edge changes into native directions

Extend $`y`$ by zero. For $`r\ge1`$ take the full-line difference $`y_{i-r}-y_{i+r}`$. Restrict it to the board and subtract its on-board sum at cell zero. Call the resulting balanced vector $`W_r`$. For an unmarked contact $`k`$ define its radius as in [the previous argument](inner-contacts.md#notation-and-path). We show that if its radius is at least $`r`$ then
```math
 B_{U_{r+1}}(k)\le0,\qquad
 B_{U_{r+1}}(k)=0\Longrightarrow
 \begin{cases}
  B_{W_r}(k)=0 & \text{at radius greater than }r,
\\ B_{W_r}(k)\lt0 & \text{at radius exactly }r.
 \end{cases}
 \tag{4}
```

Use [the cyclic slope formula](cyclic-timing.md#where-the-next-cyclic-slope-acts) with $`d_s(k)=2m-C(k-s)-C(k+s)`$. The slopes vanish at radius greater than $`r`$. At radius $`r`$ they are
```math
 \begin{aligned}
 B_{U_{r+1}}(j)&=-2d_{r+1}(j)-h_{j-r-1},
\\ B_{U_{r+1}}(-j)&=-2d_{r+1}(-j)+g_{j+r}
       -b_1a_{j-r}-a_{e-1}b_{e-j+r}.
 \end{aligned}
```
The negative line has $`d_{r+1}\ge1`$ because the radius there concerns only contacts. Suppose the slope vanishes at radius exactly $`r`$.

* In the positive case $`d_{r+1}=h_{j-r-1}=0`$, so maximality implies $`h_{j+r}>0`$. All shifts of the interval $`[j-r,j+r]`$ are unmarked except for its last one, a positive mark.
* In the negative case $`d_{r+1}=1`$ and $`g_{j+r}=2`$. Thus $`-(j+r)`$ cannot be interior and the missing count is outward. The inward shift of magnitude $`j-r-1`$ is active, giving $`g_{j-r}=0`$. The only mark in $`[-j-r,-j+r]`$ is its first shift, a negative mark.

At radius greater than $`r`$ all shifts in $`[k-r,k+r]`$ are unmarked. For the full-line difference the slope at $`k`$ is exactly
```math
 P_y(k+r)-P_y(k-r)=\sum_{i=k-r}^{k+r-1} H_i y.
 \tag{5}
```
This follows by shifting indices in the two brackets. The correction at cell zero sees $`b_j=0`$ on the positive side or $`a_j=0`$ on the negative side. The difference between the restricted and full-line slopes is
```math
 \begin{cases}
 \displaystyle\sum_{s=0}^{r-1}\big(y_s b_{j-r+s}+y_{e-s}a_{e-j+r-s}\big)&(k=j),
\\ \displaystyle-\sum_{s=0}^{r-1}\big(y_s a_{j-r+s}+y_{e-s}b_{e-j+r-s}\big)&(k=-j).
 \end{cases}
```
Indeed only the deleted exterior strips of length $`r`$ can contribute. In all zero-slope cases above these terms vanish by the zero blocks of $`h`$ or $`g`$, including the extra $`g_{j-r}=0`$ just proved. Hence (5) applies, and the first requirement proves (4).

For each $`r`$ through the largest unmarked radius put $`X_r=U_{r+1}+\rho W_r`$ with a common small $`\rho>0`$. The columns have strictly negative slope at their respective radii and zero at larger ones. The linear combination
```math
 d=\sum_{r\ge1}\delta^r X_r
```
with $`\delta>0`$ sufficiently small therefore has strictly negative slopes on all unmarked contacts. The empty sum is allowed.

To check signs off $`M_1`$, if $`W_r(i)`$ is nonzero outside that set then $`i-r`$ or $`i+r`$ belongs to $`M_1`$. If this neighbor differs from cell $`i`$, the cyclic column $`U_r`$ acts at $`i`$. If it agrees, one of its two cyclic neighbors differs and is at cyclic displacement $`\pm(r-1)`$ or $`\pm(r+1)`$ from $`i`$. Thus the first nonzero cyclic column acting there has index at most $`r+1`$. Choose $`\rho`$ small enough to preserve every strict movement at its first column. The leading sign for small $`\delta`$ is inward wherever there is motion. This proves the second requirement.

If $`\dim\mathcal V=L-1`$ then all the balanced $`W_r`$ are available. More generally, columns with no vanishing exit need no correction. At the others one may replace $`W_r`$ by a vector in $`\mathcal V`$ having the same slopes at the radius-$`r`$ zero exits and at larger radii, and supported on cells reached by $`U_1,\ldots,U_{r+1}`$. These are linear conditions. Likewise (2) is only one way to obtain the required odd signs. For unrestricted profiles the two span conditions are unnecessary.

Rescaling each cell to length $`1/n`$ gives a competitor on $`[-1,1]`$ of mass one and peak strictly below $`m/n`$. The [continuous formulation](https://arxiv.org/pdf/2201.05704#page=2) of [Erdős's question](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) now excludes finite attainment for the entire weak cyclic class. In particular, a finite attainer with opposite ends and $`L\ge8`$ would need an interior negative contact $`-j`$ with $`g_j>0`$. The argument says nothing conclusive about such words or general matching ends. It does not settle universal ordinary exchange descent or the limiting constant.

## Exact checks and examples

Run `python3 -I -O -B check_translated_edges.py` with Python 3.12 in this directory. The [checker](check_translated_edges.py) verifies the signed edge formulas, translations at every vanishing cyclic slope, native feasibility and strict unmarked slopes. It takes $`c=(2e-1)/4`$, clears denominators in (2), applies the balancing correction and uses (4) with rational weights. The resulting directions can be rescaled by positive factors.

For the two span checks it first tries the actual vectors. If either fails, the checker matches the entries outside $`M_1`$ and the values of $`H_k y`$ on all zero-slope edges for the odd vector, or the values of $`B_d(k)`$ at all unmarked contacts for the native vector. Each replacement preserves the respective linear requirement. In the first two examples the direct vectors work. In the last five neither direct vector is in its required span, and both systems of restricted equations succeed.

In all seven examples only equal initial weights work. The first six have a tight negative outer endpoint on a run of at least three. The last row checks a pair of tight negative endpoints together with a positive exit. Each listed exit is a shift where the cyclic slope at its first possible distance is zero and (5) makes the change strict.

| Word | Peak | Even and odd ranks | Marks | Zero exits | $`p`$ |
| --- | ---: | --- | --- | --- | ---: |
| `110100001000111011110100` | 6 | 12, 12 | −8, 2 | none | 732 |
| `10100001001111101111001000` | 6 | 25, 25 | −10, 3 | −9 | 748 |
| `1110000000011011011110111000` | 7 | 24, 24 | −11, 3 | −10 | 886 |
| `101000000110111101100111100010` | 7 | 28, 28 | −9, 3 | −8 | 741 |
| `100001111111011100000110010100` | 7 | 28, 28 | −5, 12 | 11 | 748 |
| `100000101111011111100010000110` | 7 | 28, 28 | −8, −6, 11 | none | 733 |
| `1001111000111111010000000110` | 7 | 25, 26 | −4, −3, 7 | 6 | 754 |

The final comparison constructs coefficients for (1), checks nonnegativity after subtraction from the uniform weights and compares the reconstructed changes to (1) on every piece. It checks balance, the box and the full real peak by [sweeping the slope changes](inner-contacts.md#reproduction-and-scope). The raw drop belongs to $`[2^{-p},2^{1-p})`$. These deliberately small parameters test existence and give no numerical improvement to the best upper bound for the constant.

The [earlier proof](inner-contacts.md) supplies the pulse and the two-phase implementation. The new step is to weight the one-cell column by position, then use translates of the odd change to lower the remaining native slopes. A separate Codex session checked the edge signs, boundary terms and support argument during development. A further independent Codex mathematical review checked the written proof and scope, including the distinction between profile descent and ordinary exchanges. The exact examples are author checks. External review and Lean verification are pending. [Source comparison](review.md) · [Erdős #36 campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
