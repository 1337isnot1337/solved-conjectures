# Adding two depths to lower a tied peak in Erdős #36

**Partial theorem. Independent mathematical review pending.** Suppose the word begins red and ends blue, and a mixture of distance one and the longest distance has nonpositive first variation at every maximum for an open interval of weight ratios below one. We give an ordinary exchange test with **no rank condition**. It works whenever the longest negative run has at most five maxima, with no length bound on the positive runs. It also works for arbitrarily long runs on both signs under an additive condition on the end colors.

The [earlier timing theorem](cyclic-timing.md#below-one) already excludes finite attainment under this open-interval hypothesis. To implement its exceptional transfers by ordinary exchanges it asks for linear equations in the distance span. We use products of shorter exchanges instead. The [case above one](cyclic-timing.md#above-one) already has ordinary exchanges without additional conditions.

## Statement

Use $`L=2n`$ unit cells, $`e=L-1`$, binary red heights $`a_i`$ and blue heights $`b_i=1-a_i`$, each of mass $`n`$. Extend both separately by zero. Assume $`a_0=b_e=1`$. Write
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad C(k)=[a,b]_k,\qquad m=\max C.
```
Call the maximizing integer shifts contacts. The change from adding $`x`$ to red is
```math
 B_x(k)-A_x(k)=[x,b]_k-[a,x]_k-[x,x]_k.
```
For profiles take integrals instead of sums. An ordinary exchange is a nonnegative combination of the on-board differences $`V_s=F_s+F_{-s}`$, where $`F_s(i)=a_{i+s}-a_i`$ if both cells are on board and zero otherwise. For real distances use the same rule on the step functions. Use the original word throughout and require the resulting profile to stay in the unit box. Each exchange preserves mass. A lower real peak excludes finite attainment by the [continuous formulation](https://arxiv.org/pdf/2201.05704#page=2) of [Erdős's problem, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11).

Put
```math
 g_i=a_i+b_{e-i},\qquad h_i=2-g_i,\qquad I=\{i:0\le i\le e,\ g_i>0\}.
```
The hypothesis on the mixture is equivalent to the following two rules by [the unit slope formula](cyclic-timing.md#checking-just-the-two-distances). Interior contacts have both neighbors in the contact set.

* At an interior negative contact $`-j`$ require $`g_j=0`$.
* At an interior positive contact $`j`$ require $`h_{j-1}=0\Rightarrow h_j=0`$.

For a contact $`k=\pm j`$ with $`j>0`$, use the largest integer $`r\ge0`$ for which all shifts from $`k-r`$ to $`k+r`$ are contacts. On the positive side impose also $`h_i=0`$ throughout $`j-r\le i\le j+r-1`$ when choosing $`r`$. Write $`r(k)=r`$. Thus $`r+1\le\min(j,L-j)`$ since zero is inactive. Call a negative contact $`-j`$ exceptional if
```math
 r\ge1,\qquad g_r=0,\qquad g_{j+r}=2,\qquad C(-j-r-1)=m-1,\qquad C(-j+r+1)=m.
 \tag{1}
```
**Theorem.** Ordinary exchanges on the half grid lower the full real peak if the two mixture rules hold and every exceptional radius satisfies
```math
 r-1\in I+I .
 \tag{2}
```
Repetition is allowed. In particular the condition always holds for $`r=1`$. A failure of the test therefore requires a negative run of at least $`2r+2\ge6`$ contacts, with $`g_{r-1}=g_r=0`$ and at most $`\lfloor r/2\rfloor`$ indices of $`I`$ among $`0,\ldots,r-1`$. Indeed in each complementary pair of indices of sum $`r-1`$ at least one must be missing, and a middle index paired to itself must be missing as well. These are restrictions on a failure of this construction. Other exchanges can still work.

## Choice of weights

Put $`R=\max_k r(k)`$ over contacts, $`T=V_e`$, $`\eta=1/(128L)`$ and $`c=1/2+\eta^2/4`$. For $`1\le s\le R+1`$ set
```math
 X_s=V_s+c_s V_{L-s},\qquad
 w_s=(1-c_s)g_{s-1},\qquad
 \alpha_s=\begin{cases}32L & s-1\in I,\\ 1&\text{otherwise}.\end{cases}
```
Take $`c_1=c`$. At $`s\ge2`$ use $`c_s=1/8`$ except in the following situation. If $`g_{s-1}=1`$, exactly one cell at depth $`s-1`$ from the two ends agrees with its respective end. If this cell has an opposite-color neighbor within distance $`s`$, use $`c_s=-1/2`$.

Put $`D_s=F_s-F_{-s}`$. Set $`y=\eta(D_1-D_e)`$ if $`g_1=0`$ and $`y=0`$ otherwise. Let $`Y`$ mean $`-y`$ on the first half and $`+y`$ on the second half of every cell. Use the polynomial change
```math
 x(t)=\sum_{s=1}^{R+1}\alpha_s t^{2s+1} X_s + \alpha_1 t^3 Y.
 \tag{3}
```

For small positive $`t`$ this is feasible. At the first step the odd part vanishes outside the support of the mean, which moves both end cells and both sides of every color change. The odd entries have size at most $`2\eta`$, strictly smaller than the nonzero mean entries before the common factor. By induction all cells of depth at most $`s-2`$ have moved strictly inward before step $`s`$. For positive $`c_s`$ both new cells at depth $`s-1`$ are reached, by distance $`s-1`$ if unlike the end and by the long exchange otherwise. In the negative-coefficient case the new cell agreeing with its end has already moved or $`V_s`$ moves it by at least one, more than the possible cost $`1/2`$. The other new cell differs from its end. At depths exceeding $`s-1`$ only the inward short exchange acts. Thus every first nonzero change is inward.

Use the [half-cell identity](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell). Summing $`V_j+V_{j+1}-2V_{j+1/2}`$ over $`1\le j\lt e`$ realizes the odd shape for $`D_1-D_e`$, by telescoping the forward and backward differences. Thus (3) uses signed coefficients tending to zero. Weighting every positive half-grid distance less than $`L`$ by $`1/L`$ implements $`b-a`$ since each color occupies $`L`$ half cells. Subtract the signed coefficients from these weights. For small $`t`$ all are nonnegative and the resulting red density is $`b-x(t)`$. Complementation reverses lags. It remains to prove strict descent for $`a+x(t)`$.

## Linear terms

For computations at a negative contact swap the colors and use its positive magnitude $`j`$. This negates the changes and preserves the measured slope. In this paragraph and the next, use $`a,b,C`$ in the chosen order. Set
```math
 p_t=(a_t,b_{e-t}),\qquad z_v=(b_v,a_{e-v}),\qquad
 P_{s,t}=(1-c_s)p_t+c_s(a_{L-s+t},b_{s-1-t}).
```
The second pair is read from the opposite ends. Write $`\mathbf1=(1,1)`$. For $`s\le q\le L-s`$ the boundary identity is
```math
 B_{X_s}(q)=2\Delta_s C(q)
 +\sum_{t=0}^{s-1}\big(P_{s,t}\cdot z_{q+t}-p_t\cdot z_{q-s+t}\big),
 \tag{4}
```
where $`\Delta_s C(q)=C(q-s)+C(q+s)-2C(q)`$. Indeed replacing the two changes by full-line second differences gives the first term. At inward offset $`t`$ the short exchange restores the missing neighbor with the original bit and the long one adds the difference to the opposite bit at depth $`s-1-t`$. At exterior offset $`t-s`$ we remove the smoothed bit. This is [the cyclic calculation](cyclic-propagation.md#circular-differences-and-the-first-move) with varying long weight.

For a positive contact $`z_v=0`$ on $`[j-r,j+r-1]`$. For a negative contact $`z_v=0`$ on $`[j-r+1,j+r-1]`$ and $`p_0=0`$. Hence all slopes through $`s=r`$ vanish. At $`s=r+1`$ write $`d=2m-C(j-s)-C(j+s)`$. The positive slope is
```math
 -2d-h_{j-s}+(1-c_s)(a_{s-1},b_{e-s+1})\cdot z_{j+r},
```
with the bits here in original order. The last term is strictly below two by the choices of $`c_s`$. If $`d=0`$ and $`r\ge1`$ then $`h_{j+r}=0`$ by the second rule at $`j+r`$. Maximality forces $`h_{j-s}>0`$. At $`r=0`$ the slope is $`-2d-h_{j-1}+(1-c)h_j`$, strictly negative by the rule and the definition of radius.

For a negative contact $`d\ge1`$. At $`r=0`$ the slope is $`-2d+c g_j\lt0`$. At $`r\ge1`$ it equals
```math
 -2d + P_{s,s-1}\cdot z_{j+r}-p_1\cdot z_{j-r}.
```
The two coordinates of $`P_{s,s-1}`$ are at most one. Equality of the slope to zero requires $`d=1`$ and $`g_{j+r}=2`$. The outer neighbor beyond this run is then inactive by the first rule. Thus the nearer flank extends at least one step further, so $`g_{j-r}=0`$. The sum of the coordinates of $`P_{s,s-1}`$ is $`2-w_s`$. Therefore equality occurs precisely at the exceptional contacts.

## The first product

Let $`Q(u,v)=[u,v]+[v,u]`$ as a function of lag. For $`i,s\ge1`$ and a contact of radius $`r`$,
```math
 \begin{aligned}
 Q(X_i,X_s)(j)&=0 &&(i+s\le r),
 \\ Q(X_i,X_s)(j)&=w_i+w_s-2 &&(i+s=r+1,\ \text{exceptional}).
 \end{aligned}
 \tag{5}
```
For the proof put $`Z_s(v)=(-X_s(v),X_s(e-v))`$ with the same orientation as (4). On $`s\le v\le e-s`$ it is $`\Delta_s z_v`$. Applying $`\Delta_i`$ to $`B_{X_s}`$ gives
```math
 Q(X_i,X_s)(j)=-\Delta_i B_{X_s}(j)
 +\sum_{t=0}^{i-1}\big(p_t\cdot Z_s(j-i+t)-P_{i,t}\cdot Z_s(j+t)\big).
 \tag{6}
```
Indeed the full differences of the two original colors are $`X_i,-X_i`$ plus the errors subtracted in (4). Pairing these errors with $`X_s`$ gives exactly the sum. All the sampled $`Z_s`$ here are interior values when $`i+s\le r+1`$, since $`j\ge r+1`$ and $`L-j\ge r+1`$.

For $`i+s\le r`$, (4) vanishes at $`j,j\pm i`$. Its possible leftmost negative-side term at index $`j-r`$ has coefficient $`p_0=0`$. The same applies to the correction sum in (6). At an exceptional contact the zero block extends through $`j-r`$ and $`z_{j+r}=\mathbf1`$. Now take $`i+s=r+1`$. The value at $`j-i`$ is still zero, with a possible exterior bit at $`j-r-1`$ killed by $`p_0`$. At $`j+i`$ the value is $`-2+P_{s,s-1}\cdot\mathbf1=-w_s`$. In (6) only the final subtraction survives, giving $`-(2-w_i)`$. This proves (5).

Consider an exceptional $`r\ge2`$. The autocorrelation of the even part of (3) at degree $`2r+4`$ has coefficient
```math
 A_*=\frac12\sum_{i+s=r+1}\alpha_i\alpha_s(w_i+w_s-2).
```
Put $`M=32L`$. Every term with both indices minus one in $`I`$ has $`w_i+w_s-2\ge3/8`$. Indeed each weight is at least $`7/8`$. Take the larger index $`i\ge2`$. If $`g_{i-1}=2`$ then $`w_i=7/4`$. If $`g_{i-1}=1`$ its agreeing cell has the opposite color at depth $`r`$ on its own side, only $`s\le i`$ steps away. Thus $`w_i=3/2`$. At least one such ordered pair exists by (2). Every remaining summand before halving is at least $`-2M`$. Hence
```math
 A_*\ge 3M^2/16-rM\ge 5M^2/32.
 \tag{7}
```

## The half-cell terms

Return to the original order of colors. The odd term is used only when $`g_1=0`$. We check all half-grid knots. Write $`d(t)`$ for the even part of (3) and $`u(t)=\alpha_1t^3y`$. Thus the two changes in each cell are $`d(t)-u(t),d(t)+u(t)`$. For native vectors write
```math
 P_y(k)=[y,b]_k+[a,y]_k,\qquad
 N(v,y)(k)=[v,y]_k-[y,v]_k.
```
The linear term at $`k+1/2`$ is the average of the two native linear terms plus $`(P_u(k+1)-P_u(k))/2`$. The autocorrelation at integer $`k`$ is $`A_d(k)+A_u(k)`$. At $`k+1/2`$ it is
```math
 \tfrac12\big((A_d-A_u)(k)+(A_d-A_u)(k+1)+N(d,u)(k)-N(d,u)(k+1)\big).
 \tag{8}
```
These follow by splitting the product on its two phases.

At a contact of positive radius, $`P_y(k)=0`$. Indeed the full centered difference $`\nabla a(i)=a_{i+1}-a_{i-1}`$ equals $`D_1`$ plus
```math
 a_0(\mathbf e_{-1}+\mathbf e_0)-a_e(\mathbf e_e+\mathbf e_L)
```
where $`\mathbf e_i`$ is the unit vector. The analogous formula for $`b`$ uses $`-D_1`$. Hence the full centered differences give $`2(C(k-1)-C(k+1))=0`$ in $`P_{D_1}`$ before the boundary terms. On the positive side the boundary terms see $`h_{j-1}=h_j=0`$. On the negative side their multipliers vanish. Also $`D_e=-\mathbf e_0-\mathbf e_e`$ gives $`P_{D_e}(j)=-h_j`$ and $`P_{D_e}(-j)=g_j`$.

If a contact edge has an endpoint of radius zero its leading linear term is strictly negative. In the first column every nonzero slope is at most $`-1/2`$ except possibly at a positive interior contact with $`h_{j-1}=1,h_j=2`$. Both neighbors of that contact have radius zero and neither is another such exception. Thus the sum on the edge is at most $`-1/2`$. The extra difference from $`P_y`$ has size at most $`4L\eta`$, which suffices.

At any contact of radius $`r\ge2`$,
```math
 A_y(j)=0,\qquad N(X_s,y)(j)=0\quad(1\le s\lt r).
 \tag{9}
```
For the second assertion use the centered difference of $`B_{X_s}`$. At $`j-1,j+1`$ both slopes vanish by (4). In orientation at positive magnitude, the centered difference equals $`-N(X_s,D_1)(j)`$ plus boundary terms seeing only $`X_s`$ at $`j-1,j`$ and their reflections. For a positive contact these cells see constant blocks through distance $`s`$. For a negative contact the boundary multipliers vanish after swapping. The term $`N(X_s,D_e)`$ uses only the cells at $`j`$ and its reflection, again zero by the blocks. Both $`N`$ and the autocorrelations are unchanged by simultaneously negating the two vectors.

For the first assertion put $`J_i=a_i-a_{i-1}`$ on $`1\le i\le e`$, zero elsewhere. Then $`V_1(i)=J_{i+1}-J_i`$ and $`D_1(i)=J_{i+1}+J_i`$. At radius at least two, $`A_{V_1}(j)=0`$ by (5) and vanishing of the end products with $`T`$. Moreover $`[J,J]_j=0`$ by [the unit forward identity](jump-distances.md#proof-by-jump-distances), because the unit slope and the two neighboring deficits vanish. Thus $`A_{D_1}(j)=4[J,J]_j-A_{V_1}(j)=0`$. All products with $`D_e`$ vanish at this lag by the same constant blocks.

At an exceptional radius one, $`g_1=0`$ and $`g_{j-1}=g_j=0,\ g_{j+1}=2`$. The unit forward identity at negative contacts says $`[J,J]_v=C(-v-1)+C(-v+1)-2m`$. At $`v=j-1,j,j+1`$ this gives $`0,0,-1`$. Direct substitution using the two formulas for $`V_1,D_1`$ and the endpoint vectors gives
```math
 \begin{aligned}
 A_{X_1}(j)&=1-2c,\qquad A_y(j)=\eta^2,
 \\ N(X_1,y)(j)&=-2c\eta .
 \end{aligned}
```
Indeed $`N(V_1,D_1)=2`$, $`N(T,D_1)=-2`$ and $`N(V_1,D_e)=2`$ there. The integer autocorrelation coefficient divided by $`\alpha_1^2`$ is $`1-2c+\eta^2=\eta^2/2>0`$.

## Comparison of degrees

At an integer contact of radius $`r`$ the first possible slope has degree $`2r+3`$. Products of the even terms before degree $`2r+4`$ vanish by (5). The odd square is harmless by (9) for $`r\ge2`$ and enters at degree six for $`r=1`$. Thus every nonexceptional contact falls at degree $`2r+3`$ and every exceptional one falls at degree $`2r+4`$ by (7) or the radius-one computation.

Consider a half step between contacts with minimum radius $`r\ge1`$. All odd linear terms vanish. By (8) and (9) no product appears before degree $`2r+4`$. If any endpoint of minimum radius is nonexceptional, its slope therefore suffices. Otherwise the exceptional endpoint $`-j`$ is unique at this radius. Indeed its outward neighbor has smaller radius, and its inward neighbor cannot be exceptional with the same radius, since the run extends to magnitude $`j+r`$. Thus the midpoint has magnitude $`j-1/2`$ with the other endpoint of greater radius. Only the contributions at $`j`$ remain at degree $`2r+4`$ in (8).

For $`r=1`$, twice this midpoint coefficient divided by $`\alpha_1^2`$ is
```math
 1-2c-\eta^2+2c\eta>0 .
```
For $`r\ge2`$ twice the coefficient is $`A_*-\alpha_1\alpha_r N(X_r,y)(j)`$. Since $`|X_r|\le3`$ and $`|y|\le2\eta`$ entrywise, the error is at most $`12L\eta M^2`$, smaller than (7). Thus every tied midpoint falls strictly. All remaining half-grid knots have original slack. The new overlap is affine between successive half-grid knots, proving the theorem.

## Two further ways to handle a missing sum

**A longer exchange at the same step.** Let $`p`$ be the first positive depth with $`g_p\lt2`$. In place of (2) at an exceptional radius $`r`$ it suffices to have
```math
 g_r=g_{r+1}=\cdots=g_{r+p}=0 .
 \tag{10}
```
In particular this handles some words with many consecutive zeros. Whenever (2) fails and (10) holds add $`V_{L-r-p-1}/8`$ to $`X_{r+1}`$, once per such radius. All other exceptional radii must satisfy (2) or (10).

Indeed $`p\le r`$ and $`2r+1\le L-1`$. This exchange pairs left depth $`t`$ to right depth $`r+p-t`$ for $`0\le t\le r+p`$. Both bits agree if $`t\lt p`$ or $`t>r`$. Consequently the exchange acts only at depths $`p`$ through $`r`$. At depth $`r`$ its left and right values before division by eight are $`a_{e-p}`$ and $`-b_p`$. Their absolute values sum to $`2-g_p>0`$.

At contacts of radius greater than $`r`$ the slope vanishes by the zero blocks. At radius $`r`$ only the last two entries can contribute. On the positive side the cost is at most $`2/8`$ against a strict slope of size at least one, since $`g_r=0`$. On the negative side the contribution is nonpositive and at an exceptional contact it is $`-(2-g_p)/8`$. At smaller radii the earlier leading term has already acted.

Here are the product details for using several such additions. At a contact of radius $`v`$ an addition in column $`s`$ paired with an original column $`i`$ gives zero if $`i+s\le v`$. Its partners and both neighbors used by the original column are in the constant blocks. At a remaining exceptional contact with $`i+s=v+1`$ the same holds except at depth $`s-1`$, where the outer neighbors at magnitude $`j+v`$ give values $`1,-1`$ for the original column on the two sides. Hence the product contributes nonnegatively to the autocorrelation. Two additions cannot meet at those separations since each occupies only depths up to its index minus one, and $`v+1\le j\le L-v-1`$. The odd cross terms in (9) still vanish by the same blocks and the bound $`|X_s|\le3`$ still holds. Thus the proof applies with the stated change.

**A last direction.** More generally let $`r`$ be the least exceptional radius still untreated. Collect every untreated contact at that radius, every other exceptional contact at that radius, and **all** contacts of larger radius. It suffices to find an ordinary native direction strictly lowering those contacts to first order. This is automatic for at most two such contacts by the [two-contact theorem](two-active-distances.md).

Indeed truncate the construction after $`X_{r+1}`$. Substitute $`t=u^2`$ and add $`u^{4r+7}`$ times that direction. All contacts of smaller radius have already fallen, as have all nonexceptional contacts of radius $`r`$. At remaining contacts all the earlier coefficients vanish and the new slope precedes every possible product. The same comparison applies at midpoints, using (8) and (9) and averaging the new endpoint slopes. An added inward column preserves the first inward sign. This argument needs no information about the signs of products at the untreated radius.

## Examples and reproduction

The [checker](check_additive_depths.py) computes the leading coefficients directly from the half-cell exchanges at all original maximizing knots and midpoints. It also checks (4) and (6) on all 256 binary words of length eight, using both endpoint values 0 and 1 for each long coefficient. The identities are affine in each coefficient separately. It checks all 178 words through twenty cells in the below-one case left by the earlier above-one argument, including the four requiring an exceptional transfer there. The following words have every cell in a maximizing pair.

```text
A  10011000000001011111111001110110010010
B  11010000001110000010101111111100
C  1000100000011011110000011110011111111000
D  1100001110001000000000101111111111111100011000
```

At $`t=2^{-40}`$ the checker constructs the actual nonnegative coefficients for the complement, checks the box and balance and evaluates all overlaps exactly.

| Word | Original raw peak | Exceptional contacts | New maximizing shift |
| --- | ---: | --- | ---: |
| A | 9 | −12 | 12 |
| B | 8 | −8 | 8 |
| C | 10 | −8 | 8 |
| D | 12 | −19, −18 | 18 |

D has ten consecutive negative contacts. Its exceptional radii are three and four. The respective sums in (2) can use $`0+2`$ and $`1+2`$. In contrast, the word `1000000011101001111000101011110110` fails (2) at radius two since $`g_1=g_2=0`$. The only exceptional contact there is $`-6`$, of maximum radius, so the last-direction argument applies with $`V_6`$. Distance seven with weight one third also lowers its raw peak by $`5/9`$. On `10000000111000111100010011111110` the first four values of the end statistic are 2,0,0,0. The radius-two exception fails (2) and satisfies (10). The checker verifies the extra long exchange in (3) on this word. None of these examples is evidence of an obstruction to all exchanges.

Run `python3 -I -O -B check_additive_depths.py` with Python 3.12 in this directory. These are author checks of the construction. The case where (2) fails, words without the initial weak mixture and the general problem of [Erdős #36](https://github.com/1337isnot1337/solved-conjectures/issues/1278) remain open in general.
