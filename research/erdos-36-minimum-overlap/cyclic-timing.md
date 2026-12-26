# From a weak mixture of two distances to strict descent in Erdős #36

**Partial theorem. Independent mathematical review pending.** Start a balanced binary word with red and end it with blue. Let $`V_s`$ be the exchange at distance $`s`$, with $`e`$ the largest distance between cells. Write $`B_v(k)`$ for the slope at shift $`k`$ in direction $`v`$ and $`K`$ for the set of maximizing integer shifts. Suppose
```math
 B_{V_1+cV_e}(k)\le0\qquad (k\in K)
 \tag{1}
```
for an open interval of positive $`c`$. Then this word cannot attain the limiting minimum overlap.

* If (1) works anywhere above one, **ordinary nonnegative distance exchanges always lower the full real peak**. There is no rank test, no condition on the positive maximizing runs and no bound on the length or number of runs on either sign.
* If (1) works below one, we give a strict first-order improvement. The construction uses ordinary exchanges directly except at certain explicitly identified depths. There a linear test suffices for ordinary implementation, automatic at full rank. It can succeed even when the transfer itself is outside the span.

The one-cell exchange alone may raise some maxima. The [earlier cyclic proof](cyclic-propagation.md) needed a further deficit inequality at **every interior negative maximum**. We remove that inequality by making a linear decrease arrive before a potentially harmful product on the negative side. A different product still supplies the strict sign on the positive side. The second construction also allows a negative run endpoint where the previous initial move increases the peak.

This gives sufficient conditions for descent. It does not decide whether ordinary exchanges always suffice, whether any finite partition attains the limit, or the value of the constant.

## Checking just the two distances

Take $`L=2n`$ cells numbered from zero through $`e=L-1`$. Write $`a,b`$ for the red and blue indicators of mass $`n`$ each, zero off the board, with $`a_0=b_e=1`$. Put
```math
 [v,w]_k=\sum_i v_iw_{i+k},\quad C(k)=[a,b]_k,\quad
 m=\max C,\quad K=\{k:C(k)=m\}.
```
A member of $`K`$ is a contact, interior if both its neighbors belong to $`K`$. For changes in red, write
```math
 B_v(k)=[v,b]_k-[a,v]_k,\quad A_v(k)=[v,v]_k,\quad
 Q(v,w)(k)=[v,w]_k+[w,v]_k.
```
The exact overlap change is $`B_v-A_v`$. Define
```math
 \begin{aligned}
 V_s(i)&=\sum_{u=i\pm s,\ 0\le u\lt L}(a_u-a_i),
 &T&=V_e=\mathbf e_e-\mathbf e_0,\qquad U_s=V_s+V_{L-s},
 \\ D_s(k)&=2m-C(k-s)-C(k+s),
 &h_j&=b_j+a_{e-j},\qquad g_j=2-h_j=a_j+b_{e-j}.
 \end{aligned}
```
The cyclic direction $`U_s`$ adds the two differences with indices taken modulo $`L`$. A coincident distance counts twice. At contacts the [cyclic boundary formula (2)](cyclic-propagation.md#circular-differences-and-the-first-move) gives
```math
 \begin{aligned}
 B_{V_1+cT}(j)&=-2D_1(j)-h_{j-1}+(1-c)h_j,
 \\ B_{V_1+cT}(-j)&=-2D_1(-j)+c g_j
 \end{aligned}
 \qquad (j>0).
 \tag{2}
```

Thus the open interval in (1) exists exactly under the following test.

1. Every interior negative contact $`-j`$ has $`g_j=0`$.
2. The following two events **do not both occur**.
   * At a noninterior negative contact $`-j`$, $`D_1(-j)=1`$ and $`g_j=2`$.
   * At an interior positive contact $`j`$, $`h_{j-1}=0`$ and $`h_j>0`$.

Indeed the first event forces $`c\le1`$ and the second forces $`c\ge1`$. Conversely if the first event is absent we may use $`c=3/2`$. If the second is absent we may use $`c=3/4`$. These choices persist on open neighborhoods by (2), since any equality has both its constant and variable parts zero. In particular one can test (1) using only these two rational numbers. When both events occur and condition 1 holds, only $`c=1`$ is allowed. We leave that case outside this theorem.

## Where the next cyclic slope acts

Use the [cyclic radii](cyclic-propagation.md#circular-differences-and-the-first-move). At $`k=\pm j`$ let $`r=r(k)`$ be the largest nonnegative integer with $`k-r,\ldots,k+r`$ all contacts, requiring also on the positive side that
```math
 h_i=0\qquad(j-r\le i\le j+r-1).
```
Write $`R=\max_{k\in K}r(k)`$. Thus $`r+1\le\min(j,L-j)`$ and $`R+1\le n`$. For either applicable choice of $`c`$ in (2) the initial slope is negative at radius zero and zero otherwise.

Fix $`r\ge1`$. On the negative side we have $`g_i=0`$ for $`j-r+1\le i\le j+r-1`$ by condition 1. Both signs have $`B_{U_s}(k)=0`$ for $`1\le s\le r`$. Here is the next slope, with $`d=D_{r+1}(k)`$.
```math
 \begin{aligned}
 B_{U_{r+1}}(j)&=-2d-h_{j-r-1},
 \\ B_{U_{r+1}}(-j)&=-2d+g_{j+r}
    - b_1 a_{j-r}-a_{e-1} b_{e-j+r}.
 \end{aligned}
 \tag{3}
```
Only the line at the sign in question is asserted. For clarity, the boundary part added to $`-2D_s(j)`$ is
```math
 \sum_{i=0}^{s-1}
 \big(a_{L-s+i}b_{j+i}+b_{s-1-i}a_{e-j-i}
     -a_i b_{j-s+i}-b_{e-i}a_{e-j+s-i}\big)
```
at positive lags. Swap the colors throughout at negative lags. With $`s=r+1`$ on the positive side only the subtractions at $`i=0`$ survive, as the outer additions have coefficients $`a_e=b_0=0`$. On the negative side the additions at $`i=r`$ give $`g_{j+r}`$, the subtractions at zero have zero coefficients, and the subtractions at one give the last two terms of (3). The same formula gives the earlier vanishing slopes.

On the negative side $`d\ge1`$. In particular (3) is nonpositive. Equality requires $`d=1`$ and $`g_{j+r}=2`$. Then $`-(j+r)`$ is noninterior by condition 1, and its unit deficit is exactly one. Thus equality requires the first event of the test. On the positive side equality in (3) requires $`d=h_{j-r-1}=0`$, so by maximality $`h_{j+r}>0`$. This is the second event at $`j+r`$, since $`h_{j+r-1}=0`$.

## Above one

Suppose the first event is absent. Use $`W=2U_1+T=2V_1+3T`$ and
```math
 x(t)=t^7 W+\sum_{s=2}^{R+1}t^{4s+5}U_s .
 \tag{4}
```
All distance weights are nonnegative. The change is balanced, and for small positive $`t`$ each moving cell goes into the box because each ordinary column points inward.

We use the following [product identities (4) and (6)](cyclic-propagation.md#the-first-surviving-product) from the earlier proof at contacts of radius $`r\ge1`$.

* For $`1\le s\lt r`$, both $`Q(U_1,U_s)`$ and $`Q(T,U_s)`$ vanish. Also $`A_T=0`$ since $`j\lt e`$.
* For $`i+s\lt r`$, $`Q(U_i,U_s)=0`$. At positive contacts this holds also for $`i+s=r`$. Indeed all the partners of the deleted and restored end strips for the first factor then see a constant block in the second. The required positive-side block is $`[j-i-s,j+i+s-1]`$ and its reflection.
* At a positive contact,
```math
 Q(U_1,U_r)=2(d+h_{j-r-1}),\qquad Q(T,U_r)=h_{j+r}.
 \tag{5}
```

The identities on the negative side used here only concern products with indices strictly inside the indicated ranges. Their proofs need just the zero block of $`g`$ above. We make no sign assumption on the negative-side product at the exit.

At radius zero the leading change is negative at degree seven. For $`r\ge1`$ the slope (3) enters at degree $`4r+9`$. Before or at that degree no product contributes. Indeed the square of $`W`$ vanishes for $`r>1`$ and has degree 14 for $`r=1`$. A mixed term with $`W,U_s`$ for $`s\ge2`$ first becomes possible at $`s\ge r`$, with degree at least $`4r+12`$. Products of later layers have degree $`4(i+s)+10`$, at least $`4r+10`$ when nonzero. This settles all negative contacts and the positive contacts with a strict slope in (3).

At a remaining positive contact (5) gives $`Q(U_1,U_r)=0`$ and $`Q(T,U_r)=h_{j+r}>0`$. For $`r=1`$, $`A_W=2h_{j+1}>0`$ supplies the decrease at degree 14. For $`r\ge2`$ the coefficient at $`4r+12`$ is $`-Q(W,U_r)=-h_{j+r}\lt0`$. The next possible slope would be at $`4r+13`$. Products of later layers now need $`i+s\ge r+1`$, so have degree at least $`4r+14`$. This is why the stronger product cancellation for the positive side matters.

## Below one

Suppose the second event is absent. We can assume the first occurs, since otherwise (4) already works. Start with $`Y_1=4V_1+3T`$ and use $`Y_s`$ in order through $`R+1`$. The usual choice at $`s\ge2`$ is
```math
 Y_s=4U_s-V_{L-s}=4V_s+3V_{L-s}.
 \tag{6}
```
For $`v=s-1`$ make one exception if **both** conditions hold.

* $`g_v=0`$.
* At some negative contact of radius $`v`$ the second line of (3) vanishes.

In this case take
```math
 Z_v=\mathbf e_v-\mathbf e_{e-v},\qquad Y_s=4U_s+Z_v.
 \tag{7}
```
This is still inward since $`a_v=0`$ and $`a_{e-v}=1`$.

At a contact of radius $`r\ge v`$ the extra terms in (6) and (7) have zero slopes if $`r>v`$. For $`r=v`$ their slopes are
```math
 \begin{array}{c|cc}
    & -V_{L-s} & Z_v
 \\ j & a_r b_{j+r}+b_{e-r}a_{e-j-r} & h_{j+r}
 \\ -j & -a_r a_{j+r}-b_{e-r}b_{e-j-r} & -g_{j+r}
 \end{array}
 \tag{8}
```
Indeed $`V_{L-s}`$ connects the first and last $`s`$ cells in order. The entries at depths $`0,\ldots,v-1`$ give zero by the respective zero blocks of $`h,g`$. Those at depth $`v`$ equal $`-a_v`$ on the left and $`b_{e-v}`$ on the right. Their partners in the slope formula are on the board since $`s\le j,L-j`$. This gives (8) and the earlier zeros.

At positive contacts (3) is strictly negative in this case. The cost in (8) is at most two, so multiplication by four suffices. At negative contacts both corrections have nonpositive slope. When (3) vanishes, $`g_{j+r}=2`$, so the first correction has slope $`-g_r`$ and the second has slope $`-2`$. The choice above always gives strictness.

Thus every contact first has negative slope at $`Y_{r+1}`$. Use the balanced change
```math
 x(t)=\sum_{s=1}^{R+1} t^{R+1+s}Y_s.
 \tag{9}
```
All products come after the last slope, since $`2(R+2)>2R+2`$. Equivalently, fixing a small $`t`$ gives a direction of strictly negative first variation.

### When the exceptional transfer gives ordinary exchanges

Write $`S`$ for the span of all $`V_j`$, $`1\le j\lt L`$. At each use of (7) it suffices to find a vector in $`S`$ agreeing with $`Z_v`$

* outside the cells already moved by the preceding layers, and
* in its slopes at all contacts of radius at least $`v`$.

These are linear equations. The substitutions preserve the first change at each cell and the first nonzero slope at every contact. They are automatic at rank $`L-1`$ since the transfers are balanced. If no exceptional layer occurs, (6) and the first layer already use only nonnegative weights.

After any substitutions write $`x(t)=\sum c_j(t)V_j`$ with coefficients tending to zero. Since $`\sum V_j=n(b-a)`$, the weights $`1/n-c_j(t)`$ are nonnegative for small $`t`$ and implement the complement of the improved profile. Complementation reflects the lags. [Complement identity](exchange-distances.md#all-real-distances-in-the-first-order-test)

In both constructions, the finitely many inactive integer knots have slack. All shifts between knots are controlled by linear interpolation on the original cells. Thus for sufficiently small positive $`t`$ the full real peak strictly decreases. A balanced profile in the unit box with this property excludes finite attainment by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Exact checks and examples

Run `python3 -I -O -B check_cyclic_timing.py` here. The [checker](check_cyclic_timing.py) evaluates the leading changes at the contacts and the first movement of every changed cell. Among all 66,197 balanced words through twenty cells starting red and ending blue, 65,320 pass the first case and another 178 pass the second. All four words requiring the exceptional transfer test pass it. Among the first group, 1,420 have a positive interior rise from zero, 42 fail the earlier interior deficit inequality, and 16 use a product after a zero in (3). These counts can overlap. The hypotheses leave 699 words outside the theorem.

For the following three words and the indicated repetitions of the first, the checker verifies actual nonnegative weights, box, mass and smaller peak on the entire grid. Every cell occurs in some maximizing pair. All three ratios are above the known upper bound for the constant.

```text
A  101000110000001111111110010100
B  10000110001001111111001010
C  10000100011110110111101000
```

| Word | Copies of each cell | Formula | $`t`$ | Peak lag | Leading change at that lag |
|---|---:|---:|---:|---:|---:|
| A | 1 | (4) | $`1/4`$ | −12 | $`-t^{17}`$ |
| A | 2 | (4) | $`1/2`$ | −23 | $`-3t^{29}`$ |
| A | 3 | (4) | $`1/2`$ | −35 | $`-t^{37}`$ |
| A | 5 | (4) | $`1/2`$ | −58 | $`-t^{57}`$ |
| B | 1 | (9) | $`1/8`$ | −12 | $`-2t^4`$ |
| C | 1 | (9) | $`1/4`$ | −9 | $`-2t^3`$ |

The lag is measured before any complementation. On A the original peak is seven, with six consecutive negative maxima from $`-14`$ to $`-9`$. The unit column alone has positive slope at 7. With $`f`$ copies per cell, at $`-14f+1`$ the earlier [path (7)](cyclic-propagation.md#combining-the-distances) has leading change $`+5t^2`$, whereas (4) gives $`-t^{13}`$. For five copies the product at positive lag 33 supplies a decrease of $`-t^{20}`$ to leading order. Thus both parts of the timing argument are exercised.

Both B and C have distance rank 24 on 26 cells. B needs (7) at $`v=1`$. The transfer $`Z_1`$ itself is outside the span. The checker solves the displayed conditions by elimination in increasing distance order with free variables zero, then implements the complement. On C the one-cell slope is positive somewhere, but (6) needs no exceptional correction.

The [earlier cyclic result](cyclic-propagation.md#the-first-surviving-product) controls the mixed product on both sides by an extra inequality. Here the potentially harmful term on the negative side comes strictly later than (3). The [delayed correction](delayed-correction.md) instead assumes a weak one-cell move with two local jump hypotheses for opposite ends. Neither approach handles all initial positive slopes. See the [source comparison](review.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278). Independent mathematical review is pending.
