# Localized packets and a uniform interval through ratio four

**Theorem.** For coprime positive integers $`a,b`$ with $`1\lt r=b/a\le101/25`$, the equation $`ax+by=ax'+by'`$ is uncommon in [Dong, Mani, Pham and Tidor's Definition 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=4). Counterexamples are symmetric weightings on arbitrarily long integer intervals. In the range added here we make no assertion of a fixed positive saving as the interval grows. Indeed at $`r=4`$ such a saving is [impossible](RATIO-FOUR.md).

The [frequency construction](PROOF.md#2-uncommonness-by-a-chain-of-frequencies) already gives the result up to and including $`157/40`$. For the rest we prescribe the primitive in short separated packets. The two sampling grids in the cross term see the centers of adjacent scales together. The two positive terms see disjoint translates, so their costs add. Cell averaging allows the same real-variable calculation to work for every denominator.

## 1. A sufficient inequality

Take $`r\ge3`$, finitely many real centers $`z_i`$, real weights $`w_i`$ and $`0\lt e\le1`$. Let $`I_s`$ be the indicator of the centered interval of length $`s`$. Use the functions
```math
 \rho=\sum_i w_i I_1(\cdot-z_i),\qquad
 \sigma=\sum_i w_i I_r(\cdot-z_i),\qquad
 \Phi=I_r*\rho=I_1*\sigma .
```
In particular $`\Phi(t)=\sum_i w_i L_r(t-z_i)`$ with $`L_r(t)=\min(1,((1+r)/2-|t|)_+)`$. Write
```math
 E_1=\int\rho^2,\qquad E_r=\int\sigma^2,\qquad
 H=\sum_{d\in\mathbb Z}\Phi(d)\Phi(rd).
```
Define $`g`$ on $`[0,1]`$ to have height $`e`$ on the two end intervals of length $`1/r`$ and height 1 elsewhere, and extend by zero. Its values at the breaks will be immaterial. Directly,
```math
 \begin{aligned}
 A&=\int g^2=1+2(e^2-1)/r,
 \\ B&=\int (g(t)-g(t-1/r))^2\,dt
       =2(e^2+(1-e)^2)/r,
 \\ C&=\int_0^1g(t/r)g(t)\,dt=e(1+2(e-1)/r).
 \end{aligned}
```
For the formula for $`B`$ the four strips of change have disjoint interiors. The desired sufficient condition is
```math
 2 A E_1+r B E_r-\frac{8C}{\sqrt r} H\lt0 .
 \tag{1}
```

## 2. Lift to the finite quadratic form

Use the [quadratic variation](PROOF.md#1-the-quadratic-variation) at $`n=bN`$. For sequences indexed by the integers put
```math
 \Delta_h V(i)=V(i)-V(i-h),\qquad
 S_h V(i)=\sum_{j=0}^{h-1}V(i-j).
```
We will have $`F=S_b U=S_a Z`$ and $`f=\Delta_1 F=\Delta_b U=\Delta_a Z`$, with $`U,Z`$ supported respectively in $`[1,n-b],[1,n-a]`$. Thus $`F`$ is the prefix sum of $`f`$, with total zero. For $`F(n-i)=-F(i)`$ the function $`f`$ is symmetric and
```math
 Q(f)=2a\sum_i U(i)^2+b\sum_i(\Delta_{aN}Z(i))^2
       +8\sum_{d=1}^N F(ad)F(bd).
 \tag{2}
```
Indeed, on each residue class modulo $`b`$ in $`D_1`$, the distance between indices in units of the step is at most $`N-1`$. The kernel there is $`n-a|k-l|`$. Taking the two differences against $`U`$ gives $`2a`$ on the diagonal and zero elsewhere. On a class modulo $`a`$ in $`D_2`$ the kernel is $`b(N-|k-l|)_+`$. The same differencing gives $`2b`$ on the diagonal and $`-b`$ at offsets $`\pm N`$, proving (2).

Use coordinates in which integer index $`i`$ has position $`i/a`$. For one packet centered at $`T`$, set
```math
 U_T(i)=a\int_{(i-1)/a}^{i/a}\rho(t-T+r/2)\,dt,\qquad
 Z_T(i)=a\int_{(i-1)/a}^{i/a}\sigma(t-T+1/2)\,dt .
```
Then
```math
 S_b U_T(i)=S_a Z_T(i)=a\Phi(i/a-T),\quad
 \sum U_T^2\le a E_1,\quad \sum Z_T^2\le a E_r .
```
The identity uses unions of consecutive cells. The bounds are Cauchy–Schwarz on each cell. A second type of packet uses $`-\rho(-t),-\sigma(-t)`$, hence $`-\Phi(-t)`$, with the same bounds.

Fix $`K\ge2`$ and put $`A_j=a^K r^{j+1}`$ for $`-1\le j\le K-1`$. These are distinct positive integers. Choose integers $`q\gt 2\max_j A_j`$ and $`h`$ sufficiently large, and use the periods and center sets
```math
 L_j=q h A_j,\qquad \mathcal T_j^\pm=L_j(\mathbb Z\pm 1/q).
```
All centers are integers. Their residues after division by $`h`$ are $`\pm A_j\bmod q`$, distinct for the different signed levels. Thus different centers are separated by at least $`h`$, and all avoid the multiples of their respective periods by at least $`h`$. We take $`h`$ greater than ten times $`1+r+\max_i |z_i|`$, so this separation also works for the cells and for the samples of $`\Phi`$ used below.

Choose $`N`$ arbitrarily large with $`N,N/r,rN`$ multiples of all the $`L_j`$. For instance take multiples of $`ab\prod_j L_j`$. At levels $`0\le j\lt K`$ use the first packet on $`\mathcal T_j^+`$ and the second on $`\mathcal T_j^-`$, with multiplier
```math
 (-1)^j \sqrt{L_j}\,g(T/(rN)).
```
Sum these contributions to make $`U,Z,F`$. Only centers strictly between 0 and $`rN=n/a`$ contribute. The stated supports follow from the separation from the endpoints. Reflection $`T\mapsto rN-T`$ exchanges the two types with matching multipliers, giving $`F(n-i)=-F(i)`$.

For either sign at a fixed level, summing the squared multipliers gives $`rN A`$. In fact the lattice takes precisely one point per period and all strip boundaries are period multiples. For $`\Delta_{aN}Z`$, translation of the coordinate by $`N`$ preserves the same signed level, so the corresponding sum of squared multiplier differences is $`rN B`$, including outside the original support. Different centers have disjoint packets even in this calculation after like centers are grouped. The two positive terms of (2) are therefore at most $`4a^2rNK A E_1`$ and $`2ab rNK B E_r`$, respectively.

For the product $`F(ad)F(bd)`$ the centers in the $`d`$ coordinate are $`T`$ and $`T'/r`$. Since $`L_{j+1}=rL_j`$, the latter family occupies levels $`-1,\ldots,K-2`$. Separation permits overlap only at $`T'=rT`$, with the same sign and successive levels $`j,j+1`$. At each such pair the sum of the profile products over $`d`$, without the multipliers, is $`a^2 H`$. Here $`T`$ is integral, the reflected product has the same sum by changing sign of $`d-T`$, and the overlapping centers in $`(0,N)`$ are far enough from the endpoints to count the entire packet. For each sign,
```math
 \sum_{T\in\mathcal T_j^\pm} g(T/(rN))\,g(T/N)=NC/L_j
```
by the same period count using $`N/r`$. The product of the two signed square roots of periods is $`-L_j\sqrt r`$. Thus the cross term is $`-16a^2 N\sqrt r\,(K-1) C H`$. After division by $`2a^2rNK`$ the bound for $`Q`$ is exactly the left side of (1) with $`H`$ replaced by $`(1-1/K)H`$. For large enough fixed $`K`$ this is negative. Scaling $`f`$ now gives the strict weighted counterexamples, as in the quadratic variation argument.

## 3. Three lists certify a continuum of ratios

The [data](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/paired-four-term-equations/packets.txt) consist of blocks separated by a blank line. A header gives the left and right endpoints in thousandths and $`e`$ in hundredths. A row $`p,q,w`$ adds weight $`w`$ at both $`\pm(p+qr)/2`$ (once for the identically zero center). Coincident atoms are added with multiplicity. The lists came from numerical optimization followed by integer rounding. No claim about that optimization is needed.

Let $`X=2E_1,\ Y=2E_r,\ Z_0=4H`$. The [integer verifier](check_packets.py) proves strict positivity of
```math
 8e(r+2(e-1))Z_0
 -(r+4)\big[(r+2(e^2-1))X+r(e^2+(1-e)^2)Y\big].
 \tag{3}
```
This implies (1) since $`\sqrt r\le(r+4)/4`$ and the expression in square brackets is nonnegative.

For reproducibility, $`E_s=\sum_{i,j}w_iw_j(s-|z_i-z_j|)_+`$. Thus $`X,Y`$ are piecewise affine, as are each of $`2\Phi(d),2\Phi(rd)`$. The identity
```math
 (v-|t|)_+=(t+v)_+-2(t)_++(t-v)_+\qquad (v\ge0)
```
reduces all the calculations to hinges at rational roots. For the signals take the difference of the formulas with $`v=r+1,r-1`$ and $`t`$ twice the displacement. The verifier accumulates changes of affine coefficients at each hinge. It multiplies the two current signals for each integer $`d`$ to obtain the quadratic changes for $`Z_0`$. The pair pruning uses bounding intervals for the centers and the maximum radius $`r`$. For the second signal, the possible $`d`$ lie within $`(1+1/r)/2\lt1`$ of $`z_i/r`$, whose extrema occur at the endpoints. The first signal uses the full range of $`z_i`$ enlarged by the maximum half-width.

On each resulting closed piece, (3) times $`10000`$ is a cubic of degree at most three with integer coefficients. For endpoints $`p/q,s/t`$ the verifier homogenizes the cubic to degree three and substitutes $`(pU+sV,qU+tV)`$ in its numerator and denominator coordinates. It checks positivity of the four coefficients of $`U^3,U^2V,UV^2,V^3`$. For nonnegative $`U,V`$ with positive sum this covers the whole piece, including both endpoints. Continuity handles all changes of formula.

| Interval | Height | Atoms | Pieces | Smallest cleared coefficient |
| --- | ---: | ---: | ---: | ---: |
| $`[157/40,199/50]`$ | $`9/10`$ | 642 | 43 | 4930924401600 |
| $`[199/50,201/50]`$ | $`23/25`$ | 804 | 30 | 10726787072 |
| $`[201/50,101/25]`$ | $`9/10`$ | 6506 | 758 | 1745101699982400 |

Run `python3 -I -B -O check_packets.py` in this directory. The verifier uses only the standard library. This is an exact computer-assisted inequality check for the written argument. It does not verify the lifting argument itself.
