# Moving color changes while preserving cancellations in Erdős #36

**Partial theorem.** A [separate Codex review](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8100333008) checked the argument and replayed the verifier. This was an internal review. Suppose the two end colors agree. If the one-cell distance exchange has nonpositive slope at every maximizing shift, the partition cannot attain the limiting minimum. This holds for arbitrary runs of ties on either sign. It requires no rank condition, no partner on the opposite sign and no assumption on how many tied shifts are still left after the one-cell move.

The proof moves each color change on the half grid, keeping its mean position fixed. The distribution of the difference between two independently moved cuts depends only on their original separation. Thus all cancellations at a given separation persist, even when a long run forces the movement to reach the ends of the board.

The more general test below covers either choice of end colors. For **ordinary nonnegative distance exchanges** we prove the conclusion at full even and odd rank with a boundary condition, and at the indicated ranks for palindromes. The rank-free conclusion concerns finite attainment. Universal exchange descent, general finite attainment and the exact constant are open.

[Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2) · [Exact checker](check_displaced_jumps.py)

## Statement and comparison

Use unit cells numbered zero through $`e=L-1`$, with $`L=2n`$. Let $`a,b`$ be the indicators of red and blue, each of mass $`n`$, extended separately by zero. Name the first color red. Write
```math
\begin{aligned}
 [x,y]_q&=\sum_i x_i y_{i+q},\qquad C(q)=[a,b]_q,\qquad m=\max C,\qquad K=\{q:C(q)=m\},
\\ J_c&=a_c-a_{c-1}\quad(1\le c\le e),\qquad T_q=[J,J]_q .
\end{aligned}
```
Use $`J_c=0`$ elsewhere. The elements of $`K`$ are contacts. A run is a maximal interval of consecutive contacts, possibly a singleton. The real overlap interpolates linearly between integer knots. A box-valued balanced profile with peak strictly below $`m`$ excludes attainment by this word via the [continuous formulation](https://arxiv.org/abs/1609.08000).

**Theorem.** Assume
```math
 T_q\le0\qquad(q\in K).
 \tag{1}
```
Then such an improving profile exists on the half grid, arbitrarily close to the original word.

Write $`D_q=2m-C(q-1)-C(q+1)`$ on $`K`$. By the [unit slope identity](jump-layers.md#slope-and-first-distance-to-an-interaction), the one-cell slope is $`T_q-D_q`$. With matching red ends, at positive contacts $`T_q=-D_q-J_q`$, and at negative contacts $`T_q=-D_q+J_{L+q}`$. Thus at a run end $`T_q\le0`$ by integrality, while in the interior the slope equals $`T_q`$. This proves the opening assertion. Equivalently, finite attainment with matching ends requires an interior positive contact $`q`$ where $`a_{q-1}=1,a_q=0`$, or the analogous event after reversal.

With opposite ends one-cell weakness alone allows an extra case. At a positive contact with $`D_q=1`$, both $`J_q,J_{L-q}`$ can equal $`-1`$, giving $`T_q=1`$. At negative contacts $`T_q=-D_q`$. Hence under weak slopes the indicated extra case is the only possible failure of (1).

The earlier [jump weights](jump-layers.md), [delayed correction](delayed-correction.md) and [two-interval refinement](jump-intervals.md) give ways past particular ties, including implementation tests. The new finite-attainment argument uses none of their extra conditions on surviving shifts. The [paired monotone-run proof](monotone-runs.md) already gives ordinary exchanges for palindromes satisfying (1). Our construction also applies to asymmetric words. The argument changes cell means, so it leaves the general fixed-mean question in [Fang, §4](https://hexagonmath.org/pdf/2612.00872v1#page=4) separate.

## The cut distributions

Use Laurent polynomials, with $`U^*(z)=U(1/z)`$. Let $`\Delta=z+z^{-1}-2`$, acting on coefficients by the centered second difference. Choose a large constant $`B`$ and then take $`t>0`$ sufficiently small. Set
```math
\begin{aligned}
 \alpha&=B^3,\qquad P=1+t z\Delta=1+t(z-1)^2,
\\ A&=1+t\Delta\big(\alpha+(B+h)z+(B-h)z^{-1}\big),
\\ F_c&=A P^{L-1-c}(P^*)^{c-1}\quad(1\le c\le L-1).
\end{aligned}
\tag{2}
```
Use $`h=0`$ for the theorem. For the exchange result allow a real analytic $`h=h(t)`$ near zero with $`h(0)`$ independent of $`B`$. In that case additionally assume
```math
 q\in K,\quad D_q=T_q=0\quad\Longrightarrow\quad
 J_q=a_e J_{L+q}=b_e J_{L-q}=0 .
 \tag{3}
```
With matching ends (3) follows automatically. With opposite ends it forbids two nonzero boundary jumps from cancelling at an interior positive contact with $`T_q=0`$.

The cut at $`c`$ moves from $`2c`$ in half units to a random integer with generating polynomial $`z^{2c}F_c`$. Although $`P`$ itself has a negative coefficient, these are genuine distributions. All exponents are between zero and $`2L`$. The value at one is one and the mean is $`2c`$, since the centered factors have derivative zero at one.

Here and below we use the following coefficient calculation. Take $`U`$ equal to a product of $`A`$ or $`A^*`$ or both, times $`P^u(P^*)^v`$ with nonnegative integral exponents. To compute rightward coefficients, form
```math
 W(X)=(1+X)^u\prod_b(1+bX),
 \qquad H_s=[X^s]W(X),\qquad
 N_s=\sum_b [X^{s-1}]\frac{W(X)}{1+bX}.
 \tag{4}
```
The list of $`b`$ contains $`B+h(0)`$ for an $`A`$ factor and $`B-h(0)`$ for an $`A^*`$ factor. To compute leftward coefficients interchange $`u,v`$ and negate $`h(0)`$.

At distances $`2s,2s-1`$ with $`s\ge1`$ no term occurs before order $`t^s`$. At that order the coefficients are respectively
```math
 H_s,\qquad \alpha N_s-2sH_s .
 \tag{5}
```
Indeed the farthest displacement requires $`s`$ factors at displacement two. For the next displacement replace exactly one by its linear-in-$`t`$ displacement-one term. This changes the factor weight $`w`$ to $`-2w`$, plus $`\alpha`$ for either type of $`A`$. Terms involving higher derivatives of $`h`$ cannot reach either position. In the case of a single $`A`$ factor with $`1\le s\le u+1`$, $`N_s=\binom{u}{s-1}>0`$ and $`H_s`$ is positive of degree one in $`B`$. Hence (5) is positive throughout the indicated support for large $`B`$ and small $`t`$. The central coefficient tends to one.

For any fine cell $`i`$, the probabilities that successive cuts land at or before $`i`$ decrease with $`c`$. Between their original positions this follows by taking $`t`$ small. To the left of both original positions, the nearer cut's lower tail starts one power of $`t`$ earlier by (5), since the positions differ by two. To the right compare upper tails in the same way. Thus one can couple all cuts in order using the same uniform quantile. The red height in fine cell $`i`$ is
```math
 f_i=a_0+\sum_c J_c\Pr(\text{cut }c\text{ lands at or before }i).
 \tag{6}
```
For ordered cuts the cumulative changes give a bit, including when cuts coincide. Its expectation lies in the box. Centering gives unchanged mass by summing (6). Only the marginal distributions enter this profile. Products of heights below use independent copies.

## How each separation contributes

Use counts in half-cell units in this section. For any centered factor $`U`$ put
```math
 R(U)=\frac{U-1}{\Delta}.
```
This is a Laurent polynomial by the double zero at one. The change in the overlap polynomial from doubling every original cell to using (6) is exactly
```math
 \sum_q z^{2q}\left(
   T_q R(U_q)+J_q R(F_q)
   -a_e J_{L+q} R(F_{L+q})
   +b_e J_{L-q} R(F_{L-q}^*)
 \right),
 \tag{7}
```
where terms with zero multiplier are omitted and
```math
 U_q=A A^* P^{L-2-q}(P^*)^{L-2+q}\quad (|q|\le L-2).
```

Indeed if $`X,Y`$ are the full jumps of the zero-extended red and blue profiles then the second difference of the overlap is $`-X^*Y`$, by differencing the factors in the correlation. Write
```math
 D=\sum_c J_c z^{2c}F_c,\qquad
 X=1-a_e z^{2L}+D,\qquad Y=-b_e z^{2L}-D.
```
This includes any cut that reaches either board boundary. For internal cuts $`i,i+q`$ the crucial identity is
```math
 F_i^*F_{i+q}=U_q .
 \tag{8}
```
Thus their total in $`D^*D`$ is $`z^{2q}T_q U_q`$. The other three variable terms of $`-X^*Y`$ are the boundary terms in (7) before differencing the profiles. The fixed term from the original board ends cancels. Subtracting the same expression at $`t=0`$ and dividing by $`\Delta`$ proves (7). In particular at a native contact
```math
 T_q+J_q-a_eJ_{L+q}+b_eJ_{L-q}=-D_q .
 \tag{9}
```

For an offset of magnitude $`r`$ put $`s=1+\lfloor r/2\rfloor`$. The coefficient of $`R(U)`$ there vanishes through order $`s-1`$. At order $`s`$ it is
```math
 \begin{cases}
 H_s,&r=2s-1,
 \\ \alpha N_s-(2s-2)H_s,&r=2s-2 .
 \end{cases}
 \tag{10}
```
For a rightward offset this follows from $`[z^r]R(U)=\sum_{i>r}(i-r)[z^i]U`$ and (5), since terms of order $`s`$ reach at most $`2s`$. Use reflection for leftward offsets. At zero both formulas for the two directions agree.

## The first nonzero change at every fine maximum

Mark a contact $`q`$ if $`D_q>0`$ or $`T_q\ne0`$. Every end of a run is marked. At unmarked contacts (7) vanishes identically. This is immediate under (3). For $`h=0`$ it also holds without (3), since in the only possible cancellation, at opposite ends and positive $`q`$, one has $`F_{L-q}^*=F_q`$ and $`J_{L-q}=-J_q`$.

Fix a fine knot $`k`$ of the original peak, and take the nearest marks $`q`$ in its run, minimizing $`r=|k-2q|`$. All indices giving potentially nonzero terms at greater distances in (7) are at least two fine units farther away, including zero and all indices outside the run. Hence only these nearest marks can contribute at order $`s=1+\lfloor r/2\rfloor`$.

For any such $`q`$, if $`k>2q`$ then $`r\le L-1-q`$, since there is a marked run end in that direction at a native index at most $`L-1`$. If $`k\lt 2q`$ then $`r\le L-1+q`$ by the other end. Consequently in (4) the available exponent $`u`$ in the chosen direction satisfies

* $`u\ge s-2`$ in a nonzero pair term $`T_q R(U_q)`$,
* $`u\ge s-1`$ in every nonzero boundary term.

For example to the right the exponent for the pair is $`L-2-q`$. For $`F_q`$ it is $`L-1-q`$, and for $`F_{L+q}`$ it is $`-1-q`$, the latter used for negative $`q`$. In this last case use that the run is negative and its right end is at most $`-1`$, so $`r\le -1-q`$. Likewise a positive run has left end at least 1. For $`F_{L-q}^*`$ use the exponents of $`F_q`$.

We now check the sign at each nearest mark separately.

* For $`s=1`$ and $`r=0`$ the contribution at that order is $`\alpha(T_q-D_q)`$ by (9) and (10). For $`r=1`$ it is $`B(T_q-D_q)+O(1)`$ as $`B`$ grows. There are two factors of type $`A`$ in the pair term and one at a boundary. Both signs are strictly negative by (1) and marking.
* For $`s\ge2`$ and odd $`r`$, the pair coefficient in (10) has leading term $`B^2\binom{u}{s-2}`$. For even $`r`$ it has leading term $`2B^4\binom{u}{s-2}`$. The corresponding single-factor coefficients have leading terms $`B\binom{u}{s-1}`$ and $`B^3\binom{u}{s-1}`$ respectively, with the exponent of that factor. All displayed binomial coefficients are positive when used. Thus if $`T_q\lt0`$ the pair contribution dominates. If $`T_q=0`$ the boundary multipliers sum to $`-D_q\lt0`$. At most two can be nonzero and each is $`\pm1`$, so all nonzero ones are negative.

Finitely many choices of knot allow one sufficiently large $`B`$ and then one sufficiently small positive $`t`$. All original fine maxima strictly decrease and all other knots have slack. Affine interpolation proves strict descent at all real lags.

## Ordinary exchanges on halves

Use the [distance spaces](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) of the original word. With on-board differences $`F_s^{\mathrm{dir}}(i)=a_{i+s}-a_i`$, zero when the neighbor is absent, write
```math
 V_s=F_s^{\mathrm{dir}}+F_{-s}^{\mathrm{dir}},\qquad
 D_s^{\mathrm{dir}}=F_s^{\mathrm{dir}}-F_{-s}^{\mathrm{dir}},\qquad
 S=\mathop{\mathrm{span}}\{V_s\},\qquad O=\mathop{\mathrm{span}}\{D_s^{\mathrm{dir}}\}
```
for $`1\le s\lt L`$. Put $`\sigma=1-2a`$. Then $`S\subseteq\mathbf1^\perp`$ by balance and $`O\subseteq\sigma^\perp`$ since each unlike pair contributes equal entries to the difference column. A change $`x`$ on halves has a signed distance expansion precisely when its means are in $`S`$ and its half differences $`u_i=(x_{2i+1}-x_{2i})/2`$ are in $`O`$. Indeed native distances give the means, and $`2V_{j+1/2}-V_j-V_{j+1}`$ gives the odd column difference $`D_{j+1}^{\mathrm{dir}}-D_j^{\mathrm{dir}}`$ with opposite signs on the two halves. Sum from zero for each odd column.

**Corollary.** Under (1), ordinary nonnegative distance exchanges of the original partition strictly lower the full peak in either of the following cases.

1. Both spaces have dimension $`L-1`$ and (3) holds.
2. The word is palindromic and the dimensions are $`n-1,n`$ respectively.

In the second case take $`h=0`$. The cut distributions reflect in pairs and (6) is palindromic. The mean changes are symmetric and balanced, the half differences antisymmetric. These are precisely the two spaces by reflection and the stated dimensions.

In the first case the mean changes already belong to $`S`$. Choose $`h`$ in (2) to make $`\sigma\cdot u=0`$. This quantity is affine in $`h`$ at fixed $`t`$. Its expansion is
```math
 \sigma\cdot u
 =t\sum_{c=1}^{L-1} J_c^2(L-2c+2h)+O(t^2).
 \tag{11}
```
To see this, let $`E_i`$ transfer one unit from fine cell $`i`$ to $`i-1`$. The order-one change from cut $`c`$ is
```math
 J_c\big((B-h+c-1)E_{2c-1}+\alpha E_{2c}
          +(B+h+L-1-c)E_{2c+1}\big)
```
by (2) and (6). The middle term gives a multiple of $`D_1^{\mathrm{dir}}`$ after summing the half differences over all cuts. The other two use $`\sigma_{c-1}=J_c`$ and $`\sigma_c=-J_c`$ at a nonzero jump. This gives (11). After dividing by $`t`$ the coefficient of $`h`$ is nonzero near zero. Hence the exact solution is analytic there with
```math
 h(0)=\frac{\sum_c (2c-L)J_c^2}{2\sum_c J_c^2},
```
independent of $`B`$ as required.

In either case choose a fixed linear right inverse on the image of the distance map. The signed coefficients $`w_s`$ representing the change tend to zero. There are $`L`$ fine cells of each color. Summing all the positive fine distance columns counts all unlike neighbors, giving $`L\sigma`$ on the doubled word. Thus the ordinary coefficients $`1/L-w_s`$ are nonnegative for small $`t`$ and produce exactly the complement of (6). This reflects the overlap and preserves its peak.

## Reproduction and limits

Run the [exact checker](check_displaced_jumps.py) in this directory with Python 3.12.

```sh
python3 -I -O -B check_displaced_jumps.py
```

It compares the jump product identity with direct overlap counts for all 637 balanced words starting in red through twelve cells, including 1,468 original contacts. At $`B=64,t=2^{-36}`$ the symmetric move improves all 571 satisfying (1). The adjusted profile also improves in the 303 opposite-end tests satisfying (1) and (3). This latter comparison tests the profile, without assuming ranks.

Here are larger checks with $`B=128,t=2^{-56}`$. All cells in each word are endpoints of maximizing pairs. The peak column is in native units. The last column is the location of a new maximum in **half units**.

| Word | Original peak | Implementation | Fine lag |
|---|---:|---|---:|
| `110011111100000000111010` | 6 | Ordinary, ranks 23 and 23 | 16 |
| `110001000100010111111010` | 6 | Ordinary, ranks 23 and 23 | −17 |
| `1111110000001111000000000000000011110111111111111110000010` | 15 | Ordinary, ranks 57 and 57 | −42 |
| `1110111000001001000001110111` | 6 | Ordinary, ranks 13 and 14 | −16 and 16 |
| `111000111110100000000111` | 6 | Profile only | 18 |

The first word has a positive run from 5 through 10 and negative ties at −6 and −5. The second has an eight-knot negative run. The third is the eleven-knot example from [intermediate distances](intermediate-distances.md). The fourth appeared in [reflection rates](reflection-rates.md). The last has a dependence obstructing the [first jump weights](jump-layers.md) and was also treated by [delayed correction](delayed-correction.md). The checker uses rational elimination and verifies all ordinary weights in the first four examples exceed $`1/(2L)`$. The drops can be very small. The check uses exact integers at every fine knot.

Two cautions at $`B=64,t=2^{-36}`$ follow from direct evaluation.

* On `111100110000` the one-cell slopes are weak but $`T_4=1`$. With $`h=0`$ the peak rises at fine lag 7.
* On `111110010000` condition (1) holds, but the nonzero opposite jumps at cuts 5 and 7 cancel in (9) at both interior contacts 5 and 7. The adjusted profile rises at fine lag 12.

These are limits on the stated recipes only. The theorem does not require the adjustment for the unrestricted conclusion.
