# How many tied shifts can prevent a correction in Erdős #36?

**Partial theorem. Independent mathematical review pending.** We give two ways to finish a weak first move. Both allow arbitrary end colors and unpaired runs. The second uses an [integer enumeration](check_five_ties.py) to handle an extra constraint imposed by ordinary distance exchanges.

* If the first move changes every cell next to a color change and leaves at most **five signed maximizing shifts** with zero slope, all internal to maximizing runs, there is a strict first-order improvement on the original grid.
* If it changes every cell and leaves at most **five signed unit intervals** of maximizing shifts with zero slope, there is an improvement on a refinement. This allows any number of isolated zero slopes, including at the ends of runs.

These conclusions hold throughout the interval (1) below. We give the conditions for ordinary exchanges in each case. The second needs only the first move in the distance span and full possible rank of the odd columns. In particular it does not need a separate test of the shape of the word on the surviving ties.

The [earlier count of five magnitudes](surviving-magnitudes.md) uses reflection pairing, opposite ends and a preliminary deletion of strips. Here the two signs count separately. We do not assume the earlier pairing and cannot recover its two-for-one count. We do not know that a suitable first move always exists, or that every finite word admits a peak-lowering exchange.

## Notation and precise statements

Take a word of length $`L=2n`$ indexed from zero to $`e=L-1`$, with red and blue indicators $`a,b`$ of mass $`n`$ each. Extend them by zero off the board. Write
```math
 [x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,\quad
 K=\{k:C(k)=m\},\quad \sigma=b-a .
```
The ratio $`\rho=m/n`$ for any finite attainer lies in
```math
 \frac{51}{134}\lt\rho\lt\frac8{21}.
 \tag{1}
```
We use [Samar's finite lower bound](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound.lean#L111-L140) and [Haugland's upper bound](https://arxiv.org/abs/1609.08000). In particular the reduced denominator $`Q`$ is at least 155. In fact if $`\rho=P/Q`$,
```math
 Q=134(8Q-21P)+21(134P-51Q).
```
Both integers in parentheses are positive. For step profiles, overlaps interpolate between consecutive grid shifts. A balanced profile in the unit box with smaller peak over all real shifts excludes attainment by this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

A change $`x`$ in red gives the exact change $`B_x(k)-[x,x]_k`$, where
```math
 B_x(k)=G_k\cdot x,\qquad G_k(i)=b_{i+k}-a_{i-k}.
```
For signed $`j`$ let $`F_j(i)=a_{i+j}-a_i`$ when both sites are on the board and zero otherwise. Put
```math
 V_j=F_j+F_{-j},\qquad D_j=F_j-F_{-j},\quad
 S=\mathop{\mathrm{span}}\{V_j\},\qquad O=\mathop{\mathrm{span}}\{D_j\}
```
for $`1\le j\lt L`$ integral. Use the same on-board rule on step profiles for real distances. An ordinary exchange adds a finite nonnegative combination of $`V_j`$ of the original word, respecting the final box.

A weak move $`d`$ has sum zero, $`\sigma_i d_i\ge0`$ on the board and $`B_d(k)\le0`$ on $`K`$. Write
```math
 M=\{i:d_i\ne0\},\quad F=\{i:V_1(i)\ne0\},\quad
 Z=\{k\in K:B_d(k)=0\},\quad E=\{k:k,k+1\in Z\}.
```

**Knots.** Suppose $`F\subseteq M`$ and every $`k\in Z`$ is interior, meaning $`k-1,k+1\in K`$. If $`|Z|\le5`$, some balanced $`x`$ supported on $`F`$ satisfies $`B_x(k)\lt0`$ throughout $`Z`$. Then $`d+\epsilon x`$ points inward and has negative slopes on all of $`K`$ for small positive $`\epsilon`$. A sufficiently small positive multiple lowers the full peak by the exact formula, slack at the remaining knots and interpolation.

For ordinary exchanges it suffices that $`d\in S`$ and the vector of slopes of $`x`$ on $`Z`$ can be reproduced by a member of $`S`$ supported in $`M`$. One can check this by linear elimination. For example, it suffices that stacking the slope rows on $`Z`$ under the cell rows outside $`M`$ in the matrix of distance columns increases rank by $`|Z|`$. We can replace $`x`$ by that member. Since $`\sum_j V_j=n\sigma`$, subtracting the small signed coefficients from $`1/n`$ at each distance implements the complementary profile with nonnegative weights. Complementation reflects the lags.

In particular, for $`d=V_1`$ with matching end colors it suffices that all contact slopes are nonpositive and at most five vanish. Indeed at a contact $`k=\pm j`$ with $`j>0`$, put
```math
 U_j=a_0 b_j+b_e a_{e-j},\qquad U_{-j}=a_e b_{e-j}+b_0 a_j .
```
For the inward neighbor of magnitude zero use the same expression at $`j=0`$ for the respective sign. The [one-step jump identity](half-cell-range.md#two-neighboring-jumps-at-a-real-lag) gives
```math
 B_{V_1}(k)=U_k-U_{k-\mathop{\mathrm{sgn}} k}-2(2m-C(k-1)-C(k+1)).
```
With matching ends $`U`$ takes only zero and one, so every noninterior contact has strictly negative slope. With opposite ends a zero at a noninterior contact is possible only for an increase from zero to two and a total neighbor deficit of one. The knot test requires such contacts to be dealt with first.

**Intervals.** Suppose $`M`$ is the whole board. If $`|E|\le5`$, there is a vector $`u\in\sigma^\perp`$ satisfying
```math
 H_k\cdot u\lt0\quad(k\in E),\qquad
 H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
 \tag{2}
```
The [forward correction theorem, (4)–(6)](forward-exchanges.md#a-simultaneous-correction-on-every-word) now gives a strict improvement. Its proof uses the two half-cell values $`d\mp\tau u`$ with $`\tau>0`$ small to lower the first variation inside tied intervals. Paired changes inside the cells and a second-order correction of the means handle the remaining integer ties. For a balanced box-valued competitor the construction needs no span restrictions. Membership in the spans is used to implement the profile by distances.

For **ordinary exchanges** require $`d\in S`$ and $`H u\in H O`$, with rows of $`H`$ indexed by $`E`$. Use an odd preimage in that theorem. Rank $`L-1`$ for $`O`$ suffices, since each unlike pair contributes equally at its ends to an odd column, giving $`O\subseteq\sigma^\perp`$. Equality of the images of $`O`$ and $`\sigma^\perp`$ also suffices.

Both bounds of five can instead be replaced by **rank at most four** of the respective slope map (on balanced changes on $`F`$, or on $`\sigma^\perp`$). Indeed a smallest obstructing probability on $`s`$ indices, if one exists, forces rank at least $`s-1`$ as shown below.

## A denominator bound for two kinds of rows

Consider a list of integer rows $`X_i`$ in $`[-1,1]^s`$. Suppose a probability $`\lambda`$ on the columns has smallest support among those giving the same average $`X_i\cdot\lambda`$ on every row. Discard unused columns, so that $`s`$ now denotes its support size. The row differences have rank $`s-1`$. Indeed if their common nullspace had dimension at least two, it would contain a nonzero vector of sum zero. We could move the probability along it until a weight vanishes.

Choose $`s`$ rows with independent differences from the first. The determinant of
```math
 \begin{pmatrix}
 \mathbf1^T&0\\ X_1&1\\ \vdots&\vdots\\ X_s&1
 \end{pmatrix}
 \tag{3}
```
is nonzero by normalization. Cramer's rule gives $`\lambda=N/d_0`$ on its support, with positive primitive integer weights $`N`$ of sum $`d_0`$ dividing the absolute determinant.

**For $`s\le5`$ the determinant cannot be a multiple of $`Q`$ in (1).** Through four columns Hadamard gives $`\sqrt{s}(s+1)^{s/2}\le50`$. For five, the determinant has absolute value at most 160. To see this, round every entry in the box, including the top right zero, to a sign without decreasing the absolute determinant, using linearity in each entry. In a six by six sign matrix, group rows by parity of the number of negative entries. Two rows in the same group have inner product of absolute value at least two. Pick two disjoint same-group pairs. Their two Gram determinants are at most 32 each. Bound the two remaining squared lengths by six each. The volume bound from these four blocks gives at most $`32\cdot6=192`$ for the absolute determinant, strictly less for an invertible matrix because some same-group rows in different blocks are not orthogonal. Subtracting the first row from the five others gives divisibility by 32. This proves the bound 160.

For $`155\le Q\le160`$ the only possible ratio is $`59/155`$, by the positive-integer identity above (the only possible coefficients are both one). The determinant would have to be odd. With no zeros in the five by five block, (3) has rank at most two modulo two. Each zero increases this by at most one, so at least four zeros are necessary. The bottom five rows then have total squared length at most 26. Hadamard and the arithmetic-geometric mean give squared determinant at most $`5(26/5)^5\lt155^2`$.

### Application to the knots

If no strict balanced correction on $`F`$ exists, finite separation gives a probability $`\lambda`$ on $`Z`$ for which $`X_i=(G_k(i))_{k\in Z}`$ has constant average $`\gamma`$ on $`F`$. Choose one with smallest support. For a test vector supported on $`F`$ use
```math
 z_i=(i+1)(a_{i+1}-a_i)+(L-i)(a_{i-1}-a_i),
```
omitting any term with missing neighbor. It need not have sum zero. The [two-sign dilation calculation](both-signs.md#two-moves-on-the-original-cells) gives
```math
 \sum_i z_i=L(a_0+a_e-1),\qquad B_z(k)=L U_k-2m\quad(k\in Z).
```
Indeed relative to the zero-extended formula add $`L a_0`$ at zero and $`L a_e`$ at $`e`$. At a positive interior the reference addition of $`L`$ at $`e`$ gives slope $`-2m`$, and changing the additions contributes $`L(a_0b_j+b_e a_{e-j})`$. Reflect for negative interiors. Pairing with the probability yields
```math
 \rho=\sum_k\lambda_k U_k-(a_0+a_e-1)\gamma .
```
Both terms have denominator dividing $`d_0`$. This contradicts (3) for $`s\le5`$ and proves the knot assertion.

## The interval proof

If (2) fails, separation gives a probability $`\lambda`$ of smallest support on $`E`$ satisfying
```math
 \sum_k\lambda_k H_k=c\sigma .
 \tag{4}
```
Write $`s`$ for the support size and restrict the coordinates to this support. Label an edge by its inner magnitude $`j=\max(k,-k-1)`$. Set
```math
 (p_k,q_k)=
 \begin{cases}
 (b_j+a_{e-j},0)&k>0,
 \\ (0,a_j+b_{e-j})&k\lt0 .
 \end{cases}
```
Then
```math
 p\cdot\lambda=q\cdot\lambda=\rho,\qquad
 |H_k\cdot\sigma|=\mathbf1_{p_k+q_k=1}.
 \tag{5}
```
Indeed $`H_k\cdot\mathbf1=q_k-p_k`$ and for $`D=\sum_jD_j`$ the [incidence identity](adjacent-contacts.md#an-explicit-direction-for-one-sign-and-a-necessary-condition-on-both-signs) reads $`H_k\cdot D=2m-n(p_k+q_k)`$. Both test vectors are perpendicular to $`\sigma`$. For the second identity the two products with $`a,b`$, in that order, are $`(-a_{e-j},-b_j)`$ on the positive sign and $`(a_j,b_{e-j})`$ on the negative. For example the product with $`a`$ is the forward difference of $`C(k)+[a,a]_k`$, a count of red cells. The product with $`b`$ uses $`C(k)+[b,b]_k`$ instead.

If $`c=0`$ put
```math
 X_i=(b_{i+k}-a_{i-k-1})_k\qquad(0\le i\le L).
```
The consecutive differences have entries $`H_k(i)`$. Thus these rows have constant average, and the probability is also minimal for this property. By (5) the denominator $`Q`$ divides the weight sum in (3). This is impossible for $`s\le5`$. In particular the unrestricted interval correction, with no perpendicularity requirement, already follows without enumeration.

### A nonzero multiple of the spin

Let $`c\ne0`$. Define integer rows
```math
 Y_i=\mathop{\mathrm{sgn}}(c)\,\sigma_i (H_k(i))_k,\qquad v=\sum_{i=0}^e Y_i.
```
Every row has average $`|c|`$ and entries of magnitude at most two. The first row has entries of magnitude at most one, since only one color difference can contribute at the left endpoint. As before the differences from $`Y_0`$ have rank $`s-1`$ by minimality in (4). Indeed annihilating the differences is equivalent to a combination proportional to $`\sigma`$, allowing the proportionality factor to vary. The differences span the image of the slope map on $`\sigma^\perp`$, restricted to the support. The rows themselves have rank $`s`$ since their common average is nonzero.

The nonzero row $`q-p`$ belongs to the span of the differences because $`\sum_i\sigma_i=0`$. Use it with $`s-2`$ independent additional differences and a first row of ones in the normalization system. Thus $`s\ge2`$. Write $`\lambda=N/d_0`$ in primitive form, again with $`d_0=\sum_k N_k`$ dividing the absolute determinant. Expanding the differences, terms with two copies of $`Y_0`$ vanish. The row $`q-p`$ has norm at most $`2\sqrt{s}`$. Hadamard gives
```math
 d_0\le 2s^{s/2}\left(2^{s-2}+(s-2)2^{s-3}\right).
 \tag{6}
```
This is at most 256 through four columns and less than 2237 for five.

Let $`g=\rho d_0`$, $`t=|c|d_0`$, $`r=Lt`$. All are positive integers by (5) and $`Y_i\cdot N=t`$. In particular
```math
 \mathbf1\cdot N=d_0,\quad p\cdot N=q\cdot N=g,\quad v\cdot N=r,\qquad
 2Qt\mid r,\quad r\le 2g .
 \tag{7}
```
Indeed $`Q`$ divides $`n`$, and $`|v_k|=\mathbf1_{p_k+q_k=1}\le p_k+q_k`$. It follows that $`g\ge Q`$, so $`d_0`$ is a multiple of $`Q`$ greater than $`2Q`$. This excludes $`s\le4`$.

### The finite exclusion for five columns

The [checker](check_five_ties.py) uses just (5)–(7), the bound on $`Y_0`$ and the required rank of the rows. In particular it does not search words up to a board size.

1. Enumerate $`1\le d_0\le2236`$, $`51d_0\lt134g`$, $`21g\lt8d_0`$. Reduce $`g/d_0`$ to find $`Q`$. Try every multiple $`r`$ of $`2Q`$ through $`2g`$ and every positive divisor $`t`$ of $`r/(2Q)`$.
2. Up to a simultaneous permutation of columns, try all multisets of five labels $`(p_k,q_k,v_k)`$. The seven choices are the zero triple and $`(1,0,\pm1),(2,0,0)`$ with either order of the first two entries. Both $`p,q`$ must be nonzero, and a zero triple must occur since $`2g\lt d_0`$. The four rows $`\mathbf1,p,q,v`$ are independent. The first three are independent by those label requirements. If $`v`$ were dependent, the zero triple would force $`v=\alpha p+\beta q`$ with $`\alpha,\beta\in\{-1,0,1\}`$. Hence $`r=g`$ or $`2g`$. Writing $`d_0=hQ`$ gives $`g=hP`$ with $`h\le14`$, impossible since $`Q\mid r`$ and $`\gcd(P,Q)=1`$. Also $`v`$ must have a positive entry.
3. Solve the four equations for the weights, leaving one weight $`w`$ free. The function `basis_matrix` appends a coordinate row giving a nonsingular matrix. Its cofactor matrix supplies the affine formulas for all five weights. Try every $`Y_0\in\{-1,0,1\}^5`$. The equation $`Y_0\cdot N=t`$ determines $`w`$, is impossible, or leaves all $`1\le w\lt d_0`$ to try. Keep positive primitive integer solutions. For the remaining test we only need the sorted weights and $`t`$.
4. Compute the rank of **all** rows $`Y\in\{-2,-1,0,1,2\}^5`$ with $`Y\cdot N=t`$. The checker matches sums of three and two coordinates and eliminates with integer pivots. Every actual $`Y_i`$ occurs after the same sorting permutation. We need rank five.

There are 311 numerical parameter tuples, 87 independent label lists before testing positivity of an entry of $`v`$, and 59,084 distinct weight tests. The exhaustive rank counts are

| Rank | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Count | 339 | 28,265 | 20,925 | 9,555 | 0 |

This contradicts the required rank. Thus every obstruction in (4) needs at least six signed intervals, and the interval assertion follows.

## Three ordinary exchanges on partitions passing the endpoint test

All cells occur as endpoints of maximizing pairs. No single integer distance has strictly negative slopes on every contact. In order, the words are

```text
1011011100000001101101
10001000111011111101100000
10110001110111010000001101
```

Their ratios are outside (1). They illustrate the knot test with smaller denominators. For three columns (3) has absolute determinant at most $`\sqrt{3}\,4^{3/2}\lt14`$. At odd determinant the three by three block has at least two zeros by the same parity argument, giving squared determinant at most $`3(10/3)^3\lt11^2`$. Thus neither 11 nor 13 can divide it. The cases with fewer columns follow from Hadamard directly.

Use $`d=V_1`$. The checker solves for a signed distance combination $`x`$ vanishing outside $`F`$, with slope minus one on $`Z`$, taking nonpivot coefficients zero in increasing distance order. It verifies the rank increase of three in each case and applies $`(A V_1+x)/T`$ up to complement.

| Original ratio | Zero slopes | Rank of $`S`$ | $`A`$ | $`T`$ | New ratio |
|---|---|---:|---:|---:|---:|
| 5/11 | −6, 6, 7 | 18 | 2 | 128 | 14763097/32530432 |
| 6/13 | −8, 6, 8 | 25 | 2 | 128 | 23380932461/50722766848 |
| 6/13 | −6, 6, 8 | 23 | 4 | 1024 | 11515674603487/24953924616192 |

Run `python3 -I -O -B check_five_ties.py` in this directory. Besides the enumeration and the three exact exchanges, it tests the dilation and interval identities on 350 interior contacts and 956 maximizing intervals through twelve cells. The checker verifies nonnegative ordinary coefficients, complementary heights, balance, the box and the peak over all signed knots. The written arguments and computation await independent review.
