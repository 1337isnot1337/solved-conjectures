# Clearing the intermediate slope-root band in the top lower cap

**Unreviewed partial checkpoint for #145, Erdős dot 2.** This closes the remaining root-distance band from [the preceding note](lower-fourth-intermediate-root-band.md), hence the lower-transition strip $`0.1698\le h\le0.1715`$ in the current fourth-moment draft. The lower degree-cap ranges are not settled, and neither the fourth moment itself nor the full conjecture is claimed.

## Setup and pole series

Use all notation from the preceding note. Work with $`\tau\le s\le z`$, where the isolated root has $`|r_0|=X^{-s}`$ and $`|r_0|`$ exceeds a sufficiently large fixed multiple of $`L`$; closer roots are already cleared. Set $`\rho=E-s+10^{-4}`$. The lower bound on the next root gives
```math
 U=(w-r_0)V,\quad |V|\asymp SX^s
 \quad (|w|\le X^{-\rho}).
```
Indeed $`S`$ is comparable to $`|U(0)|`$ and the nearer root is removed. On $`|w|\le cX^{-s}`$, $`c<1/2`$, $`|U|\asymp S`$; choose the earlier fixed-multiple cutoff so this disk contains the observation interval. Interpolation as in the [close-root argument](lower-fourth-close-root-cancellation.md), followed by $`M/S\ll X^E`$, gives
```math
 |W|/S\ll \delta (R/L)^5 X^{11\mu}+X^{E}R^6
 \quad (|w|\le R,\; R\ge cX^{-s}).
```
At $`R=X^{-\rho}`$ the second term dominates because $`z-\rho>5\mu`$. At $`R=cX^{-s}`$ the second term dominates for $`s\le(z+\tau)/2`$, by $`z-s>5\mu`$ there.

Write the solution near $`e=0`$ as a power series, with $`n`$-th term a signed Catalan coefficient times $`D^{n-1}W^n/U^{2n-1}`$. This is a convergent geometric-majorized series when $`M|W|/S^2=o(1)`$ and $`|U|\asymp S`$; at observed points its branch is the one with $`|e|\ll\delta`$, since $`S/M\gg X^{-E}\gg\delta`$. In a cofactor column $`(w-r_0)^j(f+e)`$, keep the first $`n_j=\lfloor(j+1)/2\rfloor`$ series terms. Multiplication removes the pole of each kept term exactly, so each is analytic on the large disk $`X^{-\rho}`$. The Taylor coefficient at degree $`k`$ in the $`n`$-th kept term, $`1\le n\le n_j`$, has exponent of loss at most
```math
 (2n-1)(E-s)+(k-j-4n-1)\rho .
```
This uses $`|W|/S\ll X^ER^6`$, $`M/S\ll X^E`$, and $`|V|\asymp SX^s`$; fixed exponential constants in $`k`$ and constants depending on the fixed number of columns are harmless.

## Lower half of the root-distance range: large analytic determinant

If $`s\le(z+\tau)/2`$, on the small disk $`cX^{-s}`$ the quadratic expansion converges, since $`6s>2E`$. Its remainder after $`n_j`$ terms, times $`(w-r_0)^j`$, is bounded there by a constant times $`X^{(2n_j+1)E-6(n_j+1)s-js}`$. Its Taylor coefficient at degree $`k`$ therefore has exponent at most
```math
 (k-j)s-j(3s-E),
```
since $`n_j\ge j/2`$ and $`E<2s`$. The large-disk exponent for the kept terms is at most $`(k-j)\rho`$, and the model term has bounded Taylor coefficients of fixed order. Use $`m=4096`$, $`m`$ pure columns and $`m`$ cofactor columns as before in the shifted basis. Among the assigned degrees $`k_j\ge m`$, first check permutations of $`m,\ldots,2m-1`$; increasing degrees gives geometric convergence with slope at least $`z-s>0`$. Put $`\Delta=s-\rho>0`$, $`K=3s-E`$. The total exponent loss is at most
```math
 \rho m^2+\sum_{j=0}^{m-1} (2m\Delta-j(\Delta+K))_+
 \le m^2\left(\rho+\frac{2\Delta^2}{\Delta+K}\right)+2m\Delta.
```
The sum bound follows by comparison to the full positive-part integral and the initial height. The exponent remaining after integer scaling is at least
```math
 m^2 \left(2z-p_*-\rho-\frac{2\Delta^2}{\Delta+K}\right)
 +m(3p_*-1-z-2\Delta).
```
The quadratic-over-linear expression is convex on the positive-denominator domain (or directly by Cauchy–Schwarz); the rest makes the leading margin concave in $`h,z,s`$. By the [exact checker](check_top_lower_pole_band.js) its value exceeds $`0.0015`$ at all eight vertices of this affine band, hence throughout. The linear contribution per column is greater than $`-2`$; $`m=4096`$ suffices.

## Upper half: fifteen columns and pointwise remainder

If $`(z+\tau)/2\le s\le z`$, instead use nine pure columns $`d^0,\ldots,d^8`$ and six $`q`$-linear columns with $`j=0,\ldots,5`$; the integer cost is $`51p+6(1-2p)`$. Keep the same analytic parts on the large disk. At an observation $`W/U=O(\delta)`$, so the $`n_j`$-term series remainder is $`O(\delta^{n_j+1}(M/S)^{n_j})`$ before multiplication by $`(w-r_0)^j`$. After multiplication its saving as an arbitrary vector is $`(n_j+1)v-n_j E+js`$. For analytic columns use the maximum of zero and the displayed large-disk loss over $`n=1,\ldots,n_j`$. Just as in the eleven-column calculation, for any choice of arbitrary columns the analytic degrees need only be assigned among $`9,\ldots,14`$; larger degrees sum geometrically. The 106,616 exact vertex assignments give minimum margin $`0.183596`$; each assignment has concave piecewise-affine margin, so the eight vertices suffice.

In either case, the determinant gives a new nonzero relation linear in $`q`$, whose intersection with the absolutely irreducible $`q`$-quadratic is bounded. Together with the near and far cases and the terminal/raw bound this clears the stated substrip. This proof does not clear the lower intervals where $`A,B,D`$ have larger degrees and more than one nearby slope root may occur.
