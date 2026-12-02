# Exact pole at zero of the shifted Lambert determinant

Use the normalized determinant $`Q_{h,k}(U,X)`$ from the [value-bound note](places-of-convergence.md), with arbitrary integers $`h\ge1`$, $`k\ge0`$. Lambrinoudis bounded its pole at zero by minimizing an explicit node cost. The minimum is attained after summing all tied configurations. This shows how much clearing at zero is unavoidable even if the cyclotomic estimates are improved. [Source manuscript, section on the zero place](https://github.com/clambro/lambert-nonquadraticity/blob/008e3136a95e1e1ea605837ca9742b8613b2034a/Nonquadraticity_of_Lambert_Series_Values.tex)

Put $`G=k\sum_{v=k}^{k+h-1}v`$ and define
```math
\begin{aligned}
w(j,r)&=(k+1+2(h-1-r))j-\sum_{v=k}^{k+h-1}\min(j,v),
\\ L_r&=r\quad(r\lt k),\qquad L_r=k+\lfloor(r-k)/2\rfloor\quad(r\ge k),
\\ A&=G-\sum_{r=0}^{h-1}\min_{j\ge L_r}w(j,r).
\end{aligned}
```
All minima are over integers. The coefficient of $`U^{-A}`$ in $`Q_{h,k}`$ equals, up to an overall sign, the following polynomial. All lower coefficients vanish.

| Condition | Leading polynomial |
| --- | --- |
| $`k\ge h`$ | $`1`$ |
| $`h-k\equiv0\pmod3`$, $`k<h`$ | $`1`$ |
| $`h-k\equiv1\pmod3`$, $`k<h`$ | $`X`$ |
| $`h-k\equiv2\pmod3`$, $`k<h`$ | $`X^2+X+1`$ |

In particular $`A=15963N^3-10N`$ is exact for the source's $`h=60N`$, $`k=3N`$, and its leading coefficient is a unit independent of $`X`$.

## Contribution of one minimizing configuration

We use the source's finite functional at zero and include the leading-coefficient calculation. Write $`x_j=U^j`$, $`P(t)=\prod_{k\le v<k+h}(t-x_v)`$, $`P_j(t)=P(t)/(t-x_j)`$ for nodes in the pole window. For a cutoff $`R>k+h`$, the functional is the sum of $`W_j+\Gamma_j x_j\partial_{x_j}`$ acting by evaluation at $`x_j`$, $`0\le j<R`$. At an ordinary node $`W_j=-x_j/P(x_j)`$ and $`\Gamma_j=0`$. At a pole,
```math
W_j=\frac{x_j P'_j(x_j)/P_j(x_j)-Z_R}{P_j(x_j)},\quad
\Gamma_j=-\frac1{P_j(x_j)},\quad Z_R=X+\sum_{v=1}^R\frac{U^v}{1-U^v}.
```
The moment determinant uses $`t^k`$ times this functional. Its coefficientwise limit is the source determinant before multiplication by $`U^{-G}`$, up to an overall sign from using $`P`$ in the denominator.

Apply the functional separately to each variable of the squared Vandermonde times $`\prod t_i^k`$ and divide by $`h!`$. This determinant identity follows by expanding the two Vandermondes by permutations. Sort the chosen node indices as $`j_0\le\cdots\le j_{h-1}`$. A repeated ordinary node contributes zero. At a pole a double node requires both derivatives to hit its vanishing squared difference. A triple node contributes zero because the three vanishing squared differences have total degree six, greater than the three derivatives available. Consequently $`j_r\ge L_r`$. The source's weight bound gives order at least $`\sum_r w(j_r,r)`$.

For a singleton pole at index $`j`$ in slot $`r`$, each later node contributes a leading square $`x_j^2`$ to the Vandermonde, and earlier nodes contribute factors independent of $`x_j`$ at leading order. Thus the derivative multiplies the leading monomial by $`k+2(h-1-r)`$. Now $`x_jP'_j(x_j)/P_j(x_j)`$ has constant term $`k+h-1-j`$, since $`x_j/(x_j-x_v)`$ tends to one precisely for $`v>j`$. The sign of the leading term of $`1/P_j(x_j)`$ is $`(-1)^{j-k}`$. After taking out the prescribed power of $`U`$, the singleton contributes
```math
b(j,r)=(-1)^{j-k}(2r-h+1-j-X).
```
For a double pole the two derivatives on $`(t_i-t_l)^2`$ give $`-2x_j^2`$. Sorting has multiplicity factor $`1/2!`$, and the leading coefficient of $`\Gamma_j^2`$ is one. Thus each doubled pole contributes $`-1`$. Each ordinary node before the pole window contributes $`-1`$. These factors multiply: after removing the vanishing factors from repeated nodes, all other squared differences have a unique leading monomial. Acting on a term of higher order with an Euler derivative cannot lower its order. No minimizing configuration below uses an ordinary node after the window.

## Summing the ties

For $`j<k`$ the forward difference of $`w`$ in $`j`$ is $`k+h-1-2r`$. For $`k\le j<k+h`$ it is $`h+j-2r`$, and after the window it is positive. For $`r<\min(k,h)`$ the unique minimum on $`j\ge r`$ is $`j=r`$. This proves the assertion if $`k\ge h`$.

Suppose $`d=h-k>0`$ and set $`s=\lfloor d/3\rfloor`$. For the next $`2s`$ slots $`r=k,\ldots,k+2s-1`$, the unique constrained minimum is $`j=k+\lfloor(r-k)/2\rfloor`$. They form $`s`$ double poles. For the remaining slots the possibilities follow from the forward difference just computed.

- If $`d=3s`$, every remaining slot has the two choices $`j=2r-h`$ and $`j=2r-h+1`$. The pairs of choices are mutually disjoint and start past the preceding doubles. Adding the two singleton factors gives $`(-1)^{2r-h-k}`$ independently of $`X`$.
- If $`d=3s+1`$, slot $`r=k+2s`$ is a single fixed node $`j=k+s`$ with factor $`\pm X`$. All later slots have the same independent pairs of choices.
- If $`d=3s+2`$, the fixed node $`j=k+s`$ in slot $`r=k+2s`$ can merge with the next slot. Choosing the same node next contributes $`-1`$. Choosing the following node gives the product of the two singleton factors, $`-X(X+1)`$. Their sum is $`-(X^2+X+1)`$. All subsequent choices are independent pairs.

These are valid configurations with the required capacities. Any configuration not minimizing some slot has strictly higher order. The leading sum computed above is independent of $`R`$ when $`R>k+h`$, so it survives the coefficientwise limit. Subtracting $`G`$ from the order gives the claimed coefficient for $`Q_{h,k}`$.

## Consequence for the direct height criterion

For $`h\to\infty`$ with $`k/h\to c\ge0`$ finite, the exact pole cost divided by $`h^3`$ tends to
```math
a(c)=
\begin{cases}
(2c^3+12c^2+6c+1)/18,&0\le c\le1,
\\ c^2+1/6,&c\ge1 .
\end{cases}
```
Indeed for scaled slot $`u=r/h`$ the minimizing node $`x=j/h`$ tends to $`u`$ for $`u<c`$. If $`c\le1`$ it is $`(u+c)/2`$ on $`[c,(2+c)/3]`$ and $`2u-1`$ thereafter. The scaled cost per slot is $`(c+1-2u)x`$ before the window, and $`(1-2u)x+x^2/2+c^2/2`$ inside. Integrating over these ranges and subtracting from $`c(c+1/2)`$ gives the formula. The original decay exponent $`T/h^3`$ tends to $`t(c)=c^2+2c+5/6`$. For $`0\le c\le1`$ one has $`15a(c)-t(c)=c(5c^2+27c+9)/3`$. For $`c\ge1`$ the difference is $`(42c^2-6c+5)/3>0`$. Equality in $`a(c)/t(c)\ge1/15`$ occurs at $`c=0`$. If $`k/h\to\infty`$, the exact unique choices $`j_r=r`$ give $`A=hk^2+O(h^3+h^2)`$ and $`T=hk^2+O(kh^2+h^3)`$, so the ratio tends to one.

The top coefficient in $`X`$ of $`Q_{h,k}`$ is a unit constant. This follows from the source's augmented determinant by taking its $`X`$ coefficient matrix $`U^{ij}`$ and evaluating the Vandermonde. Thus any scalar factor in $`\mathbb Q(U)`$ clearing all coefficients to polynomials is itself a polynomial and must have degree at least $`A`$. Even if every cyclotomic cost were removed, the criterion comparing the clearing degree with $`T`$ for this family cannot by itself cover rational bases with $`\log b/\log a>14/15`$. This is a limitation of that criterion. It does not exclude more precise arithmetic estimates after specialization or a different determinant.

The [independent integer check](check_zero_place.py) uses the augmented determinant, clears its denominators and uses fraction-free elimination. It checks the predicted leading polynomial up to the same sign at six integer values for each of 72 shapes, including all boundary congruences.

At the source dimensions, [a modular replay](check_source_dimensions.py) evaluates the augmented determinant at $`U=8`$. For $`(h,k)=(60,3)`$ at $`X=0,5`$ it gives pole exponent 15,953 both times. For $`(120,6)`$ at $`X=2`$ it gives 127,684. The odd parts of the augmented determinants are respectively 7, 7 and 1 modulo 8.
