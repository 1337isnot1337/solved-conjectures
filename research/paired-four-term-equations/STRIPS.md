# Uniform commonness from ratio 233/40 onwards

**Theorem.** If the ratio of the larger to the smaller absolute coefficient satisfies $`r\ge233/40`$, the equation
```math
 ax+by=ax'+by'
```
is common over integer intervals, with the exact weighted quantifiers in [Dong, Mani, Pham and Tidor, Definition 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=4). The sufficiently large size threshold may depend on $`a,b`$. There is no restriction on the denominator of $`r`$.

This strengthens the [first positive range](PROOF.md). We may assume $`0\lt a\lt b`$ are coprime and $`r=b/a`$ is nonintegral in $`[233/40,16)`$, using the [integer classification](INTEGER-RATIOS.md) and the original estimate from 16 onwards. Write $`\ell=\lfloor r\rfloor`$.

The proof is computer-assisted. All finite certificates use [exact rational arithmetic](check_strips.py). The main reduction removes the denominator from the matrices to be tested. Fourier analysis bounds the cost of sampling one family of prefixes. A second estimate controls both ends of the other family, including where the number of entries in a column changes. We then handle the residue totals separately.

## 1. Quadratic form and two families of prefixes

Use the notation $`Q,D_1,D_2,F,M`$ of [the quadratic expansion](PROOF.md#1-the-quadratic-variation). It suffices to show $`Q(f)\ge0`$ for every symmetric real $`f`$. Write $`n=bN+s,\ 0\le s\lt b`$. Define
```math
 \Delta_u Z(i)=Z(i)-Z(i-u),\qquad J_u=\Delta_u^*\Delta_u/4,\qquad
 H_u Z(i)=\sum_{j=0}^{u-1}Z(i-j).
```
Operators without a subscript $`u`$ in what follows use $`u=1`$. All finite sequences acted on by these operators are zero-extended.

Let $`w_i,m_i`$ be the sums of $`f`$ in the classes of $`i`$ modulo $`a,b`$ respectively, indexed periodically. Use the norms of one period for these vectors. Put
```math
 Z(i)=\sum_{j\ge0} f(i-aj)-w_i/2\quad (1\le i\le n-a),
 \qquad
 U(i)=\sum_{j\ge0} f(i-bj)-m_i/2\quad (1\le i\le n-b).
```
Write $`\mu=\|w\|+\|m\|`$, $`B=\mu(\mu+\|Z\|+\|U\|)`$. Constants in the estimates may depend on $`a,b`$. The following are bounds in the whole-line $`\ell^2`$ norm.
```math
 \|H_a Z-H_b U\|+\|\Delta_a Z-\Delta_b U\|=O(\mu).
 \tag{1}
```
In the first difference each term agrees with $`F(i)-M/2`$ on $`1\le i\le n-1`$, except for boundedly many omitted initial or final class prefixes whose centered values are half a class total up to sign. Both terms vanish outside that range. For the second difference each term agrees with $`f`$ except for half-total corrections at the first and last element of each class.

Split $`Z`$ into the $`a`$ class sequences $`z_j`$. If class $`j`$ has size $`t_j+1`$, its sequence consists of the $`t_j`$ interior centered prefixes. For $`L=N,N+1`$, set
```math
 x_j=(z_j(i))_{i=1}^L,\qquad x'_j=(z_j(t_j+1-i))_{i=1}^L,
 \qquad X=\sum_j x_j,\quad X'=\sum_j x'_j .
```
Here and below the dependence on $`L`$ is understood. We have $`X'=-X`$ by reflection between the classes, and $`X_i=F(ai)-M/2`$. Let $`Y_d=(H_b U)(bd)`$ on all integers. It is supported on $`1,\ldots,N`$ and has sum zero since $`U(n-b+1-i)=-U(i)`$. In the cross term we may use $`Y_d`$ for $`F(bd)-M/2`$ at total cost $`O(B)`$ as in (1), including $`bd=n`$.

The long-step distance identity and short-step window formula in [the first proof](PROOF.md#3-finite-grid-reductions-for-the-common-range) give
```math
\begin{aligned}
 D_1&=(n-aN/2)\|m\|^2+2a\|U\|^2+O(B),
 \\ D_2&=b\,\mathbb E_L\sum_j
 \left(\|\Delta_L z_j\|^2+w_j\sum_{i=1}^L(x_j(i)-x'_j(i))\right)
 +\tfrac n2\|w\|^2 .
\end{aligned}
```
The expectation gives weights $`1-s/b,s/b`$ to $`N,N+1`$ respectively. For the second formula, the two ends of a width $`L`$ window sum replace $`x_j(i),-x'_j(i)`$ by $`x_j(i)+w_j/2,-x'_j(i)+w_j/2`$. In the first formula the omitted complete prefixes in the shorter classes contribute $`O(\|m\|^2)`$.

Set $`q_j=w_j-2M/b`$ and $`\mathcal L(z)=\sum_j q_j\sum_{i=1}^L(x_j(i)-x'_j(i))`$. The cross terms, with the contribution at difference zero, are
```math
 8\langle X,Y\rangle-4M\sum_{i=1}^L X_i+2NM^2+O(B).
```
Indeed the expansion uses $`N`$ samples, with zero sum for $`Y`$. Changing the linear sum from $`N`$ to $`N+1`$ when needed costs $`O(B)`$.

## 2. Constants and statement of the two estimates

Use the following polynomials and rational functions of $`S\in[0,1]`$.
```math
 p(S)=\alpha-\beta S-\gamma S^2,\qquad
 h(S)=c+\frac{dS}{1+kS}.
```
The six coefficients are positive except that $`\gamma`$ is zero unless $`\ell=6`$. Use the constants below, given **in units of one millionth**. The last parameter $`r_*`$ is the lower endpoint of the range under consideration, $`233/40`$ at $`\ell=5`$ and $`\ell`$ otherwise.

| $`\ell`$ | $`\alpha`$ | $`\beta`$ | $`\gamma`$ | $`c`$ | $`d`$ | $`k`$ |
| --- | --- | --- | --- | --- | --- | --- |
| 5 | 160000 | 234000 | 0 | 295000 | 1200000 | 415000 |
| 6 | 124635 | 165361 | 77208 | 288376 | 1282554 | 281962 |
| 7 | 105000 | 170000 | 0 | 234000 | 1490000 | 660000 |
| 8 | 88000 | 140000 | 0 | 198000 | 1510000 | 755000 |
| 9 | 74000 | 119000 | 0 | 180000 | 1530000 | 880000 |
| 10 | 63000 | 101000 | 0 | 170000 | 1550000 | 1000000 |
| 11 | 55000 | 90000 | 0 | 134000 | 1300000 | 1000000 |
| 12 | 48000 | 80000 | 0 | 134000 | 1300000 | 1000000 |
| 13 | 35000 | 59000 | 0 | 134000 | 1300000 | 1000000 |
| 14 | 30000 | 51000 | 0 | 134000 | 1300000 | 1000000 |
| 15 | 27000 | 45000 | 0 | 134000 | 1300000 | 1000000 |

Put $`K=h(J_1)`$, equivalently the Fourier multiplier $`h(\sin^2\pi\theta)`$ on sequences. Define the transferred part of the energy by
```math
 I=2a\|U\|^2+b\langle Z,p(J_a)Z\rangle.
```

**Sampling estimate.** For a constant $`\eta>0`$,
```math
 I\ge \frac8r\langle Y,K^{-1}Y\rangle
 +\eta(\|U\|^2+\|Z\|^2)-O(B).
 \tag{2}
```

**Endpoint estimate.** Let $`t=\ell L+D`$ with $`D,L-D`$ both sufficiently large. Take any sequence $`z`$ supported on $`1,\ldots,t`$ and let $`x,x'`$ be its two length-$`L`$ ends, ordered from the outside in. Define $`W_L(x)`$ by
```math
 W_L(x)=\sup_{\mathop{\mathrm{supp}}(y)\subseteq[1,L]}
  \left(2\langle x,y\rangle-\langle y,K^{-1}y\rangle\right).
```
Then
```math
 \|\Delta_L z\|^2-\langle z,p(J_1)z\rangle
 \ \ge\ W_L(x)+W_L(x').
 \tag{3}
```
Each $`t_j=rL+O(1)`$ qualifies as $`N\to\infty`$ since $`r`$ is fixed and lies strictly between consecutive integers.

## 3. Proof of the sampling estimate

Use Fourier transforms on $`\mathbb Z`$ with exponential $`e^{-2\pi i\omega j}`$. For $`\theta=b\omega\bmod 1`$, put $`S=\sin^2\pi\theta`$, $`v=\sin^2\pi a\omega`$, $`C=2/r-(\beta+\gamma v)S`$. This last quantity is bounded below by a positive constant since $`(\beta+\gamma)(\ell+1)\lt2`$. Using (1) on the terms involving $`\Delta_a Z`$ and $`\Delta_a^2 Z`$, we have
```math
 I=I_0+O(B),\qquad
 I_0=b\int_0^1 (C|\widehat U|^2+\alpha|\widehat Z|^2)\,d\omega .
```

For a sequence $`W`$, the transform of $`W(bd)`$ is $`b^{-1}\sum_{b\omega=\theta}\widehat W(\omega)`$. Thus $`\widehat Y`$ is the average of the $`b`$ values $`\widehat H_b\widehat U`$, with the hat on an operator denoting its multiplier. Replace each summand by
```math
 (1-\lambda)\widehat H_b\widehat U+\lambda\widehat H_a\widehat Z,
 \qquad 0\le\lambda\le1 .
```
Even allowing $`\lambda`$ to depend on $`\omega`$, the new average $`\widehat Y_*`$ differs in norm by $`O(\mu)`$, by (1) and Cauchy. Choose $`\lambda`$ to minimize
$`(1-\lambda)^2|\widehat H_b|^2/C+\lambda^2|\widehat H_a|^2/\alpha`$. The minimum is the reciprocal of $`C/|\widehat H_b|^2+\alpha/|\widehat H_a|^2`$, ignoring the finitely many frequencies with zero denominators. Consequently Cauchy gives
```math
 |\widehat Y_*|^2\le
 B_r(\theta)\sum_{b\omega=\theta}
 (C|\widehat U|^2+\alpha|\widehat Z|^2),
 \qquad
 B_r(\theta)=\frac1{b^2}\sum_{b\omega=\theta}
 \frac{v}{\sin^2(\pi\omega)(\alpha+(2/(rS)-\beta)v-\gamma v^2)} .
```
Here we used $`|\widehat H_b|^2=S/\sin^2(\pi\omega)`$ and the corresponding formula for $`a`$.

For $`u\in\mathbb R`$ let $`s(u)=\sin^2\pi u`$, $`g(u)=(\sin(\pi u)/(\pi u))^2`$ with $`g(0)=1`$. By the partial fractions of the squared cosecant,
```math
 B_r(\theta)=\frac1{r^2}\sum_{j\in\mathbb Z}
 \frac{g((\theta+j)/r)}
 {\alpha+(2/(rS)-\beta)s((\theta+j)/r)-\gamma s((\theta+j)/r)^2}.
 \tag{4}
```
Indeed expand $`(\sin^2\pi\omega)^{-1}=\sum_{m\in\mathbb Z}(\pi(\omega+m))^{-2}`$ and use $`a\in\mathbb Z`$. Denominators are positive. For fixed $`S>0`$ and $`v\in[0,1]`$,
```math
 r^2(\alpha+(2/(rS)-\beta)v-\gamma v^2)
```
increases with $`r`$ here, since $`(\beta+\gamma-\alpha)(\ell+1)\lt1`$ and $`\alpha-\beta v-\gamma v^2\ge(\alpha-\beta-\gamma)v`$. In $`8B_r/r`$ we may therefore evaluate this entire factor at $`r_*`$, leaving the factor $`1/r`$ and the arguments $`(\theta+j)/r`$ unchanged.

For fixed $`S>0`$ put
```math
 f(v)=\frac{1}{\alpha+\lambda v-\gamma v^2},
 \qquad \lambda=\frac{2}{r_* S}-\beta,
 \qquad
 A(\phi)=\frac1\ell\sum_{i=0}^{\ell-1} f\left(s\left(\frac{\phi+i}{\ell}\right)\right).
```
The key is that the Fourier coefficients $`f_j`$ of $`x\mapsto f(s(x))`$ are nonnegative and nonincreasing in $`|j|`$. Indeed the denominator has constant coefficient $`D_0`$ and coefficients $`-D_1=-(\lambda-\gamma)/4`$ at distance 1 and $`-D_2=-\gamma/16`$ at distance 2. We have $`D_1\ge D_2\ge0`$ since $`2/r_*-\beta\ge5\gamma/4`$. Write it as $`D_0+D_1`$ minus the trigonometric polynomial with coefficient list $`D_2,D_1,D_1,D_1,D_2`$ centered at zero. The sum of the list is strictly less than $`D_0+D_1`$ because the original denominator at $`x=0`$ is $`\alpha`$. The geometric expansion converges absolutely in coefficient sum. Each convolution power is symmetric and nonincreasing outwards, since such nonnegative lists decompose into positive combinations of indicators of centered integer intervals and convolution of two of these has the same property.

The Fourier transform of $`g`$ on the line is the triangle $`(1-|\xi|)_+`$, by convolution of interval indicators. Consequently the transform $`G`$ of $`x\mapsto g(x)f(s(x))`$ linearly interpolates $`f_j`$ at the integers. The periodic function
```math
 \frac1r\sum_{j\in\mathbb Z}
 g((\phi+j)/r)\, f(s((\phi+j)/r))
```
has Fourier coefficients $`G(rj)`$ by integrating the periodization, with $`S`$ held fixed. They satisfy $`0\le G(rj)\le f_{\ell j}`$. In particular they are summable. Bounding the cosine in the Fourier expansion by 1 gives an upper bound of $`A(0)`$. A stronger bound is $`(A(0)+A(\phi))/2`$, since for each frequency
```math
 G(rj)\cos(2\pi j\phi)
 \le f_{\ell j}\max(0,\cos(2\pi j\phi))
 \le f_{\ell j}\frac{1+\cos(2\pi j\phi)}2.
```
Thus at $`\phi=\theta`$, (4) yields
```math
 \frac8r B_r(\theta)\le
 \begin{cases}
 4(A(0)+A(\theta))/r_*^2 & \gamma>0,
 \\  8 A(0)/r_*^2 & \gamma=0
 \end{cases}
 \quad\lt h(S).
 \tag{5}
```

Here is how the [checker](check_strips.py) verifies the strict inequality, including the limit at $`S=0`$.

* If $`\gamma=0`$, put $`y=\alpha S/((\alpha-\beta)S+2/r_*)`$. The middle expression is
```math
 \frac{8}{r_*^2\alpha}
 \frac{\sum_j\binom{\ell}{2j}y^j}
 {\sum_j\binom{\ell}{2j+1}y^j}.
```
Indeed $`f_j=\sqrt y\,u^{|j|}/\alpha`$ with $`u=(1-\sqrt y)/(1+\sqrt y)`$, by the geometric series. Summing over multiples of $`\ell`$ gives the formula after expanding the powers.
* For the shifted average, set $`v_i=s((\phi+i)/\ell)`$, and let $`e_j`$ be the elementary symmetric functions of
```math
 D_i=\alpha S+(2/r_*-\beta S)v_i-\gamma S v_i^2 .
```
Then $`A(\phi)=S e_{\ell-1}/(\ell e_\ell)`$. To compute these functions take $`U=s(\phi)`$, either $`0`$ or $`S`$. For $`j\le2\ell`$, expanding the sine power into exponentials gives
```math
 \sum_i v_i^j=\frac{\ell}{4^j}
 \left(\binom{2j}{j}+2\sum_{h=1}^{\lfloor j/\ell\rfloor}
 (-1)^{h\ell}\binom{2j}{j-h\ell}\cos(2\pi h\phi)\right).
```
The two possible nonconstant cosines are $`1-2U`$ and $`1-8U+8U^2`$. Applying Newton's identities to the power sums of the $`D_i`$ gives $`e_j`$ of degree at most $`j+\lfloor 2j/\ell\rfloor`$ in $`S`$. Indeed this holds first for power sums, and the sum of the floor terms for indices summing to $`j`$ is at most $`\lfloor 2j/\ell\rfloor`$. The denominator $`e_\ell`$ is positive for $`S>0`$, with a simple zero at zero, since the $`i=0`$ factor vanishes to first order there and the other factors tend to positive values. For $`\phi=\theta`$ this follows using $`s(\theta/\ell)\sim S/\ell^2`$ as $`\theta\to0`$. The checker clears the two denominators and $`1+kS`$. The difference has degree at most $`2\ell+5`$, so evaluating its polynomial formula at $`2\ell+6`$ consecutive integers and using Newton interpolation is exact. Divide out $`S^2`$ to include the limiting comparison.

In both cases the remaining polynomial is positive on $`[0,1]`$ by its Bernstein coefficients, subdividing as necessary. For degree bound $`m`$, the coefficient in position $`j`$ of the monomial $`S^i`$ is $`\binom ji/\binom mi`$, by the binomial theorem. Positive coefficients suffice because the Bernstein basis is nonnegative and sums to 1. Halving the interval by repeated adjacent averages is the usual Bernstein subdivision identity, obtained by substituting $`S/2`$ and $`(1+S)/2`$ into the basis functions.

Compactness makes the bound in (5) at most $`\rho h(S)`$ for some $`\rho\lt1`$. Integrating the Cauchy inequality, the integral of the sum over $`b\omega=\theta`$ is $`I_0`$. Thus $`(8/r)\langle Y_*,K^{-1}Y_*\rangle\le\rho I_0`$. Replacing $`Y_*`$ by $`Y`$ costs $`O(B)`$ since $`K^{-1}`$ is bounded. The remaining $`(1-\rho) I_0`$ controls both norms in (2).

## 4. Local form of the endpoint cost

We prove (3). Put $`\tau=4/d`$, $`\nu=1/c+k/d`$, and take a positive rational $`\delta`$ with $`\delta(\tau+\delta)\le \tau\nu`$. The checker rounds $`\sqrt{\tau^2+4\tau\nu}`$ down to six decimal places, subtracts $`\tau`$ and divides by 2.

For $`y`$ supported on $`1,\ldots,L`$,
```math
 \langle y,K^{-1}y\rangle=
 \inf_v\left(c^{-1}\|y-\Delta_1v\|^2+
 \tau\|v\|^2+(k/d)\|\Delta_1v\|^2\right),
 \tag{6}
```
where $`v`$ ranges over all square-summable sequences. This follows by completing a square at each frequency using $`|1-e^{-2\pi i\theta}|^2=4S`$. The minimizer is a bounded multiplier applied to $`y`$, since $`\tau>0`$.

Optimizing the $`L`$ coordinates of $`y`$ separately, we get
```math
 W_L(x)\le\sup_{v_0,\ldots,v_L}
 \left(c\sum_{i=1}^L x_i^2+2\sum_{i=1}^L x_i(v_i-v_{i-1})
 -\tau\sum_{i=0}^L v_i^2-\frac{k}{d}\sum_{i=1}^L(v_i-v_{i-1})^2
 -\delta(v_0^2+v_L^2)\right).
 \tag{7}
```
For the last term use $`\nu(A-B)^2+\tau B^2\ge\delta(A^2-B^2)`$, a two-by-two positive semidefinite inequality. Telescope it along each exterior tail of $`v`$, where $`y=0`$. This accounts for every summand outside $`0,\ldots,L`$. Reversing $`x`$ preserves both $`W_L`$ and the right hand side, reversing and negating the auxiliary sequence as necessary.

We prove the endpoint estimate using (7). Take the two ends in increasing subscript order, $`x_i=z_i`$ and $`\widetilde x_i=z_{t-L+i}`$, $`1\le i\le L`$. From
```math
 \|\Delta_L z\|^2-\langle z,p(J_1)z\rangle
```
subtract the two expressions inside the supremum in (7), using separate auxiliary variables at the two ends. Denote the resulting matrix by $`M(D,L-D)`$ in the convention that its form is $`u^TMu`$.

## 5. Two cuts in the matrix

All matrix entries in this step have explicit rational values. We describe why the finite checks apply to unbounded $`D`$ and $`L-D`$.

Use cyclic columns $`1,\ldots,L`$ with $`L`$ representing residue zero. Put each $`z_i`$ in column $`i\bmod L`$. For each of the two end blocks with offset $`o=0,t-L`$, put $`v_j`$ in column $`o+j\bmod L`$, including $`v_0`$. Within each column take the $`z`$ coordinates in order, then left and right auxiliary coordinates in that order, increasing the index within each type. Columns $`1,\ldots,D`$ have $`\ell+1`$ entries of $`z`$, and the remaining $`L-D`$ columns have $`\ell`$. Each column has one outgoing auxiliary value per end. The two initial values $`v_0`$ are extra, in columns $`L,D`$ respectively.

Let $`h_0`$ be 2 if $`\gamma>0`$ and 1 otherwise. Apart from the two end costs, the diagonal is $`2-\alpha+\beta/2+3\gamma/8`$. The off-diagonals at distances $`1,2,L`$ in the original $`z`$-order are respectively $`-(\beta+\gamma)/4,\gamma/16,-1`$. The end costs connect only within a column or to a neighboring column. Thus the cyclic column bandwidth is $`h_0`$. On either run of columns the local rule is constant away from the boundaries. A step by $`L`$ changes the row in the column, while a step by 1 goes to the next column in the same row, incrementing the row at a wrap. The left end runs along the first row from column 1 to column $`L`$. The right end runs along the last available row from column $`D+1`$ cyclically through column $`D`$. This also describes exactly where the auxiliary differences start and stop.

Take $`p_*=5`$ at $`\ell=6`$ and $`p_*=4`$ otherwise. Independently take both run lengths in
```math
 \{2p_*+2h_0+1,\ldots,2p_*+3h_0\}.
```
In **each** run cut after its first $`p_*+h_0`$ columns. The $`h_0`$ columns on each side are two groups with identical diagonal matrix $`A`$ and off-diagonal block $`B_0`$, potentially different for the two runs. The checker verifies positive definiteness of the following matrices.

* For each cut, an edge matrix with blocks $`P,B_0,B_0^T,A-P`$ in row order, for a rational symmetric $`P`$.
* The entire base matrix after subtracting both edge matrices on their respective pairs of groups.

The bandwidth shows that lengthening either run by $`h_0`$ inserts another copy of its regular group at that cut, replacing the crossing link by two identical links. To see this directly, keep the order in each row, increment the column labels to the right of the insertion, and place the new values of $`z`$ at the same row numbers as in the adjacent regular groups. No incomplete column or initial auxiliary value is split. The vertical step remains one row, the wrap has the same row increment, and each end sequence acquires $`h_0`$ regular entries with exactly the same difference rule. Terms that are retained on either side have unchanged coefficients. Every link lost was between the two indicated groups, and no link can skip an inserted group. This works independently at both cuts, including when the first insertion changes the starting column of the right end.

As in [the single-cut argument](INTEGER-RATIOS.md#4-inserting-a-repeating-block), add one edge matrix per link in each chain of groups to the residual base matrix. Each inserted group gets $`P+(A-P)=A`$. This proves positivity for every number of insertions. The $`h_0`$ choices in each run give all sufficiently large pairs of run lengths. The [checker](check_strips.py) multiplies by a common integer denominator. The split is suggested by eliminating middle vertices of paths and then verified directly. Positive definiteness is certified by the [one-sided integer Schur complement test](INTEGER-RATIOS.md#5-exact-positive-definiteness-tests). In particular this test includes both places where the row count changes and both ends of each auxiliary sequence.

## 6. Accounting for the residue totals

Write $`C_L(z)=\sum_j(\|\Delta_L z_j\|^2-\langle z_j,p(J_1) z_j\rangle)`$. Let $`K_L`$ denote the positive matrix of $`W_L`$. The estimate just proved and Cauchy give the nonnegative form
```math
 \mathcal A_L(z)=C_L(z)-
 a^{-1}\big(\langle X,K_L X\rangle+\langle X',K_L X'\rangle\big)\ge0.
 \tag{8}
```
By definition $`W_L(x)`$ dominates $`2\langle x,y\rangle-\langle y,K^{-1}y\rangle`$ for every $`y`$ supported on these $`L`$ indices. Use $`y=-2aY/b`$ for $`X`$ and its negative for $`X'`$. Since $`X'=-X`$, this bounds
```math
 b C_L(z)+8\langle X,Y\rangle+\frac8r\langle Y,K^{-1}Y\rangle
 \ \ge\ b\mathcal A_L(z).
```
Combining with Sections 1–2 gives
```math
\begin{aligned}
 Q(f)\ge{}& b\,\mathbb E_L(\mathcal A_L(z)+\mathcal L(z))
  +\eta(\|U\|^2+\|Z\|^2)
 \\  &+(n-aN/2)\|m\|^2+\tfrac n2\|w\|^2+2NM^2-O(B).
\end{aligned}
\tag{9}
```

For a vector $`x`$ on $`1,\ldots,L`$ with a bounded number of constant pieces of height $`O(\mu)`$, we have
```math
 K_L x=cx+O_{\ell^2}(\mu).
 \tag{10}
```
Indeed $`K_L`$ is the inverse of the compression of $`K^{-1}`$ to this support, by completing the square in $`y`$. The operator $`K^{-1}-c^{-1}I`$ has multiplier bounded by a constant times $`|1-e^{-2\pi i\theta}|`$, and $`\|\Delta_1 x\|=O(\mu)`$ including the end jumps. Compress and use the uniformly bounded inverse, whose norm is at most $`\|K\|`$.

For $`u=\ell,\ell+1`$, write $`T_u^0`$ for the tridiagonal matrix of size $`u`$ with diagonal $`2-\alpha`$ and neighbors $`-1`$. Write $`e=(1,0,\ldots,0,-1)^T`$ and let $`P_e`$ be the diagonal projection onto the two endpoint coordinates. For $`\sigma=0,c`$ the [rational check](check_strips.py) verifies
```math
 T_u^0-\sigma P_e>0,\qquad
 v_u^\sigma=(T_u^0-\sigma P_e)^{-1}e,\qquad
 e^T v_u^\sigma\lt 2/(1-\sigma).
 \tag{11}
```
It uses tridiagonal elimination and reversal antisymmetry of the solution.

Put $`\bar w=M/a`$ and $`\bar q=(1-2/r)\bar w`$. In every column of each $`z_j`$ array, of length $`u`$, define the vector $`R_j`$ in that column by
```math
 (w_j-\bar w)v_u^0+\bar q\,v_u^c .
```
Then, writing $`\mathcal A_L(z,R)`$ for the symmetric bilinear form associated with (8),
```math
 \mathcal A_L(z,R)=\mathcal L(z)+O(\mu\|Z\|).
 \tag{12}
```
Here are the details. On $`R`$, the vertical differences and the constant part of $`p`$ give exactly $`T_u^0`$ in each column. Horizontal shifts of distance at most two encounter only $`O(1)`$ jumps in each row, so the other terms of $`p`$ contribute an error of norm $`O(\mu)`$. Each end array of $`R`$ has a bounded number of constant pieces, so (10) applies. In the sum for the first end, all class lengths in column $`i`$ are equal except in $`O(1)`$ columns, since the $`t_j`$ differ by at most one. At the reverse end, index $`i`$ uses the column with the same residue as $`t_j+1-i`$ modulo $`L`$. These residues differ by at most one step cyclically across the classes, and the column length again agrees except for $`O(1)`$ indices at the two transitions. In either sum the $`w_j-\bar w`$ terms therefore cancel away from these exceptions. Dividing by $`a`$, the two subtractions in (8) remove precisely $`c\bar q P_e v_u^c`$ there. This leaves $`q_j e`$ in every column up to errors of total norm $`O(\mu)`$, proving (12).

By construction $`\|R\|=O(\sqrt N\,\mu)`$. Applying the same calculation to $`R`$, summing the endpoint responses (11), and using $`\sum_j(w_j-\bar w)=0`$ outside the bounded number of exceptional columns gives, for a fixed $`\epsilon>0`$,
```math
 \mathcal A_L(R)\le
 2N(1-\epsilon)\left(\sum_j(w_j-\bar w)^2+\frac{a\bar q^2}{1-c}\right)
 +O(\sqrt N\,\mu^2).
```
Here $`L=N+O(1)`$. Since $`\mathcal A_L(z+R/2)\ge0`$, equations (9) and (12) show that the loss from the linear term is at most $`b/4`$ times this last bound, plus $`O(\mu\|Z\|)`$.

This uses the strict margin in (11) over just two possible column lengths. The coefficients also satisfy
```math
 (1-2/r)^2\lt (1-c)(1+4/r),
```
checked at the worst endpoint $`r=\ell+1`$. Thus the loss from the mean term is bounded strictly below $`(bN/2)a(1+4/r)\bar w^2`$ whenever $`\bar w\ne0`$. The deviation term likewise uses at most $`1-\epsilon`$ times $`(bN/2)\sum_j(w_j-\bar w)^2`$. Together these two budgets sum to $`(bN/2)\|w\|^2+2NM^2`$. Recalling $`n\ge bN`$, (9) therefore bounds $`Q`$ below by a positive constant times
```math
 N\mu^2+\|Z\|^2+\|U\|^2
```
up to $`O(\sqrt N\,\mu^2+B)`$. The error is bounded by $`O(N^{-1/2})`$ times the displayed quantity. This proves positivity for every sufficiently large $`n`$, and the [quadratic criterion](PROOF.md#1-the-quadratic-variation) completes the proof.

Run `python3 -I -B -O check_strips.py` in this directory. The finite checks are part of the proof. The passage to arbitrary denominators and arbitrarily large intervals is provided by the sampling inequality and the two insertions.

[Overview](README.md) · [Audit](AUDIT.md) · [Exact checker](check_strips.py)
