# Unequal Mahler and Koksma exponents in the middle-third Cantor set

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3312)

[Bugeaud, Problem 10.38, p. 220](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238) asks whether the middle-third Cantor set contains a point with different polynomial and algebraic approximation exponents in some degree at least two. We give an affirmative answer. We can prescribe a whole finite list of differences at once, on a set of positive Hausdorff dimension.

## 1. Statement

We use [Definitions E.4](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=265) and [E.12](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=268) of Bugeaud. Write $`H(P)`$ for the largest absolute coefficient of an integer polynomial, and $`H(\alpha)`$ for the height of the primitive minimal polynomial of an algebraic number. For a real number $`\xi`$ define

* $`w_n(\xi)`$ as the supremum of the real $`w`$ for which infinitely many integer polynomials of degree at most $`n`$ satisfy $`0<|P(\xi)|\le H(P)^{-w}`$,
* $`w_n^*(\xi)`$ as the supremum of the real $`v`$ for which infinitely many real algebraic numbers of degree at most $`n`$ satisfy $`0<|\xi-\alpha|\le H(\alpha)^{-v-1}`$.

Write $`e_n,e_n^*`$ for the corresponding exponents restricted respectively to primitive irreducible polynomials of degree exactly $`n`$ and real algebraic numbers of degree exactly $`n`$.

Let $`b\ge2`$ be an integer and $`\mathcal A\subseteq\{0,\ldots,b-1\}`$. Write

```math
 K=\left\{\sum_{i\ge1} a_i b^{-i}:a_i\in\mathcal A\right\}.
```

We suppose there is a positive integer $`c`$ coprime to $`b`$ for which

```math
 \mathcal D=\{d\in\mathbb Z:cd\in\mathcal A-\mathcal A\}
 \quad\text{contains }1\text{ and represents every residue modulo }b.
 \tag{1}
```

In the middle-third set $`b=3`$ and $`\mathcal A=\{0,2\}`$, take $`c=2`$ and $`\mathcal D=\{-1,0,1\}`$.

**Theorem.** Fix $`D\ge2`$ and real numbers

```math
 \Delta_1=0,\qquad 0\le\Delta_k<\frac{2(k-1)}{k}
 \quad(2\le k\le D).
```

For all sufficiently large finite real numbers $`V_1,\ldots,V_D`$, with the threshold depending only on $`D`$ and the differences, there is a set $`E\subset K`$ of positive Hausdorff dimension consisting of transcendental points $`\xi`$ for which, simultaneously for $`1\le k\le D`$,

```math
 e_k^*(\xi)=V_k,\qquad e_k(\xi)=W_k:=V_k+\Delta_k .
 \tag{2}
```

Consequently for $`1\le n\le D`$,

```math
 w_n^*(\xi)=\max_{k\le n} V_k,\qquad w_n(\xi)=\max_{k\le n} W_k .
 \tag{3}
```

In particular, when both lists are nondecreasing, the ordinary exponents have the prescribed differences. In degree two every difference in $`[0,1)`$ occurs on the middle-third set. The theorem does not address the right endpoint.

**Example.** In the middle-third set one can take

```math
 w_1=w_1^*=100,\qquad w_2^*=101,\qquad w_2=203/2.
```

The lower bound for the dimension in this example is $`(\log 2/\log 3)/1224`$.

The construction alternates degrees. A very close approximation by an algebraic number with nearby conjugates makes its minimal polynomial smaller at $`\xi`$ than the quality of the approximation alone would suggest. We implement each algebraic approximation by a finite list of changes to periodic digits. The unused stretches of the expansion give dimension and set the denominator of the next rational prefix. A resultant bound excludes competing polynomials in consecutive ranges of heights.

## 2. Parameters and the algebraic numbers

Set $`u_1=A_1=1/2`$ and $`s_1=0`$. For $`k\ge2`$ put $`d=k\Delta_k/(k-1)`$. Use the following parameters, suppressing the subscript $`k`$ within a row.

| Range | $`u`$ | $`\delta`$ | $`A`$ | $`s`$ |
| --- | --- | --- | --- | --- |
| $`0\le d<1`$ | $`1/2`$ | $`1-d`$ | $`k`$ | $`1-\delta`$ |
| $`1\le d<2`$ | $`(2-d)/(2d)`$ | $`1-d/2`$ | $`k(1+u)`$ | $`2-\delta`$ |

Thus $`0<u_k\le1/2`$ and $`(k-1)s_k=A_k\Delta_k`$ in every degree. Define

```math
 p_k=\frac{u_k}{4D},\qquad R_k=A_k(V_k+1).
```

The first line below is a sufficient hypothesis. The second gives the resulting lower bound for the dimension of the set in (2).

```math
 \begin{aligned}
 \min_i V_i&>\max\left\{2D,\ \max_{1\le k\le D}
       \left(k-1+\frac{D A_k}{p_k}\right)\right\},
 \\ \dim_{\mathrm H} E&\ge\ \frac{\log|\mathcal A|}{\log b}
       \min_{1\le k\le D}\frac{u_k}{2R_k}.
 \end{aligned}
 \tag{4}
```

For the example above $`d=1`$ in degree two. The threshold is $`97`$ and $`R_1=101/2,\ R_2=306`$, giving the claimed bound.

At one stage write $`x`$ for a large positive integer and $`X=b^x`$. The stage starts with a rational $`r=P/Q\in[0,1]`$ in lowest terms. For a fixed positive integer $`M`$ coprime to $`b`$ we will have

```math
 Q=b^t m,\qquad t=u_kx+O(1),\qquad m\mid M .
 \tag{5}
```

In degree one simply take $`\alpha=r`$. In degree $`k\ge2`$ choose once and for all a prime $`\ell\nmid bk`$ and a positive integer $`a`$ with

```math
 k^2\mid a,\qquad a\equiv\ell-1\pmod{\ell^2}.
```

Take a positive multiple $`y`$ of $`\ell(\ell-1)`$ with $`y=\delta_k x+O(1)`$. Put $`Y=b^y`$ and $`Z=(Y^k+a)^{1/k}`$ using the positive root. Since $`Y^k+a\equiv\ell\pmod{\ell^2}`$, Eisenstein gives degree $`k`$. Define $`\alpha=r+f`$ by

```math
 f=\begin{cases}
 c(Z-Y)/X & (0\le d<1),
 \\ c/(X-Z) & (1\le d<2).
 \end{cases}
 \tag{6}
```

The subtraction of $`Y`$ in the first row makes the real correction small even at $`d=0`$. In the second row $`Y=o(X)`$.

**Height and conjugates.** In each case $`\alpha`$ has degree $`k`$. Its primitive minimal polynomial $`F`$ has height and absolute leading coefficient both comparable to $`X^{A_k}`$. All the conjugates are bounded and for every other conjugate $`\alpha'`$,

```math
 |\alpha-\alpha'|\asymp X^{-s_k}.
 \tag{7}
```

Constants may depend on the fixed data, including the bounds in the rounding errors. The claims in degree one follow from (5). In the first row use the integer polynomial

```math
 \big(M X(T-r)+McY\big)^k-(Mc)^k(Y^k+a).
```

Here $`Q\mid MX`$ for large $`x`$. Its leading coefficient is $`(MX)^k`$. At each prime dividing $`b`$ the two terms in $`-MXr+McY`$ have valuations tending to infinity. The constant coefficient therefore has eventually the fixed valuation of $`(Mc)^ka`$. Away from $`b`$ the content divides $`M^k`$. The other conjugates use $`\zeta Z`$ for nontrivial $`k`$-th roots of unity $`\zeta`$ and have distance comparable to $`Y/X`$ from $`\alpha`$.

In the second row use

```math
 \big(X(QT-P)-cQ\big)^k-(Y^k+a)(QT-P)^k .
```

The leading coefficient is $`Q^k(X^k-Y^k-a)\asymp X^{k(1+u_k)}`$. Evaluating at $`P/Q`$ and multiplying by $`Q^k`$ shows that the content divides $`c^k Q^{2k}`$. At any prime dividing $`b`$, the integer $`P`$ is a unit for large $`x`$. The constant coefficient has eventually the fixed valuation of $`a`$, so again the content is bounded. Conjugate distances are comparable to $`Y/X^2`$ by subtracting the two fractions. In both cases the displayed polynomial has the right degree since $`Z`$ can be recovered from $`\alpha`$. Boundedness of the roots makes the height comparable to the absolute leading coefficient.

## 3. Short lists of signed corrections

We give the digit details because the denominators in (5) and the separation of the corrections are both needed.

For integers $`h,l\ge0`$ put $`C_{h,l}=\binom{h/k}{l}a^l`$. These are integers. Indeed the numerator before division by $`k^l l!`$ is

```math
 a^l\prod_{i=0}^{l-1}(h-ik).
```

If a factor vanishes the assertion is immediate. For a prime $`q\nmid k`$ at least $`\lfloor l/q^z\rfloor`$ factors of the product are divisible by $`q^z`$ for each $`z\ge1`$. This accounts for $`l!`$ at $`q`$. At $`q\mid k`$ use $`k^2\mid a`$ and $`v_q(l!)\le l`$.

In the two rows of (6) the expansions are respectively

```math
 \begin{aligned}
 f&=c\sum_{l\ge1} C_{1,l}\,b^{-x+(1-kl)y},
 \\ f&=c\sum_{h,l\ge0} C_{h,l}\,b^{-(h+1)x+(h-kl)y}.
 \end{aligned}
 \tag{8}
```

The first is the binomial expansion. For the second expand $`c/(X-Z)`$ geometrically, then expand each $`Z^h`$. For absolute convergence, the coefficients satisfy $`|C_{h,l}|\le B^{h+l+1}`$ with a fixed $`B`$, for instance by the power series estimate on $`|z|=1/2`$ for $`(1+z)^{h/k}`$ and multiplication by $`a^l`$.

Write a term as $`c C b^{-L(x,y)}`$, with $`L`$ an integral linear form. Its limiting position divided by $`x`$ is

```math
 \beta=\begin{cases}
 1+(kl-1)\delta_k &\text{in the first row},
 \\ 1+h(1-\delta_k)+kl\delta_k &\text{in the second row}.
 \end{cases}
```

In either row $`\beta\ge1`$ and grows at least linearly in the varying indices, up to a fixed additive constant. Keep the nonzero terms with $`\beta<R_k`$. This is a finite list with distinct linear forms. The total discarded part is $`O(X^{-R_k})`$. In fact the rounding of $`y`$ costs at most a fixed exponential in $`h+l+1`$ in the individual bounds. After multiplication by $`X^{R_k}`$ the terms with $`\beta\ge R_k`$ are bounded by a summable series by fixing any sufficiently large lower bound for $`x`$. This also justifies the expansion in the second row. In degree one we use the empty list, with $`f=0`$.

Every integer $`C`$ can be written as a finite sum $`\sum_{i=0}^m d_i b^i`$ with $`d_i\in\mathcal D`$. Choose a representative of its residue and divide the remainder by $`b`$. If $`|C|>1`$ the absolute value strictly decreases since $`|d_i|\le b-1`$. Finish with $`0,1`$ or $`-1`$. The term $`c C b^{-L(x,y)}`$ is thus implemented by changing the digit at each position $`L(x,y)-i`$ by $`c d_i`$, provided we start from an appropriate digit in $`\mathcal A`$.

**A common period.** For each degree use a separate pair of variables $`x_k,y_k`$ for the finite list above. The corresponding linear forms in all these variables are distinct and nonzero, even when two limiting positions $`\beta`$ agree. Choose a positive integer vector on which all forms are positive and pairwise distinct, and with each $`y_k`$ divisible by the required $`\ell(\ell-1)`$. Indeed the positive cone where every form is positive is open and nonempty, as one sees by taking the indicated ratios $`y_k/x_k=\delta_k`$. Avoid the finitely many hyperplanes of equality, take a rational vector, and clear denominators and divisibility conditions by scaling.

Scale the vector further so that the values of the forms are separated from one another and from zero by more than twice the maximum length of the digit strings plus ten. Fix a period $`L_0`$ larger than all of these values plus the same margin. Prescribe the vector's residues modulo $`L_0`$ for each pair, choosing $`L_0`$ divisible by all the $`\ell(\ell-1)`$. Consequently the positions of the different strings are disjoint modulo $`L_0`$ and all avoid residue zero. These requirements allow the bounded rounding errors in $`x,y`$, regardless of the target ratios.

For every change $`c d_i`$ required at a residue, fix a starting digit in $`\mathcal A`$ from which that change stays in $`\mathcal A`$. At the unused residue zero choose a digit $`a_0`$ with $`a_0+c\in\mathcal A`$. Fill any remaining residues arbitrarily from $`\mathcal A`$. This periodic sequence is the background, with denominator dividing $`M=b^{L_0}-1`$. Each new correction will act only on digits that still have their background values.

## 4. Infinite construction and dimension

Take stages $`j=1,2,\ldots`$ of degrees $`k=1,2,\ldots,D,1,2,\ldots`$ cyclically. Write $`k'`$ for the degree after $`k`$. Choose a sufficiently large $`x_1`$, and choose the later parameters with the prescribed residues and

```math
 x_{j+1}=\frac{2R_k}{u_{k'}}x_j+O(1),\qquad
 y_j=\delta_k x_j+O(1)\quad(k\ge2).
 \tag{9}
```

All rounding errors are bounded by the fixed period. We can use any residue for $`x_j`$ in degree one. At stage $`j`$ write $`x=x_j`$ and $`X=b^x`$. Choose positions $`a_j,t_j`$ divisible by $`L_0`$ with

```math
 a_j=R_k x_j-\sqrt{x_j}+O(1),\qquad t_j=2R_k x_j+O(1).
 \tag{10}
```

Start from the background with the single digit at $`t_0=u_1 x_1+O(1)`$, a multiple of $`L_0`$, raised by $`c`$. At each stage let $`r`$ denote the current rational, including its entire periodic tail. Its last change is the increase by $`c`$ at $`t_{j-1}=u_k x_j+O(1)`$. Writing the rational over $`M b^{t_{j-1}}`$, the numerator is congruent to $`cM`$ modulo $`b`$. Hence reduction removes no prime factor of $`b`$ and gives exactly (5).

First implement all the kept terms of (8). Their positions, including their digit strings, lie strictly between $`t_{j-1}`$ and $`a_j`$ for sufficiently large $`x_1`$. Indeed each has position $`\beta x_j+O(1)`$ with $`u_k\le1/2<1\le\beta<R_k`$. Next raise the two digits at $`a_j,t_j`$ by $`c`$. Leave the digit at $`a_j+1`$ unchanged, and choose every digit from $`a_j+2`$ through $`t_j-1`$ freely in $`\mathcal A`$. This completes the stage. The next one acts strictly after $`t_j`$.

Let $`\xi`$ be the limiting point. Denote by $`\alpha_j,F_j`$ the algebraic number and primitive polynomial of this stage. Before the change at $`a_j`$ the rational just constructed differs from $`\alpha_j`$ by $`O(X^{-R_k})`$. The change there contributes $`c b^{-a_j}`$, while all later changes together have absolute value at most $`b^{-a_j-1}`$, by the unchanged next digit. Since $`b^{-a_j}/X^{-R_k}\to\infty`$, we get

```math
 |\xi-\alpha_j|\asymp b^{-a_j}=X^{-R_k+o(1)}.
 \tag{11}
```

The freely chosen positions have lower density at least $`\min_k u_k/(2R_k)`$. Indeed, just before the free positions of stage $`j`$, the preceding free interval alone gives $`t_{j-1}/2+O(\sqrt{t_{j-1}})`$ such positions, and the total number of positions so far is $`R_k x_j+o(x_j)`$. The proportion increases along a free interval and decreases between successive ones.

Choose the free digits independently and uniformly. If $`N(m)`$ is the number of free positions among the first $`m`$ digits, each admissible prefix has mass $`|\mathcal A|^{-N(m)}`$. An interval of length $`b^{-m}`$ meets at most three closed base-$`b`$ cylinders of this order. Hence for each exponent strictly below the bound in (4), the mass of every interval is at most a constant times its length to that exponent. The measure has no atoms, so it gives full mass to transcendental points. Applying the interval estimate to covers of this full-measure set gives (4).

## 5. All heights and all degrees

Fix a transcendental point from the construction. In a stage of degree $`k`$ we have $`R_k>s_k`$, so (7) and (11) give

```math
 \begin{aligned}
 H(F_j)&\asymp X^{A_k},
 \\ |\xi-\alpha_j|&=H(F_j)^{-V_k-1+o(1)},
 \\ |F_j(\xi)|&=X^{A_k-R_k-(k-1)s_k+o(1)}
             =H(F_j)^{-W_k+o(1)} .
 \end{aligned}
 \tag{12}
```

Every degree recurs infinitely often, proving the lower bounds in (2).

For the upper bounds let $`G`$ be a primitive irreducible integer polynomial of degree $`m\le D`$ and large height $`H`$. Choose the stage by

```math
 b^{p_k x_j}\le H\lt b^{p_{k'} x_{j+1}}.
 \tag{13}
```

These intervals partition all sufficiently large heights. By (9) the upper endpoint is comparable to $`X^{R_k/(2D)}`$, while the lower one is $`X^{p_k}`$.

Suppose first that $`G\ne\pm F_j`$. Let $`L_j`$ be the leading coefficient of $`F_j`$. The nonzero integer resultant satisfies

```math
 1\le |\mathop{\mathrm{Res}}(F_j,G)|
  =|L_j|^m \prod_{F_j(\gamma)=0} |G(\gamma)|
  \ll X^{D A_k} H^{k-1}|G(\alpha_j)|.
```

Here all conjugates are bounded. The derivative of $`G`$ between $`\xi`$ and $`\alpha_j`$ is $`O(H)`$. The ratio of the resulting error in replacing $`G(\alpha_j)`$ by $`G(\xi)`$ to the lower bound just obtained is at most

```math
 H^k X^{D A_k-R_k+o(1)}
 \le X^{D A_k-R_k/2+o(1)}=o(1)
```

by (4). Thus

```math
 |G(\xi)|\gg X^{-D A_k}H^{1-k}
       \ge H^{-(k-1+D A_k/p_k)} .
 \tag{14}
```

For any real root $`\gamma`$ of $`G`$ within distance one of $`\xi`$, the mean value theorem gives $`|\xi-\gamma|\gg |G(\xi)|/H`$. By the strict threshold in (4), these polynomials and their real roots cannot increase either exponent in any degree under consideration.

The remaining possibility $`G=\pm F_j`$ requires $`m=k`$. Then (12) gives the upper bounds as well, since every other real root is much farther from $`\xi`$ by (7) and (11). This proves (2).

Finally, to pass from (2) to (3) on the polynomial side, fix $`w>\max_{k\le n} W_k`$. Each primitive irreducible factor $`G`$ of degree at most $`n`$ satisfies $`|G(\xi)|\gg H(G)^{-w}`$, after allowing for a finite set of exceptions, none vanishing at $`\xi`$. For products of total degree at most $`n`$, the height is comparable, with constants depending only on $`n`$, to the product of the heights. For two factors this follows by normalizing their heights to one and minimizing the continuous product height on the compact coefficient spheres. The minimum is positive since there are no zero divisors. Iteration handles all nonconstant factors. Integer content only helps the estimate, so $`|P(\xi)|\gg H(P)^{-w}`$ for every nonzero integer polynomial of degree at most $`n`$. This gives the desired upper bound by taking $`w`$ arbitrarily close to the maximum. The algebraic side follows by the finite union of the exact degrees. This proves the theorem. $`\square`$
