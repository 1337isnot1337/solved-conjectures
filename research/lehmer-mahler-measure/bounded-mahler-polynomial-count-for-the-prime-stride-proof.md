# Counting the irreducible polynomials of bounded Mahler measure

Fix $`M\ge1`$. For $`d\ge2`$, the number of monic irreducible integer polynomials of degree at most $`d`$ and Mahler measure at most $`M`$ is at most

```math
                  \exp\!\big(C_M d/\ln(2d)\big).
```

The proof works for all monic squarefree polynomials. Each polynomial is determined by an approximation to a rational function and a list of rounded coefficients. All constants in the proof may depend on $`M`$.

## Fold the roots outside a variable circle

Fix the degree $`d`$ and restrict to squarefree polynomials with leading coefficient $`a=1`$. Write $`z_i`$ for the roots of one such polynomial and choose $`0\le L\le(\ln d)/4`$, $`R=e^{L/d}`$. Set $`v_i=z_i/R`$, and $`c_i=v_i`$ for $`|v_i|\le1`$, $`c_i=1/\overline{v_i}`$ otherwise. Let $`r`$ be the number folded. The power sums $`b_k=\sum_i c_i^k`$ are real. With $`D=d(\ln(2d)+L)`$ they satisfy

```math
                     \sum_{k=1}^d |b_k|^2/k\ll_M D.                     \tag{A}
```

Indeed $`|1-c_i\overline{c_j}|\ge |v_i-v_j|/[\max(1,|v_i|)\max(1,|v_j|)]`$. On opposite sides this is equality. On the same side it follows from $`|1-w\bar v|\ge |w-v|`$ in the disk. The discriminant of the original polynomial has absolute value at least one, hence $`\prod_{i<j}|z_i-z_j|\ge a^{-(d-1)}`$. Also $`\prod_i\max(1,|v_i|)\le M/a`$. The unordered product of the folded pair bounds is at least $`R^{-\binom d2} M^{-(d-1)}`$. For $`t=e^{-1/d}`$ use $`|1-tw|^2\ge t|1-w|^2`$ on the closed disk. Expanding the logarithmic kernel gives

```math
    \sum_{k\ge1}t^k|b_k|^2/k
       =-\sum_{i,j}\ln|1-tc_i\overline{c_j}|
       \le d\ln\frac1{1-t}+2(d-1)\ln M
                        +\binom d2(2\ln R-\ln t).
```

For $`k\le d`$ we have $`t^k\ge e^{-1}`$, proving (A).

## A bounded rational function records all exterior roots

Use the power series

```math
  B(z)=\sum_{k\ge1} b_k z^k,\qquad
  U(z)=\sum_{k\ge1} R^{-k}\Big(\sum_i z_i^k\Big)z^k,\qquad
  A(z)=\prod_{|v_i|>1}\frac{1-v_i z}{1-z/\overline{v_i}} .
```

The numerator and denominator of $`A`$ have real coefficients and degree at most $`r`$. It has $`A(0)=1`$, is analytic in the disk and has supremum at most $`M`$ there, since its boundary modulus is the product of the folded exterior moduli. Formal logarithmic differentiation gives

```math
                         U=B-zA'/A.                                      \tag{B}
```

The identity is used at the origin, so the zeros of $`A`$ farther from the origin cause no division in the coefficient comparison below.

At each fixed choice of $`L`$ group the functions so that any two in one class differ by at most $`\epsilon`$ everywhere on the circle of radius $`\rho=e^{-1/d}`$. The same bound then holds inside it. Choose one actual function $`A_0`$ from each class. The precision $`\epsilon>0`$ is fixed below; the construction of the classes follows the trace count.

## Recovering traces within a class

Choose the positive integer $`s=\max(1,\lfloor\kappa_M\ln d\rfloor)`$ with a sufficiently small fixed $`\kappa_M>0`$. For each member of the class put

```math
 F=A_0^s-(A_0-A)^s=A G,\qquad
 G=\sum_{l=0}^{s-1}A_0^{s-1-l}(A_0-A)^l .
```

We have $`F(0)=1`$. In the whole unit disk $`\|F\|_\infty,\|G\|_\infty\le C_M^s`$ by this explicit formula. On the sampled circle,

```math
                     |F-A_0^s|\le\epsilon^s .
```

Using (B), the product $`V=FU=FB-zGA'`$ extends analytically throughout the disk. Put $`\|J\|_{d}^2=\sum_{k=1}^d |[z^k]J|^2/k`$ on series with zero constant term. For any bounded analytic $`T`$, multiplication gives $`\|TJ\|_{d}\le\|T\|_\infty\|J\|_{d}`$. Indeed the unweighted squared prefix sum through $`m`$ is bounded by $`\|T\|_\infty^2`$ times the corresponding prefix for $`J`$, by Parseval applied to the degree-$`m`$ truncation of $`J`$. Sum these inequalities by parts with decreasing weights. In addition, if $`A(z)=\sum a_kz^k`$ then

```math
             \|z A'\|_d^2=\sum_{k\le d}k|a_k|^2\le d M^2 .
```

Combining (A) with these estimates, and increasing a constant $`C_M>1`$ independent of $`s,d,L,\epsilon`$, gives

```math
               \|V\|_d+\|A_0^s V\|_d\le C_M^s\sqrt D .                  \tag{C}
```

Record the nearest integers to the real numbers $`[z^k]A_0^s V`$ divided by $`kR^{-k}/(8M)`$ for $`1\le k\le d`$. For these rounded integers $`h_k`$, (C) implies $`\sum k|h_k|\le\sum k h_k^2\ll_M e^{2L}C_M^{2s}D`$. Indeed at nonzero $`h_k`$ its absolute value is at most twice that of the unrounded number. The number of signed integer sequences with $`\sum k|h_k|\le J`$ is at most $`\exp(O(\sqrt{1+J}))`$. Its exponential bound at parameter $`v`$ is $`e^{vJ}\prod_{k\ge1}(1-e^{-vk})^{-2}`$, whose logarithm is at most $`vJ+2\sum_{l\ge1}1/(vl^2)`$. Take $`v=(1+J)^{-1/2}`$. The logarithm of the number of descriptions within this class is therefore $`O_M(e^L C_M^s\sqrt D)`$.

## Newton’s identities separate the polynomials

Suppose two polynomials give the same class and the same integers. Use subscripts $`1,2`$ for their functions. If their original power sums first differ at $`k\le d`$, Newton's identities at the common leading coefficient $`a`$ give a difference of magnitude at least $`k/a\ge k/M`$. All preceding monic-normalized coefficients agree, and each $`k`$th coefficient is an integer divided by $`a`$. Because the two factors $`F_i`$ have constant one and all earlier trace differences vanish, it follows that

```math
        |[z^k] F_1 F_2(U_1-U_2)|\ge k R^{-k}/M .                         \tag{D}
```

The difference on the left before coefficient extraction is exactly $`F_2 V_1-F_1 V_2`$. Replacing it by the recorded series $`A_0^s(V_1-V_2)`$ leaves $`(F_2-A_0^s)V_1-(F_1-A_0^s)V_2`$. For each coefficient through $`k`$ one may truncate $`V_i`$ through $`k`$. Its circle $`L^2`$ norm is at most $`\sqrt k\,\|V_i\|_d`$ by Parseval. On the circle of radius $`e^{-1/d}`$ the remaining factors have supremum at most $`\epsilon^s`$ and the coefficient-extraction cost is at most $`e`$. Thus the error is $`O((\epsilon C_M)^s\sqrt{kD})`$.

Choose $`\kappa_M`$ so that $`C_M^s\le O_M(d^{1/16})`$, and then choose the fixed grid precision $`\epsilon(M)`$ so small that $`(\epsilon C_M)^s\le O_M(d^{-4})`$. These choices are compatible since (C) is independent of the grid precision. Use any $`0\le L\le(\ln d)/8`$. The error in (D) is less than $`k R^{-k}/(2M)`$ for large $`d`$, since $`R^{-k}\ge d^{-1/8}`$. The shared rounding bounds the remaining coefficient by $`k R^{-k}/(8M)`$. This contradicts (D). Newton's identities determine the whole polynomial from these power sums and $`a`$, proving injectivity.

The logarithm of the number of descriptions within one class is thus $`O_M(d^{11/16}\sqrt{\ln(2d)})`$, uniformly in the indicated choices of $`L`$.

## Sample one group of factors on a circle

Let $`G(z)`$ be the product for a group of $`r`$ exterior roots, and assume $`\prod |v|\le M`$. Write $`\xi=1/v`$ for the zero of a factor, $`\theta_\xi=\arg\xi`$ and $`w_\xi=1-\rho|\xi|`$. Fix $`0\lt h\le1`$ such that $`w_\xi\ge c h`$ for every factor, with $`c>0`$ absolute. Take $`J=\lceil 2\pi/h\rceil`$ equal angular intervals with length $`\ell=2\pi/J`$. For $`0\lt\eta\le1`$, the products can be classified so that same-class functions differ everywhere on $`|z|=\rho`$ by at most $`\eta`$. When $`r\ge1`$, the logarithm of the number of classes is at most

```math
       C_M \frac r\eta\left(\ln\left(2+\frac{J\eta}{r}\right)
                                   +\ln(2+1/\eta)\right).              \tag{2}
```

For $`r=0`$ the product is one. To see the angular resolution needed when $`r\ge1`$, the factor divided by $`|v|`$ is a Blaschke factor times a complex number of modulus one. Its modulus is at most one in the disk. Its angular derivative on the sampled circle has modulus

```math
  \frac{\rho(1-|\xi|^2)}{|1-\rho|\xi|e^{i(\theta-\theta_\xi)}|^2}
       \ll \frac{w_\xi}{w_\xi^2+\mathrm{dist}(\theta,\theta_\xi)^2},
```

where the distance is the shorter angular distance. Indeed the numerator is at most $`2w_\xi`$. For $`0\le b\le1`$ and $`|t|\le\pi`$, the squared modulus $`|1-be^{it}|^2=(1-b)^2+2b(1-\cos t)`$ is bounded below by an absolute constant times $`(1-b)^2+t^2`$. This follows from $`1-\cos t\gg t^2`$ for $`b\ge1/2`$, and from $`1-b\ge1/2`$ otherwise.

On each interval $`I`$ the displayed kernel has supremum at most a constant times its infimum, because its width $`w_\xi`$ is at least $`c h`$ and the distance varies by at most $`h`$. Its integral on the full circle is bounded absolutely. The product rule, with the other normalized factors bounded by one, therefore gives

```math
  W_I=\ell\sup_{\theta\in I}|\partial_\theta G(\rho e^{i\theta})|,
             \qquad \sum_I W_I\ll_M r.                                \tag{3}
```

Record $`b_I=\lfloor 16W_I/\eta\rfloor`$ for each interval. Sample that interval at the left endpoints of $`1+b_I`$ equal subintervals. Every point is within $`\eta/16`$ in function value of its preceding site. The number $`B=\sum_I b_I`$ of additional sites is at most $`C_M r/\eta`$. The number of such site profiles is at most $`\binom{J+\lfloor C_Mr/\eta\rfloor}{\lfloor C_Mr/\eta\rfloor}`$.

Round the initial sampled value on a square grid of mesh $`\eta/32`$. At each successive site keep the stored value until its distance from the sampled value exceeds $`\eta/4`$. At that site record a new rounded value. Each update uses at least $`\eta/4-\eta/16`$ of variation since the previous recorded site. By (3) the total number of updates is at most $`U=\lfloor C'_M r/\eta\rfloor`$. Their positions among $`J+B`$ sites have at most $`\binom{J+B+U}{U}`$ possible records. Each new rounded value, including the initial one, has $`O_M((1+1/\eta)^2)`$ possibilities. At all angles the error from the last stored value is at most $`\eta/4+\eta/16`$. A common record gives distance less than $`\eta`$ between the functions, including on the final subinterval before the circle closes. The binomial estimates and the recorded values give (2).

## Choose the folding radius and the groups together

Take $`T=\lfloor(\ln d)/16\rfloor`$ and work with $`d`$ large enough that $`T\ge2`$. Choose $`L`$ uniformly from the integers $`T,\ldots,2T-1`$. For each folded root write $`\Delta=d\ln|\alpha|-L>0`$. Use one group for $`\Delta>T`$, called the far group below. Put $`m=\lfloor\log_2 T\rfloor`$, $`t_i=2^{-i}T`$ and group the remaining roots by $`\Delta`$.

- For $`0\le i\lt m`$, take $`t_i/2\lt\Delta\le t_i`$.
- For $`i=m`$, take $`0\lt\Delta\le t_m`$. Here $`1\le t_m\lt2`$.

All the angular samples use the same radius $`\rho`$. In a group with index $`i`$, use $`h_i=t_i/d`$ and $`J_i=\lceil2\pi/h_i\rceil`$. For a nonterminal group, $`|\xi|=e^{-\Delta/d}`$ gives $`w_\xi\ge1-e^{-t_i/(2d)}\gg h_i`$. For the terminal group, $`w_\xi\ge1-e^{-1/d}\gg t_m/d`$, even if $`\Delta`$ is arbitrarily small. The far group can take $`h=T/d`$, since $`w_\xi\ge1-e^{-T/d}`$.

The number of roots that can be folded for any of these choices of $`L`$ is at most $`d\ln M/T`$, by $`\sum_\alpha\ln^+|\alpha|\le\ln M`$. For each such root, group $`i`$ allows at most $`t_i+1`$ integer values of $`L`$, including in the terminal group. Consequently, writing $`r_i`$ for its population and $`D=d/T`$, we have

```math
            \mathbb E_L r_i\ll_M 2^{-i}D,\qquad
            J_i\ll 2^i D.                                               \tag{4}
```

The far group has at most $`D\ln M`$ roots at every $`L`$ and has $`O(D)`$ base intervals.

Take $`\eta_i=\eta_*/(i+1)^2`$ for index $`i`$, and $`\eta_*`$ for the far group, where $`\eta_*>0`$ is fixed so that $`M^2(1+\sum_{i\ge0}(i+1)^{-2})\eta_*\le\epsilon(M)`$. If two polynomials agree on all group records then their full products differ by at most $`\epsilon(M)`$ on the sampled circle. Indeed, telescope the difference of the products. In each summand the partial product from each polynomial is bounded by the product of its exterior moduli, at most $`M`$.

For a fixed $`J`$ the function $`x\mapsto x\ln(2+J/x)`$, extended at zero by zero, is increasing and concave. Apply Jensen's inequality to (2) with $`x=r_i/\eta_i`$. From (4), the expected logarithmic cost of group $`i`$ is at most

```math
                 C_{M,\eta_*} D\,2^{-i}(i+1)^3.                        \tag{5}
```

For example, insert $`x_*=C_{M,\eta_*}2^{-i}D(i+1)^2`$ as an upper bound for the expected $`x`$. Then $`\ln(2+J_i/x_*)\ll_M i+1`$, and $`\ln(2+1/\eta_i)\ll_{\eta_*}1+\ln(i+1)`$. The far group costs $`O_{M,\eta_*}(D)`$ by (2) and monotonicity. Summing (5) shows that for each polynomial some choice of $`L`$ has total logarithmic class bound $`O_M(D)`$.

Record this choice and the sizes of the groups. Their logarithmic cost is $`O((1+\ln T)\ln(d+1))`$. For any fixed choice and size vector kept by the preceding bound, the product of the class counts is at most $`\exp(O_M(D))`$. Summing over choice and size records preserves this estimate. The trace descriptions inside each class add $`O_M(d^{11/16}\sqrt{\ln(2d)})`$ to the logarithm. This gives the asserted count at fixed degree. Summing over degrees through $`d`$ adds only $`O(\ln(2d))`$ to its logarithm.
