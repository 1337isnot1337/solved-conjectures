# Algebraic independence of a pair of rotated or dilated Lambert series

Let $`F(z)=\sum_{n\ge1}\tau(n)z^n`$. If $`(\alpha,m)\ne(\beta,n)`$, where $`\alpha,\beta`$ are roots of unity and $`m,n`$ are positive integers, then $`F(\alpha z^m)`$ and $`F(\beta z^n)`$ are algebraically independent over $`\mathbb C(z)`$. Thus even a polynomial identity involving just two different substitutions cannot transfer rationality from one argument to the other. The theorem concerns functions, and gives no polynomial independence claim for two specified values.

## Two terms at a root of unity

For every root $`\omega`$ of order $`d`$ and positive real $`t\downarrow0`$,
```math
tF(\omega e^{-t})
=\frac{\log(1/t)+\gamma-2\log d}{d}+O_d(\sqrt t).
```
Here $`\gamma`$ denotes Euler's constant. This is the elementary summatory estimate behind the double pole of the additively twisted divisor series. For completeness set $`M=\lfloor\sqrt X\rfloor`$. Splitting the factor pairs at $`M`$ gives
```math
\sum_{k\le X}\tau(k)\omega^k=
2\sum_{i\le M}\sum_{j\le X/i}\omega^{ij}
-\sum_{i,j\le M}\omega^{ij}.
```
For $`d\nmid i`$ each inner geometric sum is $`O_d(1)`$. For multiples of $`d`$ the first inner sum is $`X/i+O(1)`$ and the second is $`M`$. The harmonic-sum estimate therefore gives
```math
\sum_{k\le X}\tau(k)\omega^k
=\frac{X}{d}(\log X+2\gamma-1-2\log d)+O_d(\sqrt X).
```
Partial summation against $`e^{-tX}`$ proves the claimed expansion, since $`\int_0^\infty u e^{-u}\log u\,du=1-\gamma`$.

## Detecting the highest-degree polynomial

Write the two substitutions as $`F_j`$ and their parameters as $`(\alpha_j,m_j)`$. Choose a root of unity $`\xi`$ such that, with $`d_j=\mathrm{ord}(\alpha_j\xi^{m_j})`$, the numbers $`m_1d_1^2`$ and $`m_2d_2^2`$ differ. If the exponents differ, make the phase with the smaller exponent equal to one. If the exponents are equal, make the first phase one; the second is then nontrivial. Multiplying $`\xi`$ by any nonidentity root of sufficiently large prime order $`P`$ multiplies both $`d_j`$ by $`P`$, preserving the inequality. This gives infinitely many permissible roots.

Suppose a polynomial identity exists. Clear rational-function denominators and denote the resulting polynomial by $`A(z,X,Y)`$, with nonzero top homogeneous part $`A_D(z,X,Y)`$ of total degree $`D`$ in $`X,Y`$. Among the permissible roots choose $`\xi`$ so that $`A_D(\xi,X,Y)`$ is a nonzero polynomial. Only finitely many points are excluded by any one nonzero coefficient. At this final root put
```math
v_j=\frac{1}{m_jd_j},\qquad
w_j=v_j(\gamma-\log m_j-2\log d_j).
```
Then $`t F_j(\xi e^{-t})=v_j x+w_j+O(\sqrt t)`$ for $`x=\log(1/t)`$. The vectors $`v,w`$ are independent because the two ratios $`w_j/v_j`$ differ. Multiplying the putative identity by $`t^D`$ gives
```math
A_D(\xi,v_1 x+w_1,v_2 x+w_2)=o(1).
```
The coefficients change by $`O(t)`$ as the argument tends to $`\xi`$. That change contributes $`O(t(1+x)^D)`$, the radial errors contribute $`O(\sqrt t(1+x)^D)`$, and all lower-degree terms tend to zero. A polynomial in $`x`$ tending to zero at positive infinity must vanish identically. But a nonzero homogeneous polynomial in two variables cannot vanish on the line $`xv+w`$ with independent $`v,w`$: after this invertible linear change its restriction is the ordinary polynomial obtained by setting the second coordinate to one. This contradiction proves the assertion.

For three or more functions a nonzero homogeneous polynomial can vanish on such a line. The argument therefore gives pairwise independence only. The [linear relation classification](finite-level.md) applies to the larger families. [Classical background on the Estermann function](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n1-p01-p.pdf)
