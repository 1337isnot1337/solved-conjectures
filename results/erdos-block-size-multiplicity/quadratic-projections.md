# Joint projections from points to quadratic slopes

This estimate is used in [the dense-subset theorem](quadratic-subsets.md) for [Erdős 734](https://www.erdosproblems.com/734). It allows an arbitrary positive-density mask on the plane. The test functions can depend on the base point.

Fix $`\alpha>0`$ and $`k\ge1`$. In a field $`F`$ of order $`q`$ and odd characteristic $`p`$ take distinct $`a_1,\ldots,a_k\in F`$ and a set $`P\subseteq F^2`$ of density $`\rho\ge\alpha`$. Write $`\mathbb E`$ for uniform averages. Given $`u=(x,b)`$ and $`v=(y,z)`$ with $`d=y-x\ne0`$, put
```math
 r_i(u,v)=(z-b)/d-a_i d.
```
The curve of layer $`i`$ from $`u`$ to $`v`$ has equation $`z=b+r_i d+a_i d^2`$.

**Proposition.** There is a constant $`c>0`$ depending only on $`\alpha,k`$ such that as $`p\to\infty`$, at all but $`o(q^2)`$ base points in the plane we have
```math
 \mathbb E_{v=(y,z)} 1_P(v)1_{y\ne x}
 \left|C+\sum_i f_i(r_i(u,v))\right|^2
 \ge c\left(|C|^2+\sum_i\|f_i\|_2^2\right)-o(1) .                  \qquad (1)
```
This is uniform over complex constants $`|C|\le k`$ and mean-zero functions $`f_i:F\to\mathbb C`$ bounded by one in modulus. Norms use uniform measure. Equivalently, for every fixed positive error, the proportion of points where the inequality can fail with that error tends to zero. This formulation implies (1) by using successively smaller errors.

The main difficulty is interaction among several layers. For two layers a shear turns their two slopes into a difference of points on one parabola. For a fixed layer, the different shears lead to asymptotically orthogonal families of quadratic phases. This permits summing the pair estimates without losing a factor of $`k-1`$.

## The row average

Write $`w(y)=\mathbb E_z1_P(y,z)`$. Fix a nontrivial additive character $`e`$ on $`F`$. Frequencies use $`e(\lambda r)`$, with coefficients given by the inner product $`\langle f,g\rangle=\mathbb E f\overline g`$. Use the corresponding product convention in two variables.

We first record a uniform estimate for any distinct $`\lambda_1,\ldots,\lambda_k`$ in $`F`$.
```math
 \mathbb E_y w(y)\left|\sum_i c_i e(\lambda_i y)\right|^2
 \ge c_0\sum_i|c_i|^2,                                             \qquad (2)
```
where $`c_0=c_0(\alpha,k)>0`$ for sufficiently large $`p`$. For one term this follows from the density. For the induction step, at least an $`\alpha^2/2`$ fraction of increments $`h`$ have $`\mathbb E_y w(y)w(y+h)\ge\alpha^2/2`$, by averaging and using $`w\le1`$. Choose such an increment separating all the phases $`e(\lambda_i h)`$ by a fixed positive distance depending only on $`\alpha,k`$. Indeed each ratio for distinct indices is uniform over the $`p`$-th roots of unity, so a union bound suffices. If $`G`$ is the sum in (2), apply induction to
```math
 G(y+h)-e(\lambda_j h)G(y)
```
with weight $`w(y)w(y+h)`$. The weighted squared norm is at most four times the left side of (2), and at least a positive constant times $`\sum_{i\ne j}|c_i|^2`$. Sum over $`j`$ to prove (2).

Replace $`1_P(v)`$ in (1) by $`w(y)`$. Use variables $`y`$ and $`r=(z-b)/(y-x)`$, including the missing row with these new variables at cost $`O_k(1/q)`$. The resulting expression, up to this error, is
```math
 \rho |C|^2+
 \sum_{\lambda\ne0}\mathbb E_y w(y)
 \left|\sum_i \widehat f_i(\lambda)e(-\lambda a_i(y-x))\right|^2 .
```
At each frequency (2) applies. For any small fixed $`\epsilon>0`$, put into $`E`$ those nonzero $`\lambda`$ for which some $`|\widehat w(\lambda(a_i-a_j))|>\epsilon/k`$ with $`i\ne j`$. Parseval bounds $`|E|`$ in terms of $`\epsilon,k`$. Outside $`E`$, bounding the off-diagonal entries gives a lower bound $`\rho-\epsilon`$ times the sum of squared coefficients. Thus if
```math
 V=\sum_i\|f_i\|_2^2,\qquad L=\sum_i\sum_{\lambda\in E}|\widehat f_i(\lambda)|^2,
```
the row average contributes at least
```math
 \rho |C|^2+c_0 L+(\rho-\epsilon)(V-L)-O_k(1/q).                    \qquad (3)
```

## Removing the row average

Write $`R(y,z)=1_P(y,z)-w(y)`$. For almost all $`u`$, the contribution with weight $`R`$ from any term involving at most one layer in the expansion of (1) is $`o(1)`$, uniformly. Indeed
```math
 \mathbb E_{x,b,r}\left|\mathbb E_d R(x+d,b+rd+a_i d^2)\right|^2\le1/q .
```
For distinct increments the two second coordinates are independent uniform variables as $`b,r`$ vary. Equal increments cost at most $`1/q`$. Cauchy–Schwarz and Markov's inequality now give the claim even with arbitrary bounded multipliers depending on $`u,r`$. Omitting $`d=0`$ costs $`O_k(1/q)`$.

For a pair $`i\ne j`$ put
```math
 h=a_j-a_i,\quad m=(a_i+a_j)/2,\quad
 R_m(y,Z)=R(y,Z+my^2),\quad u_m=(x,b-mx^2),\quad
 \phi_h(t)=(t/h,t^2/(2h)).
```
For $`r=r_i`$ and $`s=r_j`$ one has $`d=(r-s)/h`$ and
```math
 (y,z-my^2)=u_m+\phi_h(r-2mx)-\phi_h(s-2mx).                       \qquad (4)
```
Indeed after subtracting $`my^2`$ the vertical increment is $`d((r+s)/2-2mx)`$. For fixed $`u`$, the map from $`v`$ with $`y\ne x`$ to $`(r,s)`$ is bijective onto the pairs with $`r\ne s`$. We can extend the sum to all pairs with error $`O(1/q)`$, using (4).

Keep the Fourier coefficients of $`R_m`$ with modulus at least $`\eta>0`$, and call the remaining function $`T`$. There are at most $`\eta^{-2}`$ retained terms, each with vertical frequency nonzero. We next bound the contribution of $`T`$ uniformly over the test functions.

For $`U\in F^2`$ let $`K_U(t,l)=T(U+\phi_h(t)-\phi_h(l))`$. By two applications of Cauchy–Schwarz, the fourth power of the absolute average of $`K_U(t,l)f(t)g(l)`$, for arbitrary functions bounded by one, is at most
```math
 B_U=\mathbb E_{t,t',l,l'} K_U(t,l)\overline{K_U(t',l)}
                    \overline{K_U(t,l')}K_U(t',l').
```
The average of $`B_U`$ over $`U`$ is
```math
 \sum_{\xi,\tau}|\widehat T(\xi,\tau)|^4+O_\eta(1/q)
 \le\eta^2+O_\eta(1/q).                                          \qquad (5)
```
To see this, the four arguments of $`T`$ form a parallelogram with uniform origin independent of the increments. Each increment is a difference of two independent uniform parabola points. It is uniform on vectors with nonzero first coordinate conditional on that coordinate being nonzero, since both the sum and difference of the parameters can then be recovered. Its law differs in total variation from uniform by at most $`1/q`$. The two increments are independent. Also $`\|T\|_\infty\le1+\eta^{-1}`$ by Parseval. For uniform increments, Fourier expansion of the parallelogram average gives the sum of fourth powers. The same bound applies to (4) after absorbing the parameter shifts into the test functions, since $`u\mapsto u_m`$ is a bijection.

## The large vertical frequencies

There is $`\gamma=\gamma(\alpha)>0`$ such that every retained coefficient has modulus at most $`\rho-\gamma`$ for sufficiently large $`p`$. For vertical frequency nonzero the coefficient is that of the sheared indicator. After rotating its mean to the real axis, only a fraction at most $`\alpha/2`$ of all plane points can have phase in a sufficiently short fixed arc about one, since the phases are uniformly distributed among rotated $`p`$-th roots. The remaining mass of the indicator loses a fixed fraction in real part.

For each $`i<j`$ and retained $`(\xi,\tau)`$ use the unit function
```math
 \psi(t)=e\left(\xi(t-2mx)/h+\tau(t-2mx)^2/(2h)\right).
```
By (4) the absolute contribution of this term to the sum of the two ordered cross terms is at most
```math
 (\rho-\gamma)\left(
 |\langle f_i,\overline\psi\rangle|^2+
 |\langle f_j,\overline\psi\rangle|^2\right).
```
Here the phase at $`u_m`$ has modulus one, and we used $`2ab\le a^2+b^2`$.

For each fixed layer, gather the functions $`\overline\psi`$ used by every incident pair and the linear characters in $`E`$. Except for boundedly many values of $`x`$ for fixed $`\eta,\epsilon,k`$, these form an asymptotically orthonormal family. To check this, the quadratic and linear coefficients of $`\psi`$ are
```math
 A=\tau/(2h)\ne0,\qquad D=\xi/h-4mAx .
```
Within a pair equality of both coefficients means identical frequencies. Between two different pairs sharing a layer the midpoints $`m`$ differ. If $`A`$ agrees, equality of $`D`$ can hold for only one $`x`$. Distinct linear phases are orthogonal, and the modulus of the mean of a phase with nonzero quadratic coefficient is $`q^{-1/2}`$. The latter follows by squaring and averaging the linear phase obtained by each nonzero difference. The Gram matrix therefore has largest eigenvalue at most $`1+o(1)`$. By Bessel's inequality with this factor, the total retained vertical contribution in absolute value is at most
```math
 (\rho-\gamma)(V-L)+o(1).                                        \qquad (6)
```

Take $`\epsilon\lt\gamma/2`$. Subtracting (6) from (3) leaves a lower bound with positive coefficients on $`|C|^2,L,V-L`$. For any fixed error tolerance, (5) and Markov's inequality make the upper limiting proportion of exceptional base points arbitrarily small by taking $`\eta`$ small, since there are only boundedly many pairs. All other errors vanish for fixed cutoffs. This proves (1).
