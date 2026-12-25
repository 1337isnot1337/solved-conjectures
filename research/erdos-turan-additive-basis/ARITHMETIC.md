# Two density bounds for sums of two elements

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft on [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases), [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No Lean verification or priority claim.

Let $`A`$ be a set of nonnegative integers. Let $`r(n)`$ count ordered representations $`a+b=n`$ with $`a,b\in A`$, allowing repeats. Define the upper Abel density of the omissions by

```math
 \rho=\limsup_{x\uparrow 1}(1-x)\sum_{n\notin A+A}x^n .
```

**Theorem.** If $`\rho\le 0.253`$, then $`\limsup r(n)\ge6`$. If $`\rho\le0.007`$, then $`\limsup r(n)\ge8`$. Upper natural density may replace upper Abel density in both statements, by summation by parts. Section 5 strengthens each conclusion to a uniform positive lower bound for the mean square contributed by the indicated tail.

[Li and Zhang, Theorem 1](https://arxiv.org/abs/2605.30922) obtained six below $`7/32`$ in upper natural density. [Jana Hesse, Theorem 1.1 and Section 6](https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf) obtained thresholds of about 0.247761 and 0.006317 and identified an obstacle to reaching a quarter in her finite analytic relaxations. We use her logarithmic averaging and derivative matrices. The additional constraints keep track of **which two representations have the same sum**. In particular, each ordered pair with unequal entries contributes two prescribed terms to a joint measure. The first bound crosses a quarter. Neither bound settles [Erdős and Turán's unboundedness question, p. 215](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5).

## 1. The finite system

Use the following parameters for the two cases.

| $`D`$ | $`\rho_0`$ | $`a_*`$ | $`\lambda`$ |
|---|---|---|---|
| 4 | 0.253 | 49/20 | 29/5 |
| 6 | 0.007 | 69/20 | 15/2 |

Assume $`\rho\le\rho_0`$ and eventually $`r(n)\le D+1`$. All counts are bounded. Since $`|A\cap[0,X]|^2\le\sum_{n\le2X}r(n)=O(1+X)`$, the odd levels, supported on $`2\cdot A=\{2a:a\in A\}`$, have Abel density zero.

For each $`n>0`$ put a point of mass one at $`v=((a-b)/n)^2`$ for every ordered representation. The resulting measure $`Z_n`$ on $`[0,1]`$ has total mass $`r(n)`$. At zero use the point zero if the representation exists. Write $`z_i(n)=\int v^i\,dZ_n`$.

Take a positive integer $`T`$ tending to infinity. Average in $`y=e^{-u}`$ with $`T\le u\le2T`$ and probability measure $`du/T`$. Denote this average by brackets. In the limits below pass to a common subsequence for all the finitely many bounded moments in use. For the bounded sequences used below put

```math
 {\cal L}(b)=\lim\left\langle 2y\sum_{n\ge0}b(n)e^{-2ny}\right\rangle,
 \qquad U_i={\cal L}(z_i),\quad K_{ij}={\cal L}(z_i z_j),\quad s=U_0 .
```

Thus $`{\cal L}(1)=1`$. On the positive even levels through $`D`$, we have $`(D+2)r-r^2\ge2D`$. Hence

```math
 (D+2)s-K_{00}\ge2D(1-\rho_0). \tag{1}
```

The functional $`R`$ with moments $`R_{ij}=K_{ij}-2U_{i+j}`$ is nonnegative on polynomials nonnegative on the unit square. Indeed, in $`Z_n\otimes Z_n`$ every first pair has both itself and its reverse as second pairs, except at an odd level. They have the same $`v`$. The residual first marginal has moments $`R_{i0}`$ and is bounded above by $`(D-2)U`$ since $`r(n)\le D`$ off a negligible set. All these statements can be read as inequalities on integrals of fixed polynomials, so finite exceptional levels disappear.

## 2. Splitting the angular integral

Use normalized angular measure on the circle, denoted by $`d\sigma`$. Write

```math
 h(\theta)=\left(\frac{1+\cos\theta}{2}\right)^T,
 \qquad
 G_i=\sqrt{2y}\sum_{n\ge0}z_i(n)e^{-ny+in\theta}.
```

The Fourier coefficients of $`h`$ are nonnegative, symmetric, supported on $`[-T,T]`$ and sum to one. Define

```math
 M_{ij}=\lim\left\langle\int h G_i\overline{G_j}\,d\sigma\right\rangle,
 \qquad u_{ij}=K_{ij}-M_{ij}.
```

The latter uses weight $`1-h`$ by Parseval. Both matrices are positive semidefinite. We have $`0\le M_{ij}\le M_{00}\le K_{00}\le D^2`$ by positivity of the Fourier coefficients and $`0\le z_i\le r`$. Consequently $`|u_{ij}|\le D^2`$ as well.

Put $`m(y)=\sqrt{2y}\sum_{a\in A}e^{-2ya}`$ and $`t=(\lim\langle m\rangle)^2`$. Then $`\lim\langle m^2\rangle=s\ge t`$. The kernel $`J=\sqrt{2y}/(1-e^{-y+i\theta})`$ has squared norm tending to one. Outside $`|\theta|\le1/T`$ its squared norm is $`O(yT)`$, and inside this arc $`1-h=O(1/T)`$. Thus $`\int hG_i\overline J\,d\sigma`$ differs by $`o(1)`$ uniformly from $`2y\sum z_i(n)e^{-2ny}`$ by Cauchy–Schwarz. Including $`J`$ in the Gram matrix gives

```math
 M\succeq UU^{\mathsf T}.
```

For $`i=0`$ the latter inner product without the cutoff equals $`m^2`$. Applying Cauchy–Schwarz before scale averaging gives $`M_{00}\ge\lim\langle m^4\rangle`$. Also $`m^2\ge2(1-\rho_0)-o(1)`$ uniformly. Using two independent samples of the scale in the variance identity gives

```math
 \mathop{\rm Var}(m^2)\ge(8(1-\rho_0)-o(1))\mathop{\rm Var}(m).
```

Both choices of $`\lambda`$ lie below this coefficient in the limit. Since $`s^2\ge2a_*s-a_*^2`$, we obtain

```math
 M_{00}-(2a_*+\lambda)s+a_*^2+\lambda t\ge0. \tag{2}
```

## 3. Derivative moments

Let $`p_{ij}(v)`$ be the average over the two signs of

```math
 \left(\frac{1\pm\sqrt v}{2}\right)^i
 \left(\frac{1\mp\sqrt v}{2}\right)^j .
```

This is a polynomial. The code uses its coefficient vector `pm(i,j)`. For $`q=M,u`$, write $`q(P,Q)`$ for the bilinear pairing on monomials given by $`q(v^i,v^j)=q_{ij}`$. Define

```math
 F_i=(2y)^{1/4}\sum_{a\in A}(2ya)^i e^{-ya+ia\theta},
 \qquad D_i=\sqrt{2y}\sum_{a\in A}(2ya)^i e^{-2ya}.
```

The averaged integral of $`F_i F_j\overline{F_k F_l}`$ with angular weight $`h`$ or $`1-h`$ tends respectively to

```math
 (i+j+k+l)!\,q(p_{ij},p_{kl}). \tag{3}
```

Here are details of the factor and the growing cutoff. A term of frequency $`n`$ from the first product contributes the representation sum of $`p_{ij}`$ multiplied by $`(2yn)^{i+j}`$, in addition to the common exponential and normalization. The two signs account for ordering. The conjugate term has frequency $`n'`$ with $`|n'-n|\le T`$. The scale integral of the factor for degrees $`a=i+j,b=k+l,d=a+b`$ is

```math
 \frac{2}{T}\int_{e^{-2T}}^{e^{-T}}
 (2yn)^a(2yn')^b e^{-y(n+n')}\,dy .
```

One may replace $`n'`$ by $`n`$ **in this factor alone** at a total cost $`o(1)`$. Indeed at fixed $`y`$ the change in the polynomial times exponential is bounded by $`C_d yT(1+yn)^d e^{-yn}`$ by differentiation, as $`yT\to0`$. Sum against the bounded representation factors and the Fourier coefficients, whose absolute sum is at most two, and integrate. The same estimate applies to degree zero.

For equal frequencies, writing $`x=2yn`$, the difference from $`d!`$ times the degree-zero integral has total absolute sum $`O_d(1/T)`$ over $`n\ge1`$. Indeed the primitive from zero of $`(x^d-d!)e^{-x}`$ vanishes at infinity and is bounded by $`C_d x e^{-x/2}`$. The endpoint contributions are therefore bounded by a constant times $`y e^{-yn}/T`$ at each endpoint. Frequency zero contributes $`o(1)`$. This proves (3) without any regularity assumption on the sequence of representations.

The identical single-sum integration for $`D_iD_j`$ gives $`\lim\langle D_iD_j\rangle=(i+j)!\,U(p_{ij})`$. Also $`y\partial_y D_i=(i+1/2)D_i-D_{i+1}`$. The $`D_i`$ are uniformly bounded by the counting estimate in Section 1. Averaging the derivative leaves only an endpoint error $`O_i(1/T)`$. Thus with $`b_i=(1/2)_i`$ the rising factorial,

```math
 \left[(i+j)!\,U(p_{ij})-t b_i b_j\right]_{0\le i,j\le7}\succeq0. \tag{4}
```

Finally the full angular average of $`F_i\overline{F_j}`$ is $`D_{i+j}`$. Its part with weight $`h`$ vanishes in the limit by Cauchy–Schwarz, (3) for the full circle and $`\int h\,d\sigma\to0`$.

## 4. Exact rational test

Here is the full list of quadratic forms used to contradict (1). In (3) change the monomial basis to

```math
 L_i(x)=\sum_{k=0}^i
 \frac{(-1)^k(k+1/2)_{i-k}}{k!(i-k)!}x^k .
```

Let $`Y_i`$ be the corresponding linear combination of $`F_k`$. The mean of $`Y_i\overline{Y_j}`$ on the $`1-h`$ side tends to $`w_{ij}\sqrt t`$ with $`w_{ij}={\bf1}_{i=j}(1/2)_i/i!`$. This follows by multiplying the displayed coefficients against $`b_{k+l}`$, or by Laguerre orthogonality for the probability density $`e^{-x}/\sqrt{\pi x}`$.

* `Mpure` and `upure` are Gram matrices of $`Y_iY_j`$ with $`i\le j`$ and $`i+j\le7`$. `Mmix` and `umix` use $`Y_i\overline{Y_j}`$ for all $`i+j\le7`$. The mixed entry for rows $`ij,kl`$ pairs $`il`$ with $`jk`$ in (3). On the $`u`$ side of the mixed test subtract $`tww^{\mathsf T}`$. The mass of $`1-h`$ tends to one, so this is the covariance matrix.
* `major` appends column $`U`$, row $`U^{\mathsf T}`$ and corner 1 to $`M`$ on indices zero through three. `origin` is (4). `excess` and `variance` use (2) and $`s-t\ge0`$.
* `R` and `cap` test the two nonnegative marginal measures from Section 1. `pairs` tests $`R`$ in two variables. Each test integrates a polynomial square times a product of distinct factors from $`v,1-v`$ and, in two variables, $`w,1-w`$. Use every monomial up to the largest total degree for which the weighted square has degree at most seven. Symmetric duplicates can be omitted.

For each matrix $`H`$ a file supplies integer row vectors $`b`$ and a common denominator $`B`$. Add $`\sum_b b H b^{\mathsf T}/B^2`$ to the left side of (1) for every block. This can only increase it. The result is a constant plus a linear combination of the moments. Each remaining variable has absolute value at most $`D^2`$ by Sections 1 and 2. Adding $`D^2`$ times the sum of the absolute residual coefficients to the constant gives the following rational upper bounds, rounded up here.

| $`D`$ | Upper bound | Required by (1) |
|---|---|---|
| 4 | 5.975014 | 5.976 |
| 6 | 11.915472 | 11.916 |

This is a contradiction in each case. The floating-point optimization used to find the vectors does not enter the proof. The standard-library verifier expands the forms over the rationals and checks both strict comparisons before rounding. Run `python3 verify.py` in the directory containing both certificates.

* https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/verify.py
* https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/cap4-n7.json
* https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/cap6-n7.json

## 5. A lower mean without an upper bound on the counts

In fact for each row there is an absolute $`c_D>0`$ such that every $`A`$ with $`\rho\le\rho_0`$ satisfies

```math
 \liminf_{X\to\infty}\frac1X
 \sum_{\substack{n\le X\\ r(n)\ge D+2}}r(n)^2\ge c_D .
```

Here the constants are qualitative. One cannot deduce positive density of the tail from this statement alone.

Suppose there were no uniform positive bound. For arbitrarily large integers $`j`$ we could choose a set with $`\rho\le\rho_0`$ and arbitrarily large $`X\ge j^8`$ such that the displayed sum is at most $`X/j^4`$. Put $`T=\log j`$, rounding down only the exponent of the angular cutoff $`h`$. Average as before on

```math
 j/X\le y\le j^2/X,\qquad \frac{dy}{Ty}.
```

We can insist that the Abel mass of the omissions is at most $`\rho_0+1/j`$ at every one of these scales, since we choose $`X`$ after choosing the set. Truncate the set at $`X/2`$ and use its actual counts and series below. The counts through $`X/2`$ are unchanged and there are no sums above $`X`$. This costs at most $`O(e^{-j})`$ in the omission bound. The total square mass through $`X`$ is $`O(X)`$ before and after truncation, hence the truncated set has $`O(\sqrt X)`$ elements by Cauchy–Schwarz.

In forming moment limits one can now give the empty measure to every sum of odd multiplicity or multiplicity above $`D`$. Indeed the sum of squares on all such exceptional levels is at most

```math
 X/j^4+O_D(\sqrt X).
```

The first term covers the large levels and the second counts the remaining diagonal sums. Multiplying by $`y`$ gives $`o(1)`$ uniformly. This proves negligible Abel mass and negligible contribution to every moment of Sections 1 and 2. More explicitly for angular estimates, dropping exceptional frequencies in any product $`F_iF_j`$ or any $`G_i`$ changes its squared error norm by at most a constant times this last bound, by Parseval and boundedness of $`x^m e^{-x}`$ for fixed $`m`$. The products after dropping these frequencies have bounded norms. Their inner products with either angular weight therefore change by $`o(1)`$. Use the unaltered factors in all Gram matrices and the clipped coefficients only in computing their limits.

The shift estimate for (3) still holds since $`Ty\to0`$, and the endpoint estimate still costs $`O(1/T)`$. To see that the actual $`D_i`$ remain bounded, square the defining sum and bound it by a constant times $`2y\sum_n r(n)e^{-yn}`$, using $`(yn)^{2i}e^{-yn}=O_i(1)`$. The regular levels contribute a bounded amount. For the exceptional ones apply Cauchy–Schwarz with their unweighted square sum above and $`\sum_n e^{-2yn}=O(1/y)`$. This also bounds the derivative integration endpoints. Thus the full system, including (1) and (2), holds in the limit. The same two rational certificates give a contradiction.

## 6. Why higher degrees alone do not give ten

The constraints above admit the following model at $`D=8`$ with no omissions, even if the degree cutoff is removed. This is a model of the moment inequalities. It gives no set of integers.

Let $`\alpha`$ be the arcsine distribution on $`[0,1]`$, with density $`1/(\pi\sqrt{x(1-x)})`$. Take a random integer $`L`$ equal to one with probability $`2/3`$ and four otherwise. Independently draw $`V_j`$ with law $`\alpha`$, independently of one another, and use the random measure $`Z=2\sum_{j=1}^L\delta_{V_j}`$. Take

```math
 U=4\alpha,\qquad M=16\alpha\otimes\alpha,\qquad
 u=8\,{\rm diag}(\alpha),\qquad s=t=4,
```

where the diagonal measure is the law of $`(V_1,V_1)`$. Then $`K=M+u`$ is the expected product measure of $`Z`$ with itself. Positivity and the marginal bounds follow directly, (1) is an equality at zero omissions, and the scalar variance constraints hold with $`m=2`$. The first three factorial moments of $`L`$ are $`2,4,8`$, the same as for a Poisson variable of mean two. Its fourth factorial moment is eight instead of sixteen.

For completeness the analytic constraints also hold. If $`X`$ has law $`\alpha`$, so does $`(2X-1)^2`$ by the double-angle formula. Consequently $`\alpha(p_{ij})=b_i b_j/(i+j)!`$ by the beta integral. This proves (4) with equality.

For the minor part, put $`d=i+j+k+l`$. Multiplying the two sign averages in the beta integral gives

```math
 d!\,u(p_{ij},p_{kl})
 =4(b_{i+k}b_{j+l}+b_{i+l}b_{j+k}).
```

These are the fourth moments of a centered circular complex Gaussian vector with covariance $`2b_{i+j}`$, by the Gaussian moment formula. The covariance is positive semidefinite because $`b_i`$ are the moments of the gamma law of shape one half and rate one. Thus the pure and mixed matrices and the centered mixed covariance are positive semidefinite in every degree.

For the major part take $`z`$ uniform on the complex unit circle and put $`H_i=2b_i(1+z)^i`$. Taking the constant term gives

```math
 \mathbb E H_iH_j\overline{H_kH_l}
 =16b_i b_j b_k b_l\binom{d}{i+j}
 =d!\,M(p_{ij},p_{kl}).
```

This verifies both major Gram tests. The projection test holds with equality since $`M=UU^{\mathsf T}`$. A proof forcing ten must introduce information beyond these constraints.

There is a related check for differences. Restore both orientations of a representation by taking the split $`x=a/n`$ and its reflection. In oriented coordinates the joint measure is

```math
 16\alpha\otimes\alpha+4\,{\rm diag}(\alpha)+4\,{\rm law}(X,1-X).
```

For two such splits $`x=a/n,z=c/n`$ of $`a+b=c+d=n`$ restrict to $`x>z`$. Put $`k=a-c=d-b`$, $`t'=c/k`$ and $`v'=b/k`$. Then $`w=1+t'+v'=n/k`$ and $`(x,z)=((1+t')/w,t'/w)`$. Changing the weight from $`1/n`$ to $`1/k`$ multiplies by $`w`$. The Jacobian is $`w^{-3}`$. Substitution takes the product term to $`\lambda\otimes\lambda`$ and the reflected diagonal to $`{\rm diag}(\lambda)`$, where

```math
 \lambda(dt')=\frac{4\,dt'}{\pi\sqrt{t'(1+t')}} .
```

The ordinary diagonal was excluded. These are exactly the contributions to the second moment measure of a Poisson process with intensity $`\lambda`$, which is also the transformed first moment obtained from positive differences of single pairs. Thus the model's two-point data for the positions at a fixed difference admit integer counts in all bounded relative windows simultaneously.

OpenAI Codex derived the constraints and produced the certificates for [Cinna Davis](https://itsdavis.com/). If citing this calculation, please cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/ARITHMETIC.md and credit Hesse's underlying method.
