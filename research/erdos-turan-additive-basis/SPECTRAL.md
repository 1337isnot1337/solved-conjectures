# A finite spectral estimate for the error on every prefix

OpenAI Codex and Cinna Davis, 25 December 2026. Research supplement for [Erdős 28](https://www.erdosproblems.com/28), [Erdős 66](https://www.erdosproblems.com/66) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

**Theorem.** For $`A_N\subseteq[0,N]\cap\mathbb Z`$ let $`r_N(n)`$ count ordered representations by two members, including repeated summands. Let $`G_N\to\infty`$, $`G_N=o(N/\log^2 N)`$ and suppose the real targets satisfy
```math
 \sum_{n=0}^N |g_N(n)-G_N|=o(NG_N),\qquad
 \max_{0\le n\le N}|g_N(n)|+
 \sum_{n=1}^N|g_N(n)-g_N(n-1)|=O(G_N).
```
Then
```math
 \liminf_{N\to\infty}\frac1{NG_N}
 \sum_{n=0}^N(r_N(n)-g_N(n))^2\ge0.307.
 \tag{1}
```
In particular, every set of nonnegative integers satisfies $`\sum_{n=1}^N(r_A(n)-c\log n)^2\ge(0.307-o(1))cN\log N`$ for each $`c>0`$.

## 1. A family of cutoff bounds

Work along a sequence on which the quotient in (1) is bounded. We use the prefix measure convergence proved in [the Fejér estimate, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/FEJER.md) under precisely these hypotheses. Write $`G=G_N`$, fix $`0<b<1`$, put $`X=bN`$ and $`M=2\sqrt{XG/\pi}`$. For continuous $`f`$ on $`[0,1]`$,
```math
 M^{-1}\sum_{a\in A_N,\ a\le X}f(a/X)\longrightarrow
 \mathbb E f(U),\qquad
 \Pr(U\le x)=\sqrt x\quad(0\le x\le1).
 \tag{2}
```

Take a polynomial $`w`$ with $`|w|\le1`$ on $`[0,1]`$ and $`w(1)=0`$. Extend it by zero to the right and put
```math
 P(\theta)=\sum_{n=0}^Nw(n/X)r_N(n)e^{in\theta}.
```
Use normalized angular measure. The corresponding polynomial with $`g_N`$ in place of $`r_N`$ has $`L^1`$ norm $`O(G\log N)=o(M)`$ by summation by parts, since the supremum and total variation of the weighted target are $`O(G)`$. A bound $`\liminf\|P\|_1/M\ge R>0`$ valid for all $`b`$ thus gives the constant $`4R^2/\pi`$ in (1), by subtraction, Parseval, $`\|\cdot\|_2\ge\|\cdot\|_1`$ and then $`b\uparrow1`$.

We estimate the spectrum of the kernel $`w(x+y)`$ by a finite matrix. We bound the residual directly by projecting the partial sums in an auxiliary parameter.

## 2. A polynomial identity and its projections

Put $`g(v)=-w'(1-v)`$ on $`[0,1]`$, using the polynomial derivative. This auxiliary polynomial is distinct from the targets $`g_N`$. For $`h=1,g`$ put
```math
 F_{h,t}(\theta)=\sum_{a\in A_N,\ a\le tX} h(t-a/X)e^{ia\theta},
 \qquad 0\le t\le1.
```
Then
```math
 P(\theta)=\int_0^1 F_{1,t}(\theta)F_{g,1-t}(\theta)\,dt.
```
Indeed, a pair summing to $`n\le X`$ contributes with weight $`\int_0^{1-n/X}g(v)\,dv=w(n/X)`$.

Use the shifted Legendre polynomials $`p_k(t)=P_k(2t-1)`$, so $`p_k(1-t)=(-1)^k p_k(t)`$ and $`\int_0^1 p_k^2=1/(2k+1)`$. For a positive integer $`d`$, orthogonally project each family in the parameter $`t`$ onto degrees below $`d`$. Define
```math
 H_{h,k}(x)=\int_x^1 p_k(t)h(t-x)\,dt,\qquad
 B_{h,k}(\theta)=\int_0^1 p_k(t)F_{h,t}(\theta)\,dt
 =\sum_{a\in A_N,\ a\le X}H_{h,k}(a/X)e^{ia\theta}.
```
With $`Q_{h,t}`$ the residual in this projection, reflection and orthogonality give
```math
 P=\sum_{k=0}^{d-1}(-1)^k(2k+1)B_{1,k}B_{g,k}
    +\int_0^1 Q_{1,t}Q_{g,1-t}\,dt.
 \tag{3}
```
For $`h=1,g`$ put
```math
 L_h=\mathbb E\left[\int_0^{1-U}h(v)^2\,dv\right]
       -\sum_{k\lt d}(2k+1)\mathbb E[H_{h,k}(U)^2].
```
By Parseval in the angle, orthogonality in $`t`$ and (2),
$`M^{-1}\int_0^1\|Q_{h,t}\|_2^2\,dt\to L_h`$. Thus by Cauchy–Schwarz in both variables, the residual term in (3) has angular $`L^1`$ norm at most $`(\sqrt{L_1 L_g}+o(1))M`$.

## 3. The finite matrix

Set $`D=d+\deg g`$. Use the column $`v(x)=((1-x)^j)_{1\le j\le D}`$. The $`H_{h,k}`$ vanish at 1 and have degree at most $`D`$. Write $`H_{h,k}(x)=a_{h,k}^{\mathsf T}v(x)`$ and form
```math
 K=\mathbb E[v(U)v(U)^{\mathsf T}],\qquad
 W=\sum_{k\lt d}\frac{(-1)^k(2k+1)}2
 \big(a_{1,k}a_{g,k}^{\mathsf T}+a_{g,k}a_{1,k}^{\mathsf T}\big).
```
The eigenvalues $`\lambda_1\ge\cdots\ge\lambda_D`$ of $`KW`$ are real because the characteristic polynomial equals that of $`K^{1/2}WK^{1/2}`$. We claim that the following value works:
```math
 R=\mathop{\mathrm{tr}}(KW)-2\sum_{j=2}^D(\lambda_j)_+ -\sqrt{L_1 L_g}.
 \tag{4}
```

Let $`V`$ be the real matrix with rows $`v(a/X)^{\mathsf T}/\sqrt M`$ for $`a\in A_N`$, $`a\le X`$. By (2), $`V^{\mathsf T}V\to K`$. The nonzero eigenvalues of $`VWV^{\mathsf T}`$, padded by zeros to $`D`$ terms, converge to the listed eigenvalues by taking the symmetric matrix with $`(V^{\mathsf T}V)^{1/2}`$ on both sides of $`W`$. The main term of (3) divided by $`M`$ is the quadratic form of $`VWV^{\mathsf T}`$ on the column $`(e^{ia\theta})`$, without conjugation. Diagonalize by a real orthogonal matrix. Each unit eigenvector gives a polynomial of angular $`L^2`$ norm one. The reverse triangle inequality therefore bounds the lower limit of the main $`L^1`$ norm after division by $`M`$ by
```math
 \lambda_1-\sum_{j=2}^D|\lambda_j|
 =\mathop{\mathrm{tr}}(KW)-2\sum_{j=2}^D(\lambda_j)_+.
```
Including the residual proves (4).

## 4. Exact arithmetic

Take $`d=28`$ and the following Bernstein polynomial on $`[0,1]`$:
```math
 w(x)=\sum_{i=0}^{12} b_i\binom{12}{i}x^i(1-x)^{12-i},\qquad
 (b_0,\ldots,b_{12})=\frac1{100}(100,100,100,100,100,100,100,49,32,51,2,10,0).
```
The Bernstein basis is nonnegative and sums to one. Thus $`0\le w\le1`$ there, and $`w(1)=0`$. These coefficients were selected by numerical exploration. Their verification uses only rational arithmetic.

The [exact verifier](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/check_spectral.py) computes
```math
 \begin{aligned}
 0.5637619700&<\mathop{\mathrm{tr}}(KW)<0.5637619701,
 \\ \sum_{j=2}^{39}(\lambda_j)_+&\le0.0341322,\qquad
 \sqrt{L_1 L_g}\le0.004356243.
 \end{aligned}
```
These give $`R>0.4911413`$ and $`4R^2/\pi>14R^2/11>0.307`$.

For the matrix entries, use $`\mathbb E(1-U)^m=\prod_{j=1}^m 2j/(2j+1)`$ by the beta integral. If $`h(v)=\sum_j h_jv^j`$, expand $`p_k(1-v)=\sum_i(-1)^i\binom{k}{i}\binom{k+i}{i}v^i`$ and integrate each monomial to get
```math
 H_{h,k}(x)=
 \sum_{i=0}^k\sum_j\frac{(-1)^i\binom{k}{i}\binom{k+i}{i}h_j}
 {(i+j+1)\binom{i+j}{i}}\,(1-x)^{i+j+1}.
```
The square root of the residual product is rounded up in units of $`10^{-9}`$ using the integer square root.

For clarity we describe the eigenvalue check. Clear denominators of $`KW`$ and compute the characteristic polynomial over the integers. When bordering a principal submatrix $`A`$ by a column $`u`$, row $`v`$ and final diagonal entry $`a`$, multiply the old polynomial by
```math
 x-a-v(xI-A)^{-1}u=x-a-\sum_{j\ge0} vA^ju\,x^{-j-1}
```
and keep the nonnegative powers. This is the determinant formula by the Schur complement.

Rescale the polynomial to have roots $`10^7\lambda_j`$. For an integer $`t`$, its coefficient sign variations after translating the variable by $`t`$, skipping zeros, give the exact number of roots strictly above $`t`$. Indeed all roots are real, so Descartes' bound is exact. To see this, strip any zero roots and apply the bound at both signs of the variable. The sum of the two variation counts is at most the remaining degree, by counting the degree gaps between consecutive nonzero coefficients. Thus neither bound can be strict.

Bisection therefore gives upward roundings to $`10^{-7}`$ for the positive eigenvalues after the first. The check substitutes these upper bounds in (4), verifies positivity and compares $`14R^2/11`$ with the claimed constant, using $`\pi<22/7`$. No numerical eigenvalue solver is used for this verification.

Please credit the original sources, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/SPECTRAL.md
