# A Gaussian determinant bound for products of homogeneous polynomials

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

Let $`T_i`$ be unit symmetric tensors of orders $`k_i\ge1`$ on the same finite-dimensional complex Hilbert space. Write $`\rho_i`$ for the one-slot density of $`T_i`$ and

```math
 Q_i(z)=\frac{\langle T_i,z^{\otimes k_i}\rangle}{\sqrt{k_i!}},
 \qquad R=\mathbb E_I\prod_i |Q_i(z)|^2 ,
```

where $`\mathbb E_V`$ denotes expectation for a centered circular complex Gaussian of covariance $`V`$. The polynomials need not factor into linear forms. For $`t\ge0`$ put

```math
 f(t)=\begin{cases}e^t,&0\le t\le1,\\ et,&t\ge1,\end{cases}
 \qquad Z(C)=\mathbb E_I f(z^*Cz).
```

For $`m>0`$ set

```math
 d(m)=m e^{-1/m}-\int_{1/m}^\infty \frac{e^{-s}}s\,ds,
 \qquad d(0)=0 .
```

**Proposition.** Take positive semidefinite matrices $`C_i`$ satisfying

```math
 \frac{e C_i}{Z(C_i)}\preceq k_i \rho_i,\qquad
 S=\sum_i C_i\prec I .
 \tag{1}
```

In particular $`C_i\preceq (k_i/e)\rho_i`$ suffices for the first condition. For $`V=(I-S)^{-1}`$ and $`m_i=\operatorname{tr}(V C_i)`$,

```math
 \begin{aligned}
 \log R
 &\ge -\log\det(I-S)-\sum_i \log Z(C_i)-\sum_i d(m_i)\\
 &\ge \sum_i\log\det(I-C_i)-\log\det(I-S)-\sum_i d(m_i)\\
 &\ge\sum_{i\lt j}\operatorname{tr}(C_iC_j)-\sum_i d(m_i).
 \end{aligned}
 \tag{2}
```

The penalty satisfies $`0\le d(m)\le m^2 e^{-1/m}`$ for $`m>0`$. In particular it is smaller than every positive power of $`m`$ near zero. The cap at one is applied to a quadratic form and needs no factorization of the underlying polynomial. It was motivated by the one-variable replacement in [Teng Zhang's proof of Chollet's conjecture](https://arxiv.org/pdf/2612.07595v1).

## Replacing the polynomials

For $`0\preceq B\preceq k_i\rho_i`$ with $`\operatorname{tr}B\le1`$, replace $`|Q_i|^2`$ by $`1-\operatorname{tr}B+z^*Bz`$. This decreases the integral weakly against any squared modulus of a holomorphic polynomial. Indeed, for multiplication $`M_Q`$ in the standard complex Gaussian polynomial space, the product rule gives

```math
 M_Q^*M_Q
 =\sum_{\alpha}\frac1{\alpha!}M_{\partial^\alpha Q}M_{\partial^\alpha Q}^* .
```

For $`Q=Q_i`$ the derivatives of order $`k_i`$ contribute the identity. Those of order $`k_i-1`$ contribute the quadratic form with matrix $`k_i\rho_i`$ on the conjugated gradient of the test polynomial $`P`$. Explicitly, for $`(\rho_i)_{ab}=\sum_J (T_i)_{aJ}\overline{(T_i)_{bJ}}`$ the term is

```math
 k_i\sum_{a,b}(\rho_i)_{ab}\,\mathbb E_I[(\partial_aP)\overline{\partial_bP}].
```

This follows by summing ordered derivatives with denominator $`(k_i-1)!`$, since the coefficient of the remaining linear form is $`\sqrt{k_i!}`$ times the conjugate tensor entry. All other terms are positive semidefinite. Reducing $`k_i\rho_i`$ to $`B`$ and commuting derivatives back across multiplication gives the claimed affine replacement. It is a sum of squared moduli of constants and linear forms, so the first step works successively over all sites.

Now choose $`B_i=e C_i/Z(C_i)`$. This has trace at most one because $`f(t)\ge et`$. We can make the further replacement

```math
 1-\operatorname{tr}B_i+z^*B_i z
 \quad\longrightarrow\quad
 f(z^* C_i z)/Z(C_i)
 \tag{3}
```

at all sites. To see this, use an eigenbasis of $`C_i`$ and average the product of all remaining factors over the coordinate phases. It is then nondecreasing in each squared radius. Indeed the logarithm of an affine symbol is plurisubharmonic as the log of a sum of squared moduli. The map $`s\mapsto\log f(e^s)`$ is convex and nondecreasing, so this reasoning also applies to symbols already replaced in (3), by composition with $`\log(z^* C z)`$ and continuity at zero. Products therefore have nondecreasing circular averages separately in each coordinate.

The old minus the new symbol has mean zero and is also nondecreasing in these radii, since $`f'(t)\le e`$. Two functions increasing separately in independent variables have nonnegative covariance. This follows by conditioning one coordinate at a time and using the identity with two independent copies in one dimension. Applied to the independent squared radii, this proves (3).

## Cost of the cap

Write $`\Delta(t)=t-\log f(t)`$. This is nonnegative and convex, vanishing up to one. Under covariance $`V`$ the random variable $`z^*C_i z`$ is a sum of independent unit exponentials with coefficients the eigenvalues of $`V^{1/2} C_i V^{1/2}`$. These coefficients sum to $`m_i`$, so Jensen gives

```math
 \mathbb E_V\Delta(z^*C_i z)
 \le \mathbb E\Delta(m_i Y)=d(m_i)
```

for a mean-one exponential $`Y`$. The equality follows by integration by parts. When $`t\ge1`$ we have $`t-1-\log t\le (t-1)^2/2`$ by differentiation, giving the stated upper bound after integrating the exponential tail.

Change measure in the replaced integral to covariance $`V`$ and apply Jensen's inequality for the logarithm. The sum of the linear terms $`m_i`$ equals $`\operatorname{tr}(V-I)`$, so it cancels the trace term in the Gaussian relative entropy $`\operatorname{tr}(V-I)-\log\det V`$. This proves the first line of (2). Since $`f(t)\le e^t`$ and each $`C_i\prec I`$, the Gaussian moment formula gives $`Z(C_i)\le\det(I-C_i)^{-1}`$. Finally expand the logarithmic determinants in their power series. At each integer $`p\ge2`$,

```math
 \operatorname{tr}(S^p)
 =\sum_i\operatorname{tr}(C_i S^{p-1})
 \ge \sum_i\operatorname{tr}(C_i^p).
```

For each summand use an eigenbasis of $`C_i`$ and scalar Jensen for $`x^{p-1}`$ on the spectral distribution of $`S`$ at each eigenvector, then $`S\succeq C_i`$. The first-order terms cancel, and the second-order difference gives the pair sum in (2). This proves the proposition.

The determinant estimate controls weak interactions. It still requires a comparison with the block permanent when some sites have substantial correlations or very small positive density eigenvalues.
