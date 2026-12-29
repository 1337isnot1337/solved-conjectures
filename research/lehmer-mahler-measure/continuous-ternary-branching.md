# A local resolvent estimate for the ternary Gaussian

The first row of the tensor lowering operator gives a polynomial
degree bound for the Gaussian's entire local spectral measure,
including its continuous part. This extends the local coefficient
control beyond the
[holomorphic summand](ternary-holomorphic-branching.md).
The classical continuous dual Hahn decomposition supplies the
explicit normalized measure; that decomposition is attributed below.

This is a local Hilbert-space estimate. An automorphic diagonal
period can instead give a distribution on continuous spectral
fibers. Its arithmetic coefficients, finite source and marked
measure remain uncontrolled, so the estimate does not bound the
[ternary central-value quadratic form](anisotropic-ternary-doubling.md#5-the-retained-marked-finite-volume).

## 1. The exact primary and tensor parameters

Use [HB1--HB7](ternary-holomorphic-branching.md#1-primary-curvature-and-modular-casimir-conventions).
Let $`d\ge2`$, $`M=3(d-1)/2`$, $`\epsilon=\pm1/2`$
and $`K=M+\epsilon>1`$. For the curvature-minus-one curve
Laplace parameter $`\lambda\ge0`$, put

```math
 \begin{aligned}
 \delta_0&=
 \begin{cases}
 \lambda/4,&\epsilon=1/2,
 \\ (\lambda+2)/4,&\epsilon=-1/2,
 \end{cases}
 \\ r_{1,2}&=\frac{1-\epsilon}2
                  \mathbin{\pm}\frac12\sqrt{\frac14-\lambda}.
 \end{aligned}
 \tag{CB1}
```

Write $`v_n`$ for the negative primary chain and $`e_n`$
for the positive $`D_M`$ chain, with HB's unitary lowering
convention. On the diagonal weight-$`K`$ subspace set
$`w_n=v_n\otimes e_n`$. Temporarily exclude the terminating
endpoint $`(\epsilon,\lambda)=(1/2,0)`$, treated below.

The nonnegative self-adjoint operator
$`D=L_{\mathrm{diag}}^*L_{\mathrm{diag}}`$ is the weight-$`K`$
modular Laplacian. Direct application of the two lowering
operators gives, on finite basis sums,

```math
 \begin{aligned}
 D w_n&=A_nw_{n+1}+B_nw_n+A_{n-1}w_{n-1},
 \\ A_n&=\sqrt{(n+1)(n+M)(n+r_1)(n+r_2)},
 \\ B_n&=\delta_0+2n^2+n(M-\epsilon).
 \end{aligned}
 \tag{CB2}
```

The basis phases are those of HB4, giving positive off-diagonal
entries and alternating coefficients for the zero-eigenvalue
vector. The self-adjoint realization is the one supplied by the
unitary tensor representation.

## 2. The classical source and normalization

We use Wolter Groenevelt,
[*Wilson function transforms related to Racah coefficients*,
arXiv:math/0501511v1, 28 January 2005](https://arxiv.org/pdf/math/0501511v1).
Section 3.1, printed pages 9--10, gives the normalized continuous
dual Hahn measure and recurrence (3.2)--(3.3). Section 3.2,
printed pages 12--13, gives the tensor parameters, formula (3.5)
and the fixed-weight unitary map in Proposition 3.6. Its last
paragraph addresses complementary series. The strict atom
condition in the explicit measure controls the endpoints here;
no broader summand-index convention from the full representation
decomposition is needed.

The source's positive-series lowest weight is $`2k`$ and its
principal weights are $`2(\epsilon_{\mathrm{source}}+n)`$.
Thus in the principal range the parameter substitution is

```math
 k=\frac M2,\qquad
 \epsilon_{\mathrm{source}}=\frac\epsilon2,\qquad
 p=0,\qquad
 \rho=\frac12\sqrt{\lambda-\frac14}.
 \tag{CB3}
```

A representative $`\epsilon_{\mathrm{source}}`$ outside
$`[0,1)`$ is shifted together with the basis index, as in
the source's Section 2.1. The complementary-series continuation
has the same recurrence and positive measure. At $`\lambda=0`$,
$`\epsilon=-1/2`$, the primary chain is negative discrete,
covered by Section 3.1.

Define

```math
 a=\frac{1-K}2,\qquad
 b=\frac M2+\frac12\sqrt{\frac14-\lambda},\qquad
 c=\frac M2-\frac12\sqrt{\frac14-\lambda}.
 \tag{CB4}
```

Then $`a+b=r_1`$, $`a+c=r_2`$ and $`b+c=M`$.
The orthonormal polynomial recurrence for multiplication by
$`x^2`$ has CB2's off-diagonal entries. Its diagonal entry
plus $`a^2`$ is $`B_n`$, since

```math
 \begin{aligned}
 a^2+ab+ac+bc&=(a+b)(a+c)=\delta_0,
 \\ 2(a+b+c-1/2)&=M-\epsilon.
 \end{aligned}
```

Consequently the spectral coordinate for $`D`$ is

```math
                              \xi=x^2+a^2.
 \tag{CB5}
```

The same shift follows from the Casimir convention: the source
Casimir has value $`x^2+1/4`$ and equals
$`D-K(K-2)/4`$.

## 3. The Gaussian's probability spectral measure

Let $`\nu_\lambda`$ be the spectral probability measure of
the unit vector $`w_0`$ for $`D`$. On $`x>0`$, its
continuous part is the pushforward under CB5 of

```math
 \begin{aligned}
 d\mu_{\mathrm{cont}}(x)
 ={}&
 \frac{\Gamma(a+ix)\Gamma(a-ix)
       \Gamma(b+ix)\Gamma(b-ix)\Gamma(c+ix)\Gamma(c-ix)}
      {2\pi\Gamma(r_1)\Gamma(r_2)\Gamma(M)
       \Gamma(2ix)\Gamma(-2ix)}\,dx.
 \end{aligned}
 \tag{CB6}
```

For $`\lambda>1/4`$, $`b,c`$ are conjugate and the
density is nonnegative. In the complementary range the
parameters are real with positive pair sums, giving the same
positivity. The source polynomials have $`s_0=1`$ and form
an orthonormal basis, so this normalization is the probability
measure of $`w_0`$.

The additional atoms are indexed by
$`0\le j<(K-1)/2`$, with
$`\xi_j=j(K-1-j)`$. Their weights have a finite-product
expression without singular Pochhammer quotients. Put

```math
 m_0=\frac{\Gamma(M-r_1)\Gamma(M-r_2)}
               {\Gamma(M)\Gamma(K-1)}.
```

Then

```math
 m_j=m_0\frac{K-1-2j}{K-1}
       \prod_{h=0}^{j-1}
       \frac{(K-1-h)(h+r_1)(h+r_2)}
            {(h+1)(M-r_1-1-h)(M-r_2-1-h)}.
 \tag{CB7}
```

Empty products are one. The zero atom is precisely HB9's
holomorphic overlap. The other atoms give the weight-$`K`$
vectors in holomorphic modules of lowest weight $`K-2j`$.
The continuous spectrum starts at $`(K-1)^2/4`$.

To obtain CB7 from the generic residue formula, use
$`(a+1)_j/(a)_j=(a+j)/a`$ and convert
$`(-1)^j(2a)_j`$ and both denominator Pochhammers to
falling factorials. Every resulting denominator is nonzero:
for real roots,

```math
                  M-\max(r_1,r_2)-j>M/2-1/4>0,
```

and nonreal roots occur in conjugate pairs. CB7 therefore also
gives the limiting masses when $`a`$ is a negative integer
or half-integer. Direct substitution into an unqualified
simple-pole residue is inappropriate when poles coincide;
the normalized measure is obtained by the parameter limit,
equivalently by CB7.

At $`\epsilon=1/2`$, $`\lambda=0`$, the primary chain
terminates at $`v_0`$ and $`w_0`$ is holomorphic.
Then $`\nu_\lambda`$ is the single unit atom at zero.
The continuous formula is not used with an undefined
$`\Gamma(0)`$.

For a Borel function $`F`$ for which the integral exists,

```math
 \begin{aligned}
 \langle F(D)w_0,w_0\rangle
  ={}&\int_0^\infty F(x^2+a^2)\,d\mu_{\mathrm{cont}}(x)
 \\ &+\sum_{0\le j<(K-1)/2}m_jF\bigl(j(K-1-j)\bigr).
 \end{aligned}
 \tag{CB8}
```

This reuses the classical decomposition in the exact curvature
and weight normalization of the present calculation.

## 4. A bound from the first lowering row

Let $`z=\sum_n z_nw_n`$ be in the form domain of $`D`$.
The first coordinate of $`L_{\mathrm{diag}}z`$ is
$`\sqrt{\delta_0}z_0+\sqrt M z_1`$. Therefore

```math
 \begin{aligned}
 \|z\|^2+\|L_{\mathrm{diag}}z\|^2
 &\ge |z_0|^2+|z_1|^2+
                   |\sqrt{\delta_0}z_0+\sqrt M z_1|^2
 \\ &\ge\left(1+\frac{\delta_0}{M+1}\right)|z_0|^2.
 \end{aligned}
 \tag{CB9}
```

The last inequality is the exact minimum over the complex
variable $`z_1`$, found by completing the square. It first
holds on finite sums and extends to the form domain.
Alternatively, testing the closed lowering operator against
the finite smooth vector $`v_1\otimes e_0`$ identifies
its first coordinate directly.

The variational characterization of the inverse of $`1+D`$
now gives

```math
 \int\frac{d\nu_\lambda(\xi)}{1+\xi}
 =\langle(1+D)^{-1}w_0,w_0\rangle
 \le\frac{M+1}{M+1+\delta_0}.
 \tag{CB10}
```

Indeed its left side is

```math
 \sup_{z\ne0}
 \frac{|\langle z,w_0\rangle|^2}
      {\|z\|^2+\|L_{\mathrm{diag}}z\|^2}.
```

Since $`\delta_0\ge\lambda/4`$ and $`M+1\ge1/4`$,

```math
 (1+\lambda)\int\frac{d\nu_\lambda(\xi)}{1+\xi}
                                         \le4(M+1).
```

It also follows, for $`T\ge0`$, that

```math
 \nu_\lambda([0,T])
       \le\frac{(1+T)(M+1)}{M+1+\delta_0}.
 \tag{CB11}
```

These bounds include every local continuous and discrete channel.
They require no projection onto only the holomorphic summand.
At the terminating endpoint CB10 is immediate from the unit
atom and CB9 reduces to the Hilbert norm bound.

## 5. The remaining arithmetic spectral map

For a genuine vector in the unitary tensor Hilbert space,
CB9 controls its Gaussian coefficient by a diagonal modular
graph norm, with polynomial degree loss. In the spectral model,
weighted Cauchy--Schwarz reads

```math
 \left|\int\psi\,d\nu_\lambda\right|^2
 \le\frac{M+1}{M+1+\delta_0}
                   \int(1+\xi)|\psi(\xi)|^2\,d\nu_\lambda(\xi).
 \tag{CB12}
```

A generalized vector in an individual continuous fiber is
not a Hilbert vector of the tensor product. An automorphic
diagonal period can supply a distribution or an arithmetic
coefficient on that continuous spectral side. The local
decomposition does not identify it with a vector in
$`L^2(\nu_\lambda)`$ of norm one.

For the exact auxiliary observable, the global automorphic
spectral realization, finite source factors and arithmetic
coefficients in FD12 still require control. The
[modular Sobolev bound](auxiliary-sobolev-contraction.md#5-the-exact-source-extension-on-modular-sobolev-spaces)
alone does not supply that identification. No marked curve
norm, volume cancellation or period bound follows from CB10
without this step.

## Written-proof review

The coordinating and five-flow researchers independently read
the complete actual CB1--CB12 proof and passed its mathematics.
Both actually read the specified Groenevelt v1 conventions.
The terminating endpoint, limiting atom formula, complete
spectral measure, variational estimate and distinction between
Hilbert vectors and automorphic distributions were checked.

The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both final mathematical
and navigation reviews passed on the saved files, including the
explicit fixed-weight endpoint convention.
No numerical tests or Lean verification are claimed.
