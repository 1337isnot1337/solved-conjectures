# The sharp Lyzzaik–Styer inequalities at every degree and index

[Goodman project](README.md) · [Source record](audit.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1516) · [Rational checks](check_energy.py)

**Written proof, 12 December 2026, corrected 18 December.**
[Author review and correction](all-degrees-audit.md#correction-of-18-december-2026).
The [Lean proof](README.md#lean-verification) verifies the theorem and sharpness.

## Theorem

Let $`P\ge1`$ be an integer, let $`f`$ be analytic and univalent on the
open unit disk and let $`Q`$ be a polynomial of degree at most $`P`$.
Write $`Q(f(z))=\sum_{n\ge0}b_n z^n`$. Then for **every** integer $`n>P`$,

```math
 |b_n|\le \sum_{k=1}^P
 \frac{2k(n+P)!}{(P+k)!(P-k)!(n-P-1)!(n^2-k^2)}\,|b_k|.
\tag{1}
```

Every weight is sharp. This gives the polynomial-composition statement
and hence the equivalent determinant inequalities of
[Lyzzaik and Styer, Theorem 2 (1978)](https://doi.org/10.1090/S0002-9939-1978-0460619-7).
See also [Grinshpan, Theorems 1 and 2 (1997)](https://www.mathnet.ru/eng/aa788).
The hypothesis on the composition is essential to the scope of this proof.
[Goodman's general question (1948), section 3](https://doi.org/10.1090/S0002-9947-1948-0023910-X)
for all analytic functions of valence at most $`P`$ remains open here.

### The several-variable coefficient conjecture

For clarity, this also resolves the explicit conjecture of
[Grinshpan, Section 5, Theorem 2(a)](https://www.mathnet.ru/eng/aa788).
For every $`r,k\ge1`$, $`n\ge r+k`$ and normalized univalent $`f`$,
the Koebe function maximizes the modulus of the coefficient of

```math
 z_r^n \prod_{\nu=1}^{r-1} z_\nu^{k+\nu}
 \qquad\text{in}\qquad
 \prod_{\nu=1}^r f(z_\nu)^k
 \prod_{1\le u\lt v\le r}\big(f(z_u)-f(z_v)\big).
```

Indeed take $`P=k+r-1`$. By the Vandermonde identity the coefficient
is, up to sign, the determinant formed from the columns
$`f^k,\ldots,f^P`$ and the coefficient rows $`n,k+1,\ldots,P`$.
The matrix with rows $`k,\ldots,P`$ instead has determinant one.
Replacing its first row by row $`n`$ therefore gives the multiplier
of $`b_k`$ for a composition whose only nonzero initial coefficient
is $`b_k`$. Such compositions are exactly scalar multiples of
$`(T_P(g^k))(f)`$ up to an additive constant. The proof of (1)
establishes the stated extremum, with the weight there as its value.


### Approach

We use the first-column reduction and a logarithmic generating function
from [the earlier work on this problem](https://github.com/1337isnot1337/solved-conjectures/issues/1516#issuecomment-7651109313).
The logarithm satisfies a linear differential equation along a Loewner
chain. We keep the phase and magnitude of the inverse coefficients in
its source term. Their loss from equality controls the mismatch between
the instantaneous driving direction and the second Taylor coefficient.

We obtain two estimates. A weighted sum of squared coefficients works
at every order. It handles products of logarithmic coefficients. To
estimate a single coefficient we remove one factor of $`f/z`$. This
introduces terms of the wrong sign in the energy calculation. We bound
them using Robertson's inequality for the square root of $`f/z`$ and
the area theorem for its reciprocal.
This gives a range that overlaps the [large-index estimate](linear.md).
The proof uses the [quadratic](quadratic.md) and [cubic](cubic.md)
theorems. It does not require an asymptotic threshold on the degree.

## 1. The quantity to be estimated

An affine change absorbed into $`Q`$ lets us take $`f(0)=0`$ and
$`f'(0)=1`$. Write $`g=f^{-1}`$ locally at zero, $`H(v)=-g(-v)`$,
$`U=f/z`$, and $`K=z/(1-z)^2`$. Write a superscript $`K`$ for evaluation at
Koebe. Use $`A\preceq B`$ to mean that every coefficient of $`A`$ has
modulus at most the corresponding nonnegative coefficient of $`B`$.

Denote Taylor truncation by $`T_P`$. Set

```math
 R_{P,k}=(-1)^{P-k+1}\big(z^k-(T_P(g^k))(f(z))\big),
 \qquad 1\le k\le P .
```

These remainders vanish through degree $`P`$. The coefficient of $`b_k`$
in $`b_n`$ for $`n>P`$ is, up to sign, $`[z^n]R_{P,k}`$, since composing
the given series with $`g`$ and truncating recovers $`Q`$.
At Koebe, $`[z^n]R^K_{P,k}`$ equals the positive weight in (1).
Indeed Lagrange inversion gives
$`[v^j](H^K)^k=(k/j)\binom{2j}{j-k}`$, and
$`[z^n]K^j=\binom{n+j-1}{2j-1}`$. Their product is the sum of
the weights in (1) for degrees $`j`$ and $`j-1`$, taking the latter
as zero at $`j=k`$. The alternating sum telescopes.
The first $`P`$ coefficients may be prescribed freely at Koebe by
triangular inversion, which proves sharpness once the bounds hold.

We use the [first-column reduction](https://github.com/1337isnot1337/solved-conjectures/blob/86f2dc9d568143fb8cb2a0231fbe38b17578133e/research/goodman-multivalent/first-column.md).
For $`k\ge2`$, $`l=P-k+1`$, expanding $`g^k=g\,g^{k-1}`$ under the
truncation gives

```math
 R_{P,k}=z^{k-1} R_{l,1}+\sum_{j=1}^l ([v^j]H)\,f^j R_{P-j,k-1}.
```

By [de Branges](https://doi.org/10.1007/BF02392821) we have
$`f\preceq K`$, and [the inverse estimate](inverse.md) gives
$`H\preceq H^K`$. Induction on $`k`$ reduces (1) to
$`R_{P,1}\preceq R^K_{P,1}`$ at all degrees.

Introduce $`u`$ as a formal variable and put

```math
 G=\frac{1+H(uf)/z}{1+u},\qquad C_p=\binom{2p}{p},\qquad
 N_p(z)=\frac{p}{C_p}[u^p]\log G,\qquad p\ge1.
\tag{2}
```

Then $`[u^P]G=R_{P,1}/z`$ for $`P\ge1`$, and $`N_p`$ has order at
least $`p`$ in $`z`$. We will majorize the products arising from
exponentiating the logarithm.

## 2. The evolution and its source

Use the [radial representation and slit approximation](inverse.md).
For $`-\infty<t\le0`$, write $`s=e^t`$, and take as $`f=f_t`$ the
normalized function generated by the part of the driver on $`(0,s)`$,
rescaled to $`(0,1)`$. Thus $`f_0`$ is the target function. With
$`D=z\partial_z`$, a dot denoting differentiation in $`t`$, and
$`\lambda=\lambda_s`$ of modulus one, we have almost everywhere

```math
 \dot f=f-P_\lambda D f,\qquad
 P_\lambda(z)=\frac{1-\lambda z}{1+\lambda z}.
\tag{3}
```

Indeed in the notation of the radial representation
$`f_t(w_s(z))=s f_0(z)`$. Differentiation gives (3). All functions
$`f_t`$ are normalized univalent. Only finitely many Taylor
coefficients occur in any calculation below. They are bounded
uniformly by Bieberbach and locally absolutely continuous in time.

Allow all the expressions in (2) to depend on $`t`$ through $`f_t`$.
Differentiating the inverse identity gives
$`\dot H=H(1+\lambda H)/(1-\lambda H)-v\partial_v H`$.
Consequently for $`y=H(uf)`$ we have
$`(\partial_t+P_\lambda D)y=y(1+\lambda y)/(1-\lambda y)`$.
Applying the same operator to $`\log G`$ gives
$`2\lambda y/((1-\lambda y)(1+\lambda z))`$. Hence

```math
 (\partial_t+P_\lambda D)N_p=
 \frac{p B f^p}{1+\lambda z},
 \qquad B=\frac{2}{C_p}\sum_{k=1}^p\lambda^k[v^p]H^k .
\tag{4}
```

At Koebe with constant driver one, the sum is
$`[v^p]H^K/(1-H^K)=C_p/2`$ since $`H^K=v(1+H^K)^2`$.
In general $`|B|\le1`$ by the inverse estimate. At Koebe, (4) gives

```math
 H_{p,j}:=[z^{p+j}]N_p^K
 =\frac{p}{p+j}\binom{2p+j}{j}
 =\prod_{\substack{1\le i\le 2p\\i\ne p}}\frac{j+i}{i}.
\tag{5}
```

### A quantitative bound for the source

For $`p\ge2`$ put $`A=[z^2]f/2`$. The source obeys the following inequality.

```math
 1-|B|^2\ \ge\ \gamma |\lambda-A|^2,\qquad
 \gamma=\frac{p}{3(2p-1)} .
\tag{6}
```

Use $`J=1-v/H`$. The [reciprocal estimate in Section 1](linear.md)
gives $`J\preceq J^K`$ and $`[v]J=2A`$. For each summand in (4)
expand $`H^k=v H^{k-1}+JH^k`$. In the sum, for each
$`1\le k\lt p`$, the linear term of $`J`$ at index $`k`$ and the
first term at index $`k+1`$ give together

```math
 \lambda^k (2A+\lambda)[v^{p-1}]H^k .
```

The remaining summands are bounded in modulus by the corresponding
Koebe coefficients. Relative to their Koebe masses, the displayed
groups have modulus at most $`|2A+\lambda|/3`$. The total fraction of
the mass in these groups is $`3C_{p-1}/C_p`$. By convexity of the
squared modulus,

```math
 1-|B|^2\ge \frac{3 C_{p-1}}{C_p}
 \left(1-\frac{|2A+\lambda|^2}{9}\right)
 \ge \frac{2 C_{p-1}}{3 C_p}|\lambda-A|^2.
```

Here $`9-|2A+\lambda|^2=2|\lambda-A|^2+6(1-|A|^2)`$,
which proves (6).


## 3. A coefficient identity with time-dependent weights

Fix $`p`$ and take $`b=0`$ or $`b=1`$. In the second case require
$`p\ge3`$. Write $`a=p-b`$, $`d_j=p+j`$, $`e_j=p-2b+j`$.
Normalize two sets of coefficients by their Koebe values.

```math
 [z^j]U^a=A_j \alpha_j,\qquad
 [z^j]\frac{N_p}{z^p U^b}=h_j r_j,\qquad
 A_j=\binom{2a+j-1}{j}.
```

We have $`|\alpha_j|\le1`$ by convolution. The
numbers $`h_j`$ are positive by the recurrence below.
Put $`V_j=B \alpha_j`$. Substituting in (4), multiplying by $`1+\lambda z`$
and equating coefficients gives

```math
 \begin{aligned}
 h_j(d_j+\partial_t)r_j
 &=p A_j V_j+\lambda h_{j-1}(e_{j-1}-\partial_t)r_{j-1},
 \\ d_j h_j&=p A_j+e_{j-1}h_{j-1}.
 \end{aligned}
\tag{7}
```

Terms with negative subscripts are omitted. In fact the zeroth-order
term from differentiating $`z^p U^b`$ before multiplication is
$`b+aP_\lambda`$. The second line follows by setting the driver
and all normalized coefficients equal to one. In particular $`h_0=1`$.

Define

```math
 \begin{aligned}
 c_j&=\frac{p A_j}{d_j h_j},&
 q_j&=1-c_j,& Z_j&=\frac{\dot r_j}{d_j},
 \\ Q_j&=r_j+Z_j-V_j,&
 E_j&=1-|r_j|^2,& L_j&=1-|V_j|^2 .
 \end{aligned}
```

We have $`0\lt q_j<1`$ for $`j\ge1`$ and $`q_0=Q_0=0`$.
Whenever it occurs, $`|Q_0|^2/q_0`$ is interpreted as zero.
By (7)

```math
 r_j+Z_j=c_j V_j+
 q_j\lambda\left(r_{j-1}-\frac{d_{j-1}}{e_{j-1}}Z_{j-1}\right).
\tag{8}
```

For a convex combination $`x=c v+q w`$ with $`q=1-c>0`$,
$`|x|^2=c|v|^2+q|w|^2-(c/q)|x-v|^2`$.
Applying this to (8) and expanding gives

```math
 \begin{aligned}
 E_j+\dot E_j/d_j
 &=c_j\left(L_j+|Q_j|^2/q_j\right)+|Z_j|^2
 \\ &\quad+q_j\left(E_{j-1}-\dot E_{j-1}/e_{j-1}
              -d_{j-1}^2|Z_{j-1}|^2/e_{j-1}^2\right).
 \end{aligned}
```

At $`j=0`$ this holds directly.

### The weights

Use a new formal variable $`x`$, with $`v=v(t,x)`$ defined by
$`K(v)=s K(x)`$, $`v(t,0)=0`$. Thus
$`\dot v=v(1-v)/(1+v)`$. Fix a nonnegative integer $`m`$. Set

```math
 \tau_j(t)=[x^{p+m}]
 \frac{v^{p+j}}{(1+v)(1-v)^{2b}(1-x)^{2-2b}} .
\tag{9}
```

These weights vanish for $`j>m`$, tend to zero as
$`t\to-\infty`$, and satisfy

```math
 \begin{aligned}
 \partial_t(\tau_j+\tau_{j+1})&=d_j\tau_j-e_j\tau_{j+1},
 \\ \tau_j(0)+\tau_{j+1}(0)&=m-j+1\qquad(0\le j\le m),
 \\ \tau_j&\ge\tau_{j+1}\ge0 .
 \end{aligned}
\tag{10}
```

The first two identities follow by adding consecutive terms in
(9), then differentiating or setting $`v=x`$. For the sign, the
difference is the indicated coefficient of $`v^{p+j}/(1-v^2)`$
when $`b=1`$, and of $`v^{p+j+1}/(s x(1-v^2))`$ when $`b=0`$.

Here is a proof of the needed [Weinstein coefficient positivity](https://www.mathematik.uni-kassel.de/~koepf/Publikationen/KS1997.pdf).
The identity

```math
 \sum_{k\in\mathbb Z}\frac{v^{|k|+1}}{1-v^2} e^{ik\theta}
 =\frac{v}{1-2v\cos\theta+v^2}
 =\frac{s x}{1-2(1-s+s\cos\theta)x+x^2}
```

reduces it to nonnegativity of the Fourier coefficients of
$`U_l(1-s+s\cos\theta)`$, where $`U_l`$ here is the Chebyshev
polynomial of the second kind. To see this, put

```math
 M_\theta=\begin{pmatrix}
 \sqrt{1-s}&\sqrt{s}\,e^{i\theta}
 \\ -\sqrt{s}\,e^{-i\theta}&\sqrt{1-s}
 \end{pmatrix}.
```

These matrices are unitary of determinant one. The trace of
$`M_\phi^* M_\theta`$ is $`2(1-s+s\cos(\theta-\phi))`$.
For eigenvalues $`e^{\pm i\alpha}`$, the trace on the $`l`$th
symmetric tensor power is
$`\sum_{i=0}^l e^{i(l-2i)\alpha}=U_l(\cos\alpha)`$.
Thus the desired function of $`\theta-\phi`$ is the Hilbert–Schmidt
inner product of the two symmetric powers of $`M_\phi,M_\theta`$
with the induced unitary structures. Taking the Fourier coefficient
in the difference gives the squared Hilbert–Schmidt norm of a
Fourier coefficient of the matrix function. This proves (10).

### The identity

Multiply the expanded squared equation by $`d_j h_j\tau_j`$,
sum and use $`q_{j+1}d_{j+1}h_{j+1}=e_j h_j`$ and (10).
We get

```math
 \begin{aligned}
 \partial_t\sum_{j=0}^m h_j(\tau_j+\tau_{j+1})E_j
 &=\sum_{j=0}^m p A_j\tau_j
       \left(L_j+\frac{|Q_j|^2}{q_j}\right)
 \\ &\quad+\sum_{j=0}^m d_j h_j
     \left(\tau_j-\frac{d_j}{e_j}\tau_{j+1}\right)|Z_j|^2 .
 \end{aligned}
\tag{11}
```

For $`b=0`$, $`d_j=e_j`$ and all terms on the right are
nonnegative. The left sum before differentiation tends to zero at
$`-\infty`$, since the normalized coefficients at a fixed index are
bounded. Therefore at $`t=0`$,

```math
 \sum_{j=0}^m (m-j+1) h_j(1-|r_j|^2)\ge0 .
\tag{12}
```

This holds for **all** $`m`$ and $`p\ge1`$ with $`b=0`$.
Next we prove (12) for $`b=1`$ in the needed range.


## 4. Paying for the derivative terms when one power is removed

Take $`b=1`$. The range we will use is

```math
 p=3,\quad m\le35
 \qquad\text{or}\qquad p\ge4,\quad m\le19p .
\tag{13}
```

For each $`j\lt m`$ the possible negative contribution of the second
sum in (11) is at most
$`d_j h_j(d_j-e_j)\tau_{j+1}|Z_j|^2/e_j`$ in magnitude, by (10).
The final contribution at $`j=m`$ is nonnegative. From (8) at
$`j+1`$ and the definition of $`Q_j`$,

```math
 \frac{d_j+e_j}{e_j}\lambda Z_j
 =\lambda V_j-V_{j+1}+\lambda Q_j-Q_{j+1}/q_{j+1}.
\tag{14}
```

It suffices to control the squared modulus of the right side of
(14), multiplied by $`\tau_{j+1}M_j`$, where

```math
 M_j=d_j h_j\left(\frac{d_j}{e_j}-1\right)
       \frac{e_j^2}{(d_j+e_j)^2}
     =\frac{2d_j e_j h_j}{(d_j+e_j)^2}.
```

The [original calculation](https://github.com/1337isnot1337/solved-conjectures/issues/1516#issuecomment-7837623667)
omitted $`d_j`$. With that factor restored, the former test already
exceeds one at $`p=3,j=0`$. We give a different comparison.

### Two estimates for the source

Write $`D=|\lambda-A|^2+3(1-|A|^2)`$. We need

```math
 |B|^2 D \le G_p (1-|B|^2),\qquad
 G_3=5/2,\quad G_p=3(2p-1)/p\quad(p\ge4).
```

For $`p\ge4`$ use $`|B|\le1`$ and keep both terms of $`9-|2A+\lambda|^2=2D`$ in the
proof of (6). For $`p=3`$ let $`B_1=[z](1/f)`$. The area theorem
gives $`|B_1|\le1`$. Since $`[v^3]H=4A^2+B_1`$, equation (4) gives

```math
 B=\frac{\lambda}{10}\big((2A+\lambda)^2+B_1\big),\qquad
 |B|\le1-D/5 .
```

Now use $`2|B|^2\le 1+|B|`$.

### Comparing consecutive coefficients

Put $`r=2p-3`$, $`c=\sqrt{f/z}`$ with $`c(0)=1`$,
$`c_i=[z^i]c`$ and $`1/c=1-Az+E`$. The series $`E`$ starts in
degree two. We use [Robertson's inequality and the area theorem](quadratic.md#1-normalization-and-the-first-indices)
for the odd square root and its exterior reciprocal. They give

```math
 \sum_{i=0}^k |c_i|^2\le k+1,\qquad
 \sum_{i\ge2}(2i-1)|[z^i]E|^2\le1-|A|^2 .
```

Write $`L_s(i)=[z^i](1-z)^{-s}`$. Then
$`A_i=L_{r+1}(i)`$ and $`[z^i]c^{r+1}=A_i\alpha_i`$.
For $`s\ge1`$, multiply the coefficient inequality for the
prefix sums of $`|c_i|^2`$ by $`(1-z)^{1-s}`$. This gives

```math
 \sum_{i=0}^k |c_i|^2 L_s(k-i)\le L_{s+1}(k).
```

If $`|[z^i]F|\le L_s(i)`$, Cauchy–Schwarz bounds
$`|[z^k]cF|`$ by the geometric mean of this sum and
$`\sum_{i=0}^k L_s(k-i)=L_{s+1}(k)`$. Starting with $`c^2=U`$
and Bieberbach gives $`|[z^i]c^s|\le L_s(i)`$ for every $`s\ge2`$.

Take $`k=j+1`$, $`s=r`$, $`F=c^r`$, and omit the term $`i=0`$
in both sums. Each sum decreases by $`b=L_r(j+1)`$, leaving
at most $`a=A_j`$. Thus for $`u=\alpha_{j+1}`$ and
$`v=[z^{j+1}]c^r`$ we have $`|v|\le b`$ and
$`|(a+b)u-v|\le a`$. Multiply the squared inequalities by $`a`$
and $`b`$, respectively, and add. Completing the square gives

```math
 |v-bu|^2\le ab(1-|u|^2).
```

Here $`b/a=r/(j+1)`$. Also
$`(1-Az)c^{r+1}=c^r-Ec^{r+1}`$. Extracting coefficient $`j+1`$
and dividing by $`a`$ gives

```math
 \alpha_{j+1}-A\alpha_j=\frac{v-bu}{a}
       -\frac{[z^{j+1}]Ec^{r+1}}{a}.
```

For the second term, Cauchy–Schwarz and the area bound give

```math
 |[z^{j+1}]Ec^{r+1}|^2\le
 \frac{1-|A|^2}{3}\sum_{i=0}^{j-1} A_i^2
 \le (1-|A|^2) A_j^2 T_j,\qquad
 T_j=\frac{j^2}{3r(2j+r)} .
```

Indeed $`A_i/A_{i+1}=(i+1)/(r+i+1)\le j/(r+j)`$ for $`i\lt j`$.
Sum the resulting geometric bound back from $`A_j`$. At $`j=0`$
the sum is empty and $`\alpha_1=A`$. Consequently, with
$`W_i=1-|\alpha_i|^2`$, $`D_0'=0`$ and $`D_j'=r/(j+1)`$ for
$`j\ge1`$,

```math
 |\alpha_{j+1}-A\alpha_j|
 \le\sqrt{D_j' W_{j+1}}+\sqrt{T_j(1-|A|^2)} .
\tag{15}
```

Combine $`|\lambda-A|`$ and the last square root by
Cauchy–Schwarz, using the factor three in $`D`$. The source
estimate and $`|\alpha_j|\le1`$ give

```math
 |\lambda V_j - V_{j+1}|
 \le \sqrt{G_p(1+T_j/3)(1-|B|^2)}
       +|B|\sqrt{D_j' W_{j+1}} .
\tag{16}
```

### The scalar test

Set $`w_j=p A_j`$, $`\ell_1=5/2`$, $`u_0=5/3`$ and take
all other $`\ell_j,u_j`$ equal to two. We claim that in (13)
for every $`0\le j\lt m`$,

```math
 S_j=M_j\left(
 \frac{G_p(1+T_j/3)+\ell_j q_j}{w_j}
 +\frac{D_j'+u_j/q_{j+1}}{w_{j+1}}
 \right)\le1 .
\tag{17}
```

To see why this suffices, put $`P_i=|Q_i|^2/q_i`$ with $`P_0=0`$.
Apply weighted Cauchy–Schwarz to the two terms of (16) and the
two remaining moduli $`|Q_j|,|Q_{j+1}|/q_{j+1}`$ from (14).
Using (17), the squared modulus of the right side of (14)
times $`M_j`$ is at most

```math
 w_j(1-|B|^2)+w_{j+1}|B|^2W_{j+1}
 +w_j P_j/\ell_j+w_{j+1}P_{j+1}/u_j .
```

At $`j=0`$ omit the zero term. Multiply by $`\tau_{j+1}`$ and
sum over $`j\lt m`$. For each $`i\ge1`$ the penalty shares
$`1/u_{i-1}`$ and $`1/\ell_i`$ sum to one. In particular the
first penalty contributes three fifths to index zero and two
fifths to index one if both occur. The term $`|B|^2W_i`$
occurs only at the preceding index. Since $`\tau_{i+1}\le\tau_i`$
and $`L_i=1-|B|^2+|B|^2W_i`$, the first sum in (11) covers
these costs. Thus (11) is nonnegative and integration gives (12).

### Proof of (17)

For $`3\le p\le9`$ the [exact calculation](check_energy.py) uses
(7) starting with $`h_0=1,q_0=0`$. It checks every index in the table.

| $`p`$ | Indices $`j`$ | Maximizing $`j`$ | Maximum of $`S_j`$ |
| --- | --- | --- | --- |
| 3 | 0 through 34 | 0 | $`95/96`$ |
| 4 | 0 through 75 | 1 | $`26813/26880`$ |
| 5 | 0 through 94 | 1 | $`259979/315000`$ |
| 6 | 0 through 113 | 1 | $`269987/384912`$ |
| 7 | 0 through 132 | 1 | $`716803/1177176`$ |
| 8 | 0 through 151 | 1 | $`17889/33280`$ |
| 9 | 0 through 170 | 1 | $`19309729/40153320`$ |

For $`p\ge10`$, (7) gives $`h_j\le A_j`$ by induction, since
$`(j+1)A_{j+1}=(r+j+1)A_j\ge e_j A_j`$. Also
$`j\le19p\le12r`$ gives $`T_j\le2`$. Hence

```math
 G_p(1+T_j/3)+\ell_j q_j\le6(1+2/3)+3=13 .
```

Now $`D_j' w_j\le w_{j+1}`$ and
$`1/q_{j+1}=1+w_{j+1}/(e_j h_j)`$. Since $`u_j\le2`$ and
$`w_j\le w_{j+1}`$, we obtain

```math
 S_j\le M_j\left(\frac{16}{w_j}+\frac{2}{e_j h_j}\right)
 \le \frac8p+\frac{d_j}{(d_j-1)^2}\lt1 .
```

The last step uses $`4d_j e_j\le(d_j+e_j)^2`$ and $`d_j\ge p\ge10`$.
This proves (17).

## 5. Returning from the logarithm to the determinant

All ensuing coefficients are evaluated at $`t=0`$.
For $`b=1`$, convolution with the remaining factor $`U`$ and (12)
show in (13) that

```math
 \begin{aligned}
 |[z^{p+m}] N_p|
 &\le\sum_{j=0}^m (m-j+1)h_j |r_j|
 \\ &\le\sum_{j=0}^m (m-j+1)h_j=H_{p,m}.
 \end{aligned}
\tag{18}
```

The second inequality uses $`2|r_j|\le1+|r_j|^2`$. For
$`p=1`$ this coefficient bound holds at every index directly
from $`N_1=(U-1)/2`$ and Bieberbach.

### Products

Write $`F_p=z^{-p}N_p`$ and $`D_p=F_p^K=\sum_{j\ge0}H_{p,j}z^j`$.
In (12) at $`b=0`$ we have $`h_j=H_{p,j}`$. Thus if
$`W(z)=\sum w_j z^j`$ and $`(1-z)^2 W`$ has nonnegative coefficients,

```math
 \sum_{j=0}^m w_{m-j}H_{p,j}|r_j|^2
 \le [z^m] W D_p .
\tag{19}
```

Indeed multiply the generating function of (12) by $`(1-z)^2 W`$.
In particular if $`L\preceq W`$ then
$`L F_p\preceq W D_p`$, by $`2|r_j|\le1+|r_j|^2`$.

For $`p\ge2`$, $`(1-z)^2D_p`$ has nonnegative coefficients.
At index one this follows from $`H_{p,1}=p(2p+1)/(p+1)\ge2`$.
At higher indices it follows from convexity of the polynomial
in (5), which has nonnegative coefficients in $`j`$.
Also $`D_1=(1-z/2)/(1-z)^2`$, so $`(1-z)^2 D_1^r`$
has nonnegative coefficients for $`r\ge2`$, by first taking $`r=2`$.

For $`p,q\ge2`$ we have $`F_p F_q\preceq D_p D_q`$.
In a coefficient of the product, bound the product of the moduli
of the two normalized coefficients by half the sum of their squares.
Apply (19) once with $`W=D_q`$ and once with $`W=D_p`$.
We may append further factors one at a time using (19), since the
product of the Koebe series already present stays nonnegative after
multiplication by $`(1-z)^2`$. A product of one factor $`F_p`$,
$`p\ge2`$, with at least two factors $`F_1`$ is also covered by
(19), starting with $`W=D_1^r`$. These conclusions hold at every index.

### The ranges fit together

The [linear estimate, Sections 3 and 4](linear.md) applies whenever

```math
 n(P+2)\ge20P(P-1).
\tag{20}
```

This is the inequality obtained in Section 3 there before replacing
it by the simpler sufficient condition $`n\ge20(P-1)`$. The
induction in Section 4 remains valid because $`P(P-1)/(P+2)`$
increases with $`P\ge1`$. The [quadratic](quadratic.md) and
[cubic](cubic.md) results and Bieberbach supply all $`P\le3`$.

Take $`P\ge4`$, $`n>P`$ below (20) and put $`m=n-P-1`$.
The coefficient $`[z^n] R_{P,1}`$ is

```math
 [y^P z^m]\exp\left(\sum_{p\ge1}\frac{C_p}{p} y^p F_p(z)\right)
```

by (2), with $`y`$ marking the degree after factoring out
$`z^P`$. The expansion has positive scalar multipliers. Products
of factors $`F_1`$ alone and the products just treated have
the desired coefficient bounds. This leaves only $`F_P`$ and
$`F_{P-1}F_1`$.

For $`P=4`$, (20) fails only at $`n<40`$, so $`m\le34`$.
For $`P\ge5`$ we have $`n<20(P-1)`$, hence $`m<19(P-1)`$.
Consequently (18) applies at every needed index for both remaining
products. This proves $`R_{P,1}\preceq R^K_{P,1}`$ in all cases.

Slit approximation gives the bounds for every normalized univalent
function, since the fixed coefficients and the local inverse
coefficients used here are continuous in locally uniform convergence
with derivative one at zero. Section 1 now gives all the columns
and finishes the proof.
