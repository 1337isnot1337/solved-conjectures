# The sharp Lyzzaik–Styer inequalities at every degree and index

[Goodman project](README.md) · [Source record](audit.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1516) · [Rational checks](check_energy.py)

**Written proof, 12 December 2026.** [Author review and scope](all-degrees-audit.md). No independent review or Lean verification.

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
introduces terms of the wrong sign in the energy calculation. We pay
for them by comparing weighted compositions of two consecutive integers,
using the variances of their numbers of parts of sizes zero and one.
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

So it suffices to control the squared modulus of the right side
of (14) with multiplier $`\tau_{j+1} M_j`$, where

```math
 M_j=\frac{2 e_j h_j}{(d_j+e_j)^2}.
```

### Comparing the two direct coefficients

Write $`u_i=[z^i]U/(i+1)`$ for $`i\ge0`$. Then $`u_0=1`$,
$`u_1=A`$ and $`|u_i|\le1`$. On the ordered weak compositions
$`x_1+\cdots+x_a=j`$ put probability $`\prod_i(x_i+1)/A_j`$.
The product $`Y=\prod_i u_{x_i}`$ has expectation $`\alpha_j`$ and
variance at most $`1-|\alpha_j|^2`$. Let $`X_i`$ count parts of size
$`i`$. Write $`\sigma_{j,i}`$ for its standard deviation divided by
its mean, whenever the latter is positive.

Weighting this distribution by $`X_0`$ and renormalizing selects a
distinguished zero. The remaining $`a-1`$ parts have the same
product weights at sum $`j`$. Starting instead at sum $`j+1`$ and
weighting by $`X_1`$ selects a distinguished one with exactly the
same law on the remaining parts. Thus the reweighted expectations
of the products are $`w`$ and $`Aw`$ for the same $`|w|\le1`$.
Cauchy–Schwarz applied to the covariance with the part count gives

```math
 |\lambda \alpha_j-\alpha_{j+1}|\le |\lambda-A|
 +\sigma_{j,0}\sqrt{1-|\alpha_j|^2}
 +\sigma_{j+1,1}\sqrt{1-|\alpha_{j+1}|^2}.
\tag{15}
```

For the explicit variances put
$`T(r,n)=[z^n](1-z)^{-2r}`$, zero for $`n<0`$,
with $`T(0,n)`$ equal to one at zero and zero elsewhere. For a
single specified slot the probability of size $`i`$ is
$`P_{j,i}=(i+1)T(a-1,j-i)/A_j`$. Counting one and two
distinguished slots gives

```math
 \sigma_{j,i}^2=\frac{1}{a P_{j,i}}
   +\frac{(a-1)A_j T(a-2,j-2i)}{a T(a-1,j-i)^2}-1 .
\tag{16}
```

### The scalar test

Put $`W_j=1-|\alpha_j|^2`$, so
$`L_j=1-|B|^2+|B|^2 W_j`$. By (6), (15), and $`V_j=B \alpha_j`$,
the right side of (14) has modulus at most

```math
 \gamma^{-1/2}\sqrt{1-|B|^2}
 +\sigma_{j,0}|B|\sqrt{W_j}
 +\sigma_{j+1,1}|B|\sqrt{W_{j+1}}
 +|Q_j|+\frac{|Q_{j+1}|}{q_{j+1}} .
```

We claim that in (13), for every $`0\le j\lt m`$,

```math
 S_j=M_j\left(
 \frac{\gamma^{-1}+2\sigma_{j,0}^2+2q_j}{p A_j}
 +\frac{2\sigma_{j+1,1}^2+2/q_{j+1}}{p A_{j+1}}
 \right)\le1.
\tag{17}
```

Indeed, given (17), weighted Cauchy–Schwarz bounds the square
of the preceding five-term sum times $`M_j`$ by

```math
 p A_j(1-|B|^2)+\frac12\sum_{i=j}^{j+1}
 p A_i\left(|B|^2 W_i+\frac{|Q_i|^2}{q_i}\right).
```

At $`j=0`$ simply omit the zero term $`Q_0`$. Multiply by
$`\tau_{j+1}`$ and sum over $`j\lt m`$. The first term is used
at most once per index, the other terms at most twice, each time
with the factor one half. By (10) this costs at most the first sum
in (11). Thus (11) has nonnegative right side, giving (12) for
$`b=1`$ in (13).

### Proof of (17)

For $`3\le p\le6`$ the following are the exact maxima. The
[rational calculation](check_energy.py) uses only (7), (16)
and (17). Start at $`h_0=1`$, calculate
$`h_{j+1}=(p A_{j+1}+e_j h_j)/d_{j+1}`$, and use
$`q_{j+1}=e_j h_j/(d_{j+1} h_{j+1})`$.

| $`p`$ | Indices $`j`$ | Maximum of $`S_j`$ |
| --- | --- | --- |
| 3 | 0 through 34 | $`6894377/8631360`$ |
| 4 | 0 through 75 | $`115/432`$ |
| 5 | 0 through 94 | $`539/3200`$ |
| 6 | 0 through 113 | $`29/250`$ |

For $`p\ge7`$, (7) gives $`h_j\le A_j`$ inductively, because
$`j A_j=(2a+j-1)A_{j-1}\ge e_{j-1}A_{j-1}`$ for $`j\ge1`$.
As $`0\le X_i\le a`$, we have
$`\sigma_{j,i}^2\le P_{j,i}^{-1}-1`$. Also

```math
 \frac{A_j}{A_{j+1}P_{j+1,1}}=\frac{1}{2P_{j,0}},
 \qquad
 \frac1{q_{j+1}}=1+\frac{p A_{j+1}}{e_j h_j}.
```

Using $`\gamma^{-1}<6`$, $`q_j\le1`$ and $`d_j+e_j=2(p+j-1)`$
in (17) now gives

```math
 S_j\le \frac{6+3/P_{j,0}}{2p(p+j-1)}
            +\frac1{(p+j-1)^2}.
```

In the first term we used $`e_j\le p+j-1`$. Since

```math
 P_{j,0}^{-1}=\left(1+\frac{j}{2p-3}\right)
               \left(1+\frac{j}{2p-4}\right)
       \le (1+j/p)^2,
```

and $`p+j-1\ge5(p+j)/6`$, $`1+j/p\le20`$, we get
$`S_j\le3(6+60)/(5p^2)+1/(p-1)^2\lt 1`$. This finishes (17).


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
