# Exact positive multipliers and countable catalysts

[Overview](README.md) · [Boundary counterexamples](counterexample.md) · [Dini estimate](dini.md) · [Sources](audit.md)

## 1. A criterion at a simple boundary zero

Consider a nonzero generalized Dirichlet series
```math
 Z(s)=\sum_j a_j e^{-\lambda_j s},\qquad
 0\le\lambda_0\lt\lambda_1\lt\cdots,\qquad
 \sum_j |a_j|e^{-\lambda_j}\lt\infty ,
```
with real coefficients. The exponent list may be finite and otherwise
tends to infinity. Assume $`Z(1)=0`$ and
```math
 d=\lim_{u\downarrow0}\frac{Z(1+u)}{u}
```
exists and is finite. Set
```math
 U(t)=\sum_{\lambda_j\le t} a_j e^{-\lambda_j}.
```

**Theorem.** There exists a nonzero positive-coefficient generalized
Dirichlet series $B$, with positive exponents and absolutely convergent
on $`\Re s\ge1`$, for which
```math
 \frac{Z(s)B(s)}{s(s-1)}
```
is completely monotone on $`1\lt s\lt\infty`$ if and only if
```math
 Z(s)>0\quad(s>1),\qquad d>0,\qquad
 \int_0^\infty |U(t)|\,dt\lt\infty.                      \tag{1}
```
When these conditions hold, one can take
$`B(s)=\sum_i c_i^s`$ for a probability vector $c$ with countably
many strictly positive entries. Even $`Z(s)B(s)/(s-1)`$ is then
completely monotone.

The statement of [Pereira and Plosker, Conjecture 1](https://arxiv.org/pdf/1405.2845#page=7)
uses positive exponents and a simple zero. Under that hypothesis,
interpreted as a nonzero finite derivative from the domain, positivity
of $Z$ already forces $`d>0`$. Thus the last condition in (1) is
the exact additional test. The [counterexamples](counterexample.md)
fail that test even with a continuously differentiable boundary
value and uniform convergence of the derivative series. With
holomorphic extension through 1 it holds automatically, by the
[Dini estimate](dini.md).

The proof uses the
[earlier multiplier and rounding argument](https://github.com/1337isnot1337/solved-conjectures/blob/111a522b1506e7bb9989953f3c180a690f96fd85/research/pereira-plosker-trumping/CANDIDATE_PROOF.md).
We work with the cumulative sum $U$ directly. This gives a short
necessity argument and allows a second rounding step to convert
the multiplier to a genuine probability vector.

## 2. Necessity

Extend all cumulative sums by zero to the negative half-line. Let
```math
 \mu=\sum_j a_j e^{-\lambda_j}\delta_{\lambda_j},\qquad
 r(t)=e^{-t}\mathbf1_{t\ge0},\qquad h=r*U.
```
For every $`u>0`$, Fubini gives
```math
 \mathcal L U(u)=\frac{Z(1+u)}{u},\qquad
 \mathcal L h(u)=\frac{Z(1+u)}{u(1+u)}.                  \tag{2}
```
The function $U$ is bounded and has total variation at most
$`V=\|\mu\|`$. In particular, for $`v\ge0`$,
```math
 \int_{\mathbb R}|U(t)-U(t-v)|\,dt\le v V.
```
This follows by integrating the contribution of each atom over
an interval of length $v$. Consequently $`\|h-U\|_1\le V`$ by
averaging against $r$.

Write $`B(1+u)=\int e^{-uv}\,d\nu(v)`$, where $\nu$ is a nonzero
finite positive measure on the nonnegative half-line. The product
in the theorem at $`s=1+u`$ is the Laplace transform of the bounded
continuous function $`F=h*\nu`$. Complete monotonicity implies
$`F\ge0`$. Indeed, for any $`t_0>0`$, differentiate $k$ times and
take $`u=(k+1)/t_0`$. The nonnegative signed derivative, divided
by $`\int_0^\infty t^k e^{-ut}dt`$, is the mean of $F$ under a
gamma law with mean $t_0$ and variance $`t_0^2/(k+1)`$. It tends
to $`F(t_0)`$.

The function $F$ is nonzero since the first nonzero Dirichlet
coefficient dominates for sufficiently large real $s$. Thus its
Laplace transform is strictly positive and so is $`Z(s)`$ for
every $`s>1`$. Monotone convergence at $`u=0`$ gives
```math
 0\lt\int_0^\infty F(t)\,dt=d\,\nu([0,\infty))\lt\infty.
```
Since $`h-U\in L^1`$, this also gives $`U*\nu\in L^1`$.

Choose $R$ so that $`p=\nu([0,R])`$ exceeds
$`q=\nu((R,\infty))`$. For $`T>0`$ put
$`M_T=\int_0^T |U(t)|dt`$. Over $`[0,T]`$ the contribution of
the first part of $\nu$ differs from $pU$ by at most $`pRV`$ in
integral norm. Each translate to the right has integral norm at
most $M_T$ on this interval, so the second part contributes at
most $`qM_T`$. Hence
```math
 (p-q)M_T\le \|U*\nu\|_1+pRV.
```
Letting $T$ grow proves the last condition of (1). This argument
permits an arbitrary finite positive multiplier measure.

## 3. A summable power-series lemma

We recall the constructive argument from Sections 3.1–3.3 of the
[earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/111a522b1506e7bb9989953f3c180a690f96fd85/research/pereira-plosker-trumping/CANDIDATE_PROOF.md).

If $`A(w)=\sum_{n\ge0} u_n w^n`$ has real, absolutely summable
coefficients and is strictly positive on $`[0,1]`$, some series $B_0$
with summable nonnegative coefficients and positive constant term
makes $`A B_0`$ coefficientwise nonnegative.

In the algebra of summable series, functions admitting such a
multiplier are closed under addition and multiplication. For either
operation use the product of the two multipliers. For
$`\|f\|_1\lt\epsilon`$, the series $`\epsilon+f`$ admits the
multiplier $`(\epsilon-|f|)^{-1}`$, with absolute values taken
coefficientwise. The inverse has a convergent geometric expansion,
and the product is one plus $`(|f|+f)(\epsilon-|f|)^{-1}`$.

A polynomial positive on $`[0,1]`$ has the required multiplier.
After factoring out its positive constant term, real roots contribute
either a factor with nonnegative coefficients or $`1-w/r`$ with
$`r>1`$, which has a nonnegative summable inverse. For a conjugate
pair use the classical sine multiplier
([Filaseta, pp. 347–348](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A507ABBDF3D0A59A08A2C754BA7A7565/S0008414X00000134a.pdf/div-class-title-irreducibility-criteria-for-polynomials-with-non-negative-coefficients-div.pdf)).
With $`x=w/r`$, $`0\lt\theta\lt\pi`$ and
$`m=\lceil\pi/\theta\rceil`$, the identity is
```math
 (1-2x\cos\theta+x^2)
 \sum_{j=0}^{m-2}\frac{\sin((j+1)\theta)}{\sin\theta}x^j
 =1-\frac{\sin(m\theta)}{\sin\theta}x^{m-1}
   +\frac{\sin((m-1)\theta)}{\sin\theta}x^m .
```
The multiplier and the right side have nonnegative coefficients.

Finally take $`0\lt\epsilon\lt\min_{[0,1]}A/3`$ and a polynomial
$P$ with $`\|A-P\|_1\lt\epsilon`$. Add the two cases
$`P-\epsilon`$ and $`\epsilon+(A-P)`$ to obtain the lemma.

## 4. Sufficiency and integer multiplicities

Assume (1). Shift the support of $\mu$ left to put its first nonzero
atom at zero. This only removes a common delay from $U$ and a
positive exponential factor from its Laplace transform. It preserves
(1), including the value of $d$. Write $`g(u)`$ for the shifted
transform of $\mu$. The first mass $`m_0`$ is positive by the sign
at large $u$. The first negative mass occurs at some $`\eta>0`$,
since the total mass is zero.

Round each positive atom up and each negative atom down to the
grid $`\delta\mathbb N_0`$, leaving grid points fixed. Write
$`U_\delta`$ for the resulting cumulative sum. Then
```math
 U_\delta\le U,\qquad
 \|U-U_\delta\|_1\le\delta V.                              \tag{3}
```
Each movement decreases the cumulative sum on an interval of
length at most $\delta$. If $`\delta\lt\eta/2`$, the transform
$`g_\delta`$ of the rounded measure satisfies
```math
 g_\delta(u)\ge m_0-Ve^{-\eta u/2}.
```
Fix $T$ so this is positive for $`u\ge T`$. On $`[0,T]`$ the
continuous function $`g(u)/u=\mathcal L U(u)`$, extended by $d$
at zero, has positive minimum. By (3) the rounded version differs
by at most $`\delta V`$ there, so for a sufficiently fine mesh
$`\mathcal L U_\delta(u)>0`$ for every $`u\ge0`$.

Let $`u_n=U_\delta(n\delta)`$ and $`A(w)=\sum u_n w^n`$.
Then $`\delta\sum |u_n|=\|U_\delta\|_1`$, and
```math
 (1-w)A(w)=g_\delta(u),\qquad w=e^{-\delta u},\quad u>0.
```
Also $`A(0)=m_0`$ and $`A(1)=\mathcal L U_\delta(0)/\delta>0`$.
Apply the lemma to get $`B_0(w)=\sum b_n w^n`$.

We now impose integer multiplicities without sacrificing positivity.
Set $`R=e^\delta`$ and construct another nonnegative series
$`L(w)=\sum l_n w^n`$ with $`l_0=1/b_0`$. For $`n\ge1`$ put
```math
 q_n=\sum_{j=0}^{n-1} l_j b_{n-j},\qquad
 m_n=\lfloor R^n q_n\rfloor+1,\qquad
 l_n=\frac{m_n R^{-n}-q_n}{b_0}.
```
Thus $`0\lt l_n\le R^{-n}/b_0`$. In particular $L$ is summable,
and $`D=B_0L`$ has constant term one and coefficients
$`m_n R^{-n}`$ for $`n\ge1`$. The product $AD$ is coefficientwise
nonnegative.

Let $\rho$ have the coefficients of $D$ as masses at
$`n\delta`$. The grid values of $`U_\delta*\rho`$ are the
coefficients of $AD$, and the function is constant on each
half-open grid cell. Thus $`U*\rho\ge U_\delta*\rho\ge0`$.
Restoring the original delay preserves this conclusion.

Take $`M=D(1)>1`$ and let the probability vector $c$ consist of
one copy of $`1/M`$ and $`m_n`$ copies of $`R^{-n}/M`$ for
$`n\ge1`$. Then
```math
 B(1+u)=\sum_i c_i^{1+u}=M^{-1-u}D(e^{-\delta u}).
```
Its multiplier measure is $\rho$ translated by $`\log M`$ and
divided by $M$. Hence $`Z(1+u)B(1+u)/u`$ is the Laplace transform
of a nonnegative function. Convolving with $r$ proves the same
after division by $`1+u`$. This proves sufficiency.

## 5. Probability vectors

For two finite or countably supported probability vectors $x,y$,
ignore zero entries and suppose their positive entries differ as
multisets. Put
```math
 Z(s)=\sum_i y_i^s-\sum_i x_i^s,\qquad
 U(t)=\sum_{y_i\ge e^{-t}} y_i-\sum_{x_i\ge e^{-t}} x_i.
```
Collecting equal exponents gives the setting above. There are
only finitely many entries above any positive threshold.

For any probability vector $c$ let
$`\nu=\sum_i c_i\delta_{-\log c_i}`$. Then
```math
 (h*\nu)(t)
 =\sum_{i,j}(y_i c_j-e^{-t})_+
 -\sum_{i,j}(x_i c_j-e^{-t})_+ .
```
Nonnegativity for all $t$ is exactly $`x\otimes c\prec y\otimes c`$.
Indeed, for decreasing entries of any probability vector $v$, the
sum of the first $k$ equals the infimum over $`p\ge0`$ of
$`kp+\sum_i(v_i-p)_+`$, and the latter sum of positive parts is
the supremum over $`k\ge0`$ of the first $k$ entries' sum minus
$kp$. These formulas follow by cutting at the threshold $p$.

Consequently (1) characterizes the existence of an exact finite or
countable catalyst whenever the boundary slope $d$ is finite.
When both Shannon entropies $`H(v)=\sum_i v_i\log(1/v_i)`$ are
finite, each information tail $`\sum_{v_i\lt e^{-t}}v_i`$ is
integrable with integral $`H(v)`$. Their difference is $U$.
By (2), $`d=H(x)-H(y)`$. Thus for distinct positive multisets
of finite entropy the criterion reduces to
```math
 H(x)>H(y),\qquad \sum_i x_i^s\lt\sum_i y_i^s
 \quad\text{for every real }s>1.
```
Equal multisets need no catalyst. No entropy assumption on the
catalyst is used.
