# A change of Poisson–Dirichlet law invisible below a prescribed total mass

This is the analytic step for the [marked model](marked-model.md) and
the [integer construction](divisor-obstruction.md). It allows us to
delete an entire event while keeping a prescribed range of correlation
functions. All constants may depend on the fixed parameters.

## The lemma

Let $`P`$ denote the law of a ranked Poisson–Dirichlet partition
$`\lambda=(\lambda_i)_{i\ge1}`$ of parameter one. We may attach
independent uniform sequences of circle marks to its parts. Fix
$`0<b<1`$ and $`0<\xi<1`$. For every sufficiently small $`s>0`$
there is a function $`g:[0,1]\to[-1,1]`$ with

```math
 g(x)=1\quad(0\le x\le s),\qquad
 |g(x)|\le \xi\quad(s\lt x\le1).
```

It is the sum of $`1_{[0,s]}`$ and a Lipschitz function. Put

```math
 h(\lambda)=\prod_i g(\lambda_i),\qquad
 H(r)=\mathbb E_P\prod_i g(r\lambda_i).
```

These products have only finitely many nontrivial factors. Then
$`H(r)=0`$ for $`b\le r\le1`$. In particular $`h`$ has mean zero.
It equals 1 when $`\lambda_1\le s`$, and has modulus at most
$`\xi`$ elsewhere.

For any finite ordered selection of distinct parts, consider a bounded
test of the selected sizes and their marks, supported where each selected
size is bounded away from zero and the **sum** of the sizes is at most
$`1-b`$. Sum the test over such selections. Its integral against
$`h\,dP`$ is zero. Thus $`(1-h)dP`$ is a probability measure excluding
$`\lambda_1\le s`$ and having exactly the same restricted factorial
integrals as $`P`$.

## Uniform breaks and deletion

We recall the size-biased description, for example
[Perman, Pitman and Yor](https://doi.org/10.1007/BF01205234).
A size-biased ordering selects a remaining part with probability
proportional to its size. In that order, successive fractions of the
remaining mass are independent uniform random variables. For a direct
construction at parameter one, rank the lengths obtained by breaking
off these fractions. The marks are independent throughout.

At total mass $`r`$, the first selected size is uniform on $`[0,r]`$
and the normalized remainder has law $`P`$. Hence the required mean
satisfies

```math
 rH(r)=\int_0^r g(x)H(r-x)\,dx.
 \tag{1}
```

Also, at total mass one, in a sum over ordered choices of $`m`$ distinct
parts with sizes $`x_1,\ldots,x_m`$, the integration measure is

```math
 1_{\sum_i x_i\lt1}\prod_{i=1}^m\frac{dx_i}{x_i}.
 \tag{2}
```

Under this integration the normalized remainder has law $`P`$.
Indeed the joint density in the size-biased order is the reciprocal
of the product of the remaining masses just before the choices.
Dividing by the conditional probability of that ordering cancels these
denominators and leaves (2). The independent marks do not change this
calculation. With the weight $`h`$ the additional factor after averaging
out the remainder is therefore

```math
 \left(\prod_{i=1}^m g(x_i)\right)H\left(1-\sum_i x_i\right).
```

Its vanishing proves the last assertion once the function has been built.

## Cutting off the mean and recovering the factors

Write $`g_0=1_{[0,s]}`$. Its mean in (1) is
$`H_0(r)=\rho(r/s)`$, with $`\rho`$ the Dickman function.
Indeed the mean equals one up to $`s`$. For $`r>s`$ differentiation of
(1) gives $`rH_0'(r)=-H_0(r-s)`$. This also shows that $`H_0`$
is Lipschitz, and

```math
 0\le H_0(r)\le\frac1{\lfloor r/s\rfloor!}
```

by monotonicity and $`rH_0(r)\le sH_0(r-s)`$ for $`r>s`$, iterated.
Choose a nonincreasing twice continuously differentiable function
$`\psi`$ on $`[0,1]`$ equal to 1 up to $`b/2`$ and 0 from $`b`$
onwards. Prescribe $`H=\psi H_0`$ and take $`s<b/8`$. Convolutions
below are on the positive half-line and evaluated only through 1.

Set $`K=-H'`$. This kernel is nonnegative, vanishes below $`s`$, and
has integral 1 on $`[0,1]`$. Let $`E`$ be the derivative of
$`rH(r)-(g_0*H)(r)`$. It is zero through $`b/2`$, and afterwards

```math
 E(r)=rH'(r)+H(r-s).
```

This is Lipschitz, including at $`b/2`$, by the equation for $`H_0`$
away from $`s`$. Its uniform norm is at most
$`C_b H_0(b/2-s)`$. Define

```math
 a=E+K*E+K*K*E+\cdots,\qquad g=g_0+a.
 \tag{3}
```

At most $`1+\lfloor1/s\rfloor`$ terms are needed by support. Each
has uniform norm at most $`\|E\|_\infty`$, and is Lipschitz by using
the zero extension of $`E`$ to negative arguments. Hence $`a`$ vanishes
through $`b/2`$ and $`\|a\|_\infty\to0`$ as $`s\downarrow0`$, by the
factorial bound. This gives the prescribed $`\xi`$.

Since $`a-K*a=E`$, the derivative of $`a*H`$ equals $`E`$ almost
everywhere. Integration from zero proves (1) for the prescribed $`H`$.
Equation (1) has at most one bounded solution equal to 1 up to $`s`$.
Indeed for two such solutions their difference $`D`$ satisfies
$`|D(r)|\le s^{-1}\int_s^r |D(t)|\,dt`$ for $`r\ge s`$, which forces
zero by integration or iteration. Thus the prescribed $`H`$ is the
actual product mean. This proves the lemma.

## A finite integral for the same mean

We record for the integer application that

```math
 H(r)=\sum_{m=0}^{\lfloor1/s\rfloor}\frac1{m!}
 \int_{\substack{x_i>s\\ \sum x_i\le r}}
 \prod_{i=1}^m(g(x_i)-1)\frac{dx_i}{x_i}.
 \tag{4}
```

Here the indexed product includes the differential for every index.
The term with no indices is 1. Expand each factor as $`1+(g-1)`$,
then use (2) after multiplying sizes by $`r`$. The measures
$`dx_i/x_i`$ are unchanged by scaling. There is no limit exchange with
an infinite series in this argument.
