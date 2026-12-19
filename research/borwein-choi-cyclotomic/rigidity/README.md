# A scale test for the odd sign changes

[Issue 58](https://github.com/1337isnot1337/solved-conjectures/issues/58) · [Earlier results](../README.md) · 12 December 2026

Borwein and Choi's [Conjecture 4.1](https://www.sfu.ca/~schoia/paper/cyclo1.pdf#page=13)
asks whether every cyclotomic sign polynomial is a product of signed
prime geometric sums at successive prime-product strides, up to overall
sign. Here a sign polynomial has every coefficient equal to one or minus
one, starting at degree zero.

**Partial result.** In the remaining even-parity case, a particular
alternating series of the odd-change mask is strictly positive at every
radius inside the unit circle. The resulting obstruction can force a
new active divisor from a prescribed initial segment alone, independently
of the length, its prime factors and their exponents. The derivative at
radius one is an exact sum of squares. A second moment identity measures
the failure of the next row to have sign coefficients. We also give a
[criterion using translates](#averaging-translates) and an
[example separating the tests](#an-infinite-family-separating-the-tests).
These restrictions do not show that every word has a first block.

## Notation and input

Use the divisor coordinates, reflection and flatness lemma of Kevin
Fathi, [*Prime Blocks and Additive Divisor Obstructions in Cyclotomic
Littlewood Polynomials*](https://doi.org/10.5281/zenodo.24850536),
Sections 1–2, in particular Lemma 2.2 and Theorems 2.1 and 2.3.
We use the December 2026 deposit. Fathi's companion also discusses a
radial arithmetic–geometric mean test on the bottom word. Here we
compare one boundary with its opposite using their **signed inner
product**.

Let $`P`$ be cyclotomic of even length $`N=2m=2^t M`$, with $`M`$
odd, and normalize its constant and linear coefficients to one.
Write

```math
\begin{aligned}
D(x)&=(1-x)P(x)=C(x^2)U(x),\qquad C(y)=(1-y)Q(y),
\\ U(x)&=\prod_{e\mid M}\left(\frac{1-x^e}{1+x^e}\right)^{\lambda_e},
\qquad D(x)D(-x)=C(x^2)^2 .
\end{aligned}
```

The exponents are integers. The polynomial $`C`$ has degree $`m`$,
constant term one, leading coefficient a sign, and all interior
coefficients zero or $`\pm2`$. The $`m`$ coefficients of $`Q`$
are odd integers. Put $`d_j=[x^j]D`$ and $`c_j=[y^j]C`$. Define
the periodic bit and its **integer** divisor coefficients by

```math
w(n)=\left(\sum_{e\mid(n,M)}\lambda_e\right)\bmod 2
     =\sum_{e\mid(n,M)} h_e,\qquad w(n)\in\{0,1\}.
```

The last equality defines $`h_e`$ by ordinary Möbius inversion.
At odd interior positions $`w`$ records changes in the coefficients
of $`P`$. An odd divisor is **active** if its exponent is odd,
equivalently if $`h_e`$ is odd.

Throughout assume $`w(0)=0`$ and $`w`$ is nonzero. This includes
every shortest counterexample. Indeed, odd lengths are settled,
odd parity gives a first block by Fathi's Theorem 2.3, and in the
absence of odd changes the coefficients come in equal pairs. A
constant first block of length $`g\gt1`$ gives the factorization
$`P(x)=G_g(x)R(x^g)`$ with $`G_g=1+x+\cdots+x^{g-1}`$ and a shorter
cyclotomic sign polynomial $`R`$. Any composite block splits into
prime blocks.

Flatness and the floor formula give, including both endpoints,

```math
d_n^2=4w(n)+
\begin{cases}c_{n/2}^2&2\mid n,\\0&2\nmid n.\end{cases}
\tag{1}
```

In fact the jump bit at $`2j`$ is the exclusive or of $`w(j)`$
and the change bit in the signs representing $`Q`$ modulo four.
These two bits are disjoint by Lemma 2.2, and $`w(2j)=w(j)`$.

## The radial inequality

**Theorem 1.** For every real $`0\lt q\lt1`$,

```math
\Psi(q)=\sum_{n\ge1}(-1)^{n-1}w(n)q^n
       =\sum_{e\mid M}h_e\frac{q^e}{1+q^e}\gt0.
\tag{2}
```

Equivalently, $`\sum_{e\mid M}h_e\tanh(eu/2)\lt0`$ for every
$`u\gt0`$, since $`q=\exp(-u)`$ and $`\sum h_e=0`$.

**Proof.** Put $`x=\sqrt q\exp(i\theta)`$, and use $`\mathbb E`$
for normalized angular integration. Then

```math
\begin{aligned}
0&\le \mathbb E\left[|D(x)D(-x)|
       -\Re\big(D(x)\overline{D(-x)}\big)\right]
 \\ &=\sum_{j=0}^m c_j^2q^{2j}
      -\sum_{n=0}^N(-1)^n d_n^2 q^n
 \\ &=4(1-q^N)\Psi(q).
\end{aligned}
```

The second line uses reflection and orthogonality. The last uses (1),
periodicity and $`w(N)=0`$. Expansion along multiples of odd divisors
gives (2). Equality would force $`D(x)/D(-x)=U(x)^2`$ to be real on
this circle. It is holomorphic on the closed disk of that radius,
since the zeros of $`D`$ are on the unit circle. Its imaginary part
would vanish throughout the disk, making the ratio constant. The
constant term then gives $`D(x)=D(-x)`$, impossible at an odd change.

## How far a pattern can persist

For any odd $`L\mid M`$, define $`w_L(n)=w((n,L))`$, where the inner
parentheses denote gcd. This keeps the coefficients $`h_e`$ with
$`e\mid L`$ and discards the rest. If every active divisor through
$`T`$ divides $`L`$, then $`w_L(n)=w(n)`$ through $`T`$, by the
definition modulo two. Consequently

```math
\sum_{e\mid L} h_e\frac{q^e}{1+q^e}
   \gt -\frac{q^{T+1}}{1-q}.
\tag{3}
```

Only the binary range of both masks is needed for the tail bound.

**Corollary.** Suppose $`w(L)=0`$, $`h_L\gt0`$, and

```math
\sum_{\substack{e\mid L\\e\lt L}}e|h_e|\le \tfrac12 Lh_L.
\tag{4}
```

Some odd active divisor outside the divisors of $`L`$ is at most
$`\lceil L\log(16L)\rceil`$.

**Proof.** Take $`q=\exp(-1/L)`$ and $`T=\lceil L\log(16L)\rceil`$.
The left side of (3) equals
$`-\tfrac12\sum_{e\mid L}h_e\tanh(e/(2L))`$.
The sum without the factor $`-1/2`$ is greater than
$`(2/5-1/4)h_L`$ by (4), $`\tanh(1/2)\gt2/5`$, and
$`\tanh v\le v`$ for $`v\ge0`$. Thus the left side is less than
$`-3/40`$. But $`q^{T+1}/(1-q)\le L\exp(-T/L)\le1/16`$,
a contradiction to (3) if there is no such active divisor.

## Two exact moments

Write $`\|\cdot\|`$ and $`\langle\cdot,\cdot\rangle`$ for the
Euclidean norm and inner product of coefficient vectors. Put

```math
\begin{aligned}
r_n&=\sum_{e\mid(n,M)} e\lambda_e,
\\ T(y)&=C(y)\sum_{e\mid M}
 \frac{e\lambda_e\,y^{(e-1)/2}}{1-y^e}
 =C(y)\sum_{k\ge0}r_{2k+1}y^k.
\end{aligned}
```

**Theorem 2.** The series $`T`$ is an integral polynomial of degree
less than $`m`$. Moreover

```math
\|T\|^2=-m\sum_{e\mid M}e h_e,\qquad
2\langle Q,T\rangle=\|Q\|^2-m .
\tag{5}
```

In particular $`-\sum e h_e`$ is a strictly positive even integer,
and $`\langle Q,T\rangle`$ is nonnegative. It vanishes precisely
when the lower polynomial $`Q`$ has sign coefficients.

**Proof.** A dot denotes differentiation in $`\theta`$ with
$`x=\exp(i\theta)`$. On this circle $`U`$ is real because the
sum of its exponents is even and each individual factor is purely
imaginary. Away from the finitely many zeros and poles put
$`u=\log|U|`$. Then

```math
\dot u=\sum_{e\mid M}\frac{e\lambda_e}{\sin(e\theta)},
\qquad C(x^2)\dot u=2ixT(x^2).
```

Every pole of the logarithmic derivative is simple. At any zero or
pole of $`U`$, at least one of $`C(x^2)U(x)`$ and $`C(x^2)/U(x)`$
would have a pole if $`C(x^2)`$ did not vanish. Both are polynomials.
This cancels the poles of $`T`$, and the rational sum multiplying
$`C`$ tends to zero at infinity. The power series gives integrality.

Put $`C_*=C(x^2)`$. Differentiate $`C_*U`$ and $`C_*/U`$,
multiply the first derivative by the conjugate of the second, and
take real parts. The cross terms cancel, giving

```math
\Re\left(\dot D(x)\overline{\tfrac{d}{d\theta}D(-x)}\right)
      =|\dot C_*|^2-|C_*|^2\dot u^2 .
```

Averaging and using (1) gives
$`4\|T\|^2=-4\sum_{n=0}^N(-1)^n n^2 w(n)`$.
The alternating sum of $`(ek)^2`$ from $`k=0`$ to the even
integer $`N/e`$ with signs $`(-1)^k`$ is
$`(N^2+Ne)/2`$. The constant part cancels since $`\sum h_e=0`$.
This proves the first identity and also gives
$`\|T\|^2=-4m\Psi'(1)`$ using the rational expression (2).
The term from the smallest nonzero exponent of $`U`$ shows
$`T\ne0`$. Evenness follows from oddness of $`e`$.

For the second identity, put $`B(x)=(1+x)Q(x^2)`$, so that
$`P=BU`$. For a real polynomial $`V`$ let

```math
J(V)=\mathbb E\left[(-i\dot V(x))\overline{V(-x)}\right]
 =\sum_n(-1)^n n\big([x^n]V\big)^2.
```

Consecutive pairs give $`J(P)=-m`$ and
$`J(B)=-\|Q\|^2`$. Since $`U(x)\overline{U(-x)}=1`$,
the product rule and $`B(x)\overline{B(-x)}=2i\sin\theta\,|Q(x^2)|^2`$
give

```math
J(P)-J(B)=2\mathbb E\big[\sin\theta\,\dot u\,|Q(x^2)|^2\big]
=2\langle Q,T\rangle.
```

Here $`T(x^2)=Q(x^2)\sin\theta\,\dot u`$.
The final sign claim uses the odd integer coefficients of $`Q`$.

## Averaging translates

For $`d\mid M`$ let $`z_d=\sum_{d\mid e\mid M}\lambda_e`$,
and let $`s_d`$ count the interior $`j`$ with $`c_j\ne0`$
and $`d\nmid j`$. For $`0\le l\lt M`$ put

```math
T_l(y)=C(y)\sum_{k\ge0}r_{2(k-l)+1} y^k,\qquad T_0=T.
```

**Theorem 3.** Each $`T_l`$ is an integral polynomial of degree
less than $`m`$. Writing $`\varphi`$ for Euler's totient,

```math
\frac1M\sum_{l=0}^{M-1}\|T_l\|^2
 \ \ge\ \sum_{d\mid M}\varphi(d) z_d^2(m+s_d)
 \ \ge\ m\sum_{d\mid M}\varphi(d) z_d^2.
\tag{6}
```

Equality between the outer terms holds for every standard product in
our case. Conversely, that equality forces a first constant block.
In particular any shortest counterexample must satisfy

```math
\frac1M\sum_{l=0}^{M-1}\big(\|T_l\|^2-\|T_0\|^2\big)
   \gt m\left(\sum_{d\mid M}\varphi(d)z_d^2
                         +\sum_{e\mid M}e h_e\right).
\tag{7}
```

**Proof.** Summing all $`e`$th roots of unity to the power $`n`$
gives $`e`$ if $`e\mid n`$ and zero otherwise. Grouping by exact
order gives

```math
T_l(y)=\sum_{d\mid M}z_d
  \sum_{\mathop{\mathrm{ord}}(\zeta)=d}
  \zeta^{1-2l}\frac{C(y)}{1-\zeta^2 y}.
```

The poles are distinct since $`M`$ is odd. Thus polynomiality for
$`l=0`$ cancels each denominator separately when $`z_d\ne0`$.
Orthogonality in $`l`$ gives the mean on the left in (6) as

```math
\sum_{\substack{d\mid M\\ z_d\ne0}}z_d^2
   \sum_{\mathop{\mathrm{ord}}(\zeta)=d}
   \sum_{k=0}^{m-1}|p_k(\zeta)|^2,\qquad
   p_k(\zeta)=1+\sum_{j=1}^k c_j\zeta^{-2j}.
```

Fix a primitive $`d`$th root $`\zeta`$. Each prefix is an
algebraic integer congruent to one modulo two, hence nonzero.
Its mean squared modulus over all conjugates is at least one by
the integral norm and the arithmetic–geometric mean inequality.
If $`p_k\ne\pm1`$, put $`b=(p_k-1)/2`$. Both $`b`$ and $`1+b`$
are nonzero algebraic integers, so the mean is at least three by

```math
|p_k|^2=2|b|^2+2|1+b|^2-1.
```

At each of the $`s_d`$ positions, $`p_{j-1}`$ and $`p_j`$
cannot both be signs, as their difference up to sign is
$`2\zeta^{-2j}`$ and $`d`$ is odd. Each exceptional prefix
can account for at most two positions. This proves (6).

In case of equality between the outer terms, every $`d`$ with
$`z_d\ne0`$ divides every occupied lower degree. The least common
multiple of these $`d`$ is the least common multiple of the $`e`$
with $`\lambda_e\ne0`$, by inversion over multiples. In particular
the first odd jump $`a=\min\{e:\lambda_e\ne0\}\gt1`$ divides
each such lower degree. If there is an odd jump $`b`$ off the
$`a`$-grid, take the first. There can be no even off-grid jump
below $`2b`$ by (1), since the odd part of its half would jump.
The coefficient of $`x^{a+b}`$ in $`D(x)D(-x)`$ is then
$`-2d_a d_b\ne0`$, impossible for $`C(x^2)^2`$. This is the
grid argument of Fathi's Lemma on the boundary grid under a norm.
Thus $`D`$ is supported on multiples of $`a`$, giving the block.

Conversely, in a standard product split at the first binary digit,

```math
P(x)=S(x)(1+\epsilon x^p)V(x^{2p})
```

with $`p`$ odd, $`S`$ the initial product of length $`p`$, and
$`V`$ a sign polynomial. Then $`S(x)S(-x)=G_p(x^2)`$ by pairing
each odd prime digit with its opposite. Hence
$`Q(y)=G_p(y)V(y^p)`$, and
$`U(x)=(1-x)S(x)/(1-\epsilon x^p)`$.
Replacing a positive odd digit of length $`b`$ at stride $`j`$ by
a negative one multiplies the product by $`F_j/F_{bj}`$, where
$`F_i=(1-x^i)/(1+x^i)`$. The final choice of $`\epsilon`$ only
changes the exponent at $`p`$. Thus every $`d`$ with $`z_d\ne0`$
divides $`p`$. At these orders all the prefixes above are signs
because $`C(y)=(1-y^p)V(y^p)`$. This proves equality.

## An infinite family separating the tests

Take pairwise coprime odd $`a,b,c\ge11`$, put $`L=abc`$, choose
an odd multiple $`u`$ of $`L`$ larger than
$`\lceil L\log(16L)\rceil`$, and take $`M=3u`$.
Prescribe the active odd divisors to be exactly

```math
a,\ b,\ c,\ L,\ u,\ 3u .
```

The bit is the parity of divisibility by these six numbers.
It vanishes at $`M`$. Its integer coefficients are one at
$`a,b,c`$, minus two at $`ab,ac,bc`$, three at $`L`$, one
at $`u`$ and minus one at $`3u`$. Indeed the parity of the first
three divisibilities has coefficient four at their common multiple,
and the fourth removes one there. The last two toggle an initially
zero bit on multiples of $`u`$.

The sum on the left in (4), divided by $`L`$, is at most
$`3/121+6/11\lt3/2`$. The corollary therefore excludes this mask
at every binary height. Yet $`\sum e h_e\le (9/2)L-2u\lt0`$.
Thus checking just the sign of the moment at one misses these masks.
This comparison is between necessary tests on candidate masks and
does not assert that they survive other known obstructions.
The same corollary allows arbitrary later changes if the parity at
zero stays even and no new active divisor occurs through the bound.

## Verification and scope

The [exact arithmetic check](check.py) constructs standard products
from their digits, extracts the lower row by an integral square root,
and obtains the odd traces independently by Newton's recurrence.
It compares the moments, the translated norms and the finite rational
form of the radial identity. It also checks rejected masks at rational
radii. Run `python3 -I -B check.py` in this directory. The identities
above have written proofs. The computation checks the formulas on
examples and gives no finite reduction of the original conjecture.

Codex-assisted research note. The [source and prior-work
screen](https://github.com/1337isnot1337/solved-conjectures/issues/58#issuecomment-7649499225)
is bounded. No independent review or Lean verification.
