# A positive fraction of the lowest coefficients of Boros–Moll Hankel minors

Unreviewed research argument for [#101](https://github.com/1337isnot1337/solved-conjectures/issues/101), 12 December 2026. The [source question P1.6](https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html) asks for all coefficients. This and the [upper range](upper-layers.md) leave a gap. Neither draft has had independent review or Lean verification.

For two increasing lists of nonnegative integers of length $m$, write $N$ for the sum of all their entries and $D(y)$ for the minor of $B_{i+j}(1+y)$, in the [existing normalization](README.md). For all sufficiently large $N$, uniformly in the lists, the coefficients of orders $0$ through $\lfloor N/10000\rfloor$ are strictly positive.

## A positive integral with moving nodes

Let $\mu$ be the compact probability measure for the moments $B_n(1)$ from the matrix integral in the existing note. Its support ends at $R=16/3$, and it dominates a positive constant times uniform probability on $[0,R]$. Here are details. The generating function in that note gives the Cauchy transform
```math
 S(z)=\frac{1}{z\sqrt{1-4/z}\sqrt{2\sqrt{1-4/z}-1}},
```
with branches from positive infinity. It is real analytic above $R$. On $(4,R)$ the density from Stieltjes inversion is
```math
 \frac{1}{\pi x a\sqrt{1-2a}},\qquad a=\sqrt{1-4/x}.
```
On $(0,4)$ it is
```math
 \frac{\Re(-1+2ib)^{-1/2}}{\pi x b},\qquad b=\sqrt{4/x-1},
```
where the real part is positive. At $4$ from below the numerator is asymptotic to $b$, and at zero it is asymptotic to $1/(2\sqrt b)$. Thus the density has a positive lower bound. These formulas only require inversion on compact subintervals away from the endpoints.

Set
```math
 P_x(y)=1-(1-x/4)(2y-y^2),\quad X_x(y)=\frac{x(1+y)}{P_x(y)},\quad W_x(y)=\frac{\sqrt{1-y^2}}{P_x(y)}.
```
Then $`B_n(1+y)=\int X_x(y)^n W_x(y)\,d\mu(x)`$ near zero. Indeed the proposed moments have the right initial values and satisfy the [differential recurrence](README.md#differential-recurrence) since
```math
 2(1-y^2)X'=X(6+2y-X),\qquad
 2(1-y^2)W'=W(4+2y-X).
```
The recurrence determines successive Taylor layers simultaneously for every $n$. The denominators are nonzero for $\lvert y\rvert\lt1$ since they factor as $(1-\lambda_+y)(1-\lambda_-y)$ with $\lambda_\pm=a\pm\sqrt{a^2-a}$ and $a=1-x/4\in[-1/3,1]$, so both moduli are at most one.

By expanding the determinants under the integral, $D(y)$ is the integral with product weights $W$ of the two alternants evaluated at the moving nodes, divided by $m!$. The alternant product is a nonnegative homogeneous polynomial on the nonnegative orthant, equal to the squared Vandermonde times a product of two Schur polynomials. The latter product has nonnegative monomial coefficients. In particular $D(0)>0$. Expand only that Schur product and normalize the resulting measure on nodes and monomials at zero. For a monomial of exponents $b_i$ we have $\sum b_i=N-m(m-1)$. Taking differences of the moving nodes gives
```math
 \frac{D(y)}{D(0)}=\mathbb E H(y),\qquad
 H(y)=(1+y)^N(1-y)^{2m(m-1)}(1-y^2)^{m/2}
 \prod_i P_{x_i}(y)^{-(2m-1+b_i)}.
```
Indeed the difference of nodes is multiplied by $(1+y)(1-y)^2/(P_{x_i}P_{x_j})$.

## Excluding small slopes

For $N\ge2$, the coefficients $l_j$ of $yH'/H$ have absolute value at most $10N$ by the linear factorizations above. The sum of the denominator exponents before factoring is $N+m^2$, and $m^2\le 2N$. Take $u=1/50$. The transported nodes at $-u$ increase from zero to $R/(1+u/3)$. Their weighted law is a probability by the zeroth moment. After rescaling back to $[0,R]$, this law integrates any nonnegative polynomial of degree at most $N$ to at most $C(N+1)^2$ times its integral against $\mu$, for an absolute $C$. Indeed on an interval the supremum of such a polynomial is at most $(N+1)^2$ times its uniform average by expanding in Legendre polynomials bounded by one and summing $2j+1$. Apply this bound one variable at a time to the nonnegative alternant product, using homogeneity.
```math
 \mathbb E H(-u)\le [C(N+1)^2]^m (1+u/3)^{-N}.
```
On $l_1\le N/8$, the logarithmic series gives
```math
 \log H(-u)\ge -Nu/8-5Nu^2/(1-u).
```
Since $\log(1+u/3)-u/8-5u^2/(1-u)>1/500$ and $m=O(\sqrt N)$, this event has probability at most $\exp(-N/1000)$ for all sufficiently large $N$.

## Coefficients

Write $h_k=[y^k]H(y)$. Off that exceptional event, $h_k\ge N h_{k-1}/(16k)$ for $1\le k\le N/10000$. Indeed $h_0=1$ and
```math
 k h_k= l_1 h_{k-1}+\sum_{j=2}^k l_j h_{k-j}.
```
Inductively the sum has magnitude at most $10N h_{k-1}\sum_{a\ge1}(16/10000)^a\lt N h_{k-1}/16$. On the exceptional event the same recurrence majorized by $(1-y)^{-10N}$ gives $\lvert h_k\rvert\le (11N)^k/k!$ in this range. The ratio of this bound to the good lower bound is at most $176^k$. Since $\log(176)/10000\lt1/1000$, the expectation is strictly positive for all sufficiently large $N$, as claimed.
