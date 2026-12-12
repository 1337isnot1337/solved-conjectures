# Distribution estimates toward the dominant-prime preimage problem

**Incomplete research draft for [Erdős 955](https://www.erdosproblems.com/955) and [issue 47](https://github.com/1337isnot1337/solved-conjectures/issues/47).** The last large-divisor collision sum is missing. The distribution and sieve arguments below have not been independently checked. No new density bound is claimed.

**Target.** Write $s(n)=\sigma(n)-n$.
The goal is to prove, for every set $A$ of positive integers of natural density zero,

```math
 \#\{n\le X:P^+(n)>\sqrt n,\ s(n)\in A\}=o(X).
```

There is no restriction on the second or subsequent prime factors.
This would cover density $\log 2$ of the inputs, by Mertens' theorem. The
[small-cofactor theorem](../../results/erdos-granville-pomerance-spiro/SMALL-COFACTOR.md) on the opposite side
of the square root is disjoint. The full conjecture remains open.

## Setup and the new estimate

We use the small-modulus calculation and the sieve for the largest
two prime variables in a collision from [the earlier proof](../../results/erdos-granville-pomerance-spiro/PROOF.md).
Here and below $p$ is the largest prime of one input and $p'$ that of
a second. Write $n=pm$, $m=q\ell$ with $q=P^+(m)$.
Given any small permissible loss in upper density, restrict to
$X/2\lt n\le X$, $p\ge X^{1/2+\beta}$, with at least six more prime
divisors above $X^\beta$, for some sufficiently small fixed $\beta>0$.
For the first restriction the cost is $O(\beta)+o(1)$ by Mertens.
For the second, count primes in $(X^\beta,X^{1/4}]$ by the second
moment on integers up to $X$. Their mean tends to $\log(1/(4\beta))$
and variance is at most the mean plus $o(1)$. Discard inputs
divisible by a prime square above $Y^2$ with prime above $Y$, where

```math
 L=\log\log X,\qquad Y=y(X^\beta),\qquad
 y(t)=\log\log t/\log\log\log t.
```

Retain the small-prime conditions of the earlier proof, on
$n,m,\ell$, with $d=n_Y\le\log X$. In particular

```math
 d=m_Y=s(m)_Y=\gcd(m,\sigma(m))=s(n)_Y,
 \qquad s(m)\asymp m,\qquad s(m)/\varphi(s(m))\ll1.
```

Here subscripts denote smooth parts. As there, a collision
$s(n)=s(n')$ has the same $d$ on both sides. Put $b=\sigma(m)$,
$R=s(m)/d$, $h=\gcd(R,R')$. Then $dh\mid m-m'$ and all primes
of $h$ exceed $Y$. Exclude the diagonal, so $b\ne b'$ by the
size of $p,p'$. The sieve for $p,p'$ bounds the number for fixed
$m,m'$ by

```math
 \ll \frac X{(\log X)^2}\frac{dh}{mm'}\frac D{\varphi(D)},
 \qquad D=(R/h)(R'/h)\frac{|b-b'|}{dh}.
```

For $h\le X^\gamma$ take, for example, $\gamma=3\beta/4$.
The small and intermediate modulus argument of the earlier proof
applies directly since the prime after $q$ exceeds $X^\beta$ and
$\gamma\lt\beta$. For $X^\gamma\lt h\le qq'X^{-\beta/2}$ the
large-modulus determinant argument there already gives a power
saving. Indeed its four terms are $1/h,1/Q,1/Q',h/(QQ')$
in dyadic blocks, and each is $O(X^{-\beta/2})$ here.
The zero determinant argument there is unchanged.

Thus it suffices to handle

```math
 h>qq'X^{-\beta/2},\qquad h>X^{\beta/2}\max(q,q').
```

It remains to show that for these pairs the sum of $dhD/(mm'\varphi(D))$
is $o((\log X)^2)$ after discarding an arbitrarily small upper
proportion of inputs. We will orient pairs and sum first over $m'$
for a given $m$ and a divisor $h$ of $R$. The outer sum
$\sum_m1/m$ is $O(\log X)$, so our budget for the inner sum,
including all admissible divisors $h$, is $o(\log X)$ with weight
$dhD/(m'\varphi(D))$.

## Two distribution tools

Write $\omega_I(v)$ for the number of distinct prime divisors of
$v$ in $I$. Put $\Delta_w(v)$ equal to the maximum number of divisors
of $v$ whose logarithms are in an interval of length $w$.
We use the [de la Bretèche–Tenenbaum normal-order upper bound](https://tenenb.perso.math.cnrs.fr/PPP/2maj-Delta.pdf)
for $\Delta_1$, with exponent $0.62$ (the threshold there is
about $0.61025$). Changing the convention on endpoints at most
doubles the bound.

**Transfer of divisor concentration.** After a further arbitrarily
small loss of inputs we may require

```math
 \tau(R)\le e^{0.71L},\qquad \Delta_1(R)\le L^{0.62}.
```

For any fixed finite list of scales $v$ with
$0.04L\le v\le L^{12}$ we may also require

```math
 \Delta_v(R_{>e^v})\le L^{0.62},
 \qquad \omega_{(Y,e^v]}(R)=(1+o(1))\log v,
```

where the first subscript on $R$ in this display denotes the part
with prime factors above $e^v$. Errors $o(1)$ in typical counts
mean quantities tending to zero in probability. We can fix a
sufficiently small tolerance in each use. The factors of $R$ below
$e^{L^{12}}$ are squarefree on retained inputs.

Here is a proof of the transfer. Average over $q$ in dyadic ranges
$[Q,2Q)$ keeping $\ell$ fixed, so

```math
 R=(s(\ell)/d)q+\sigma(\ell)/d.
```

The coefficients are coprime. The sum of reciprocal primes above
$Y$ dividing either coefficient is bounded. For the first this
follows by imposing the earlier $s(t)/\varphi(s(t))$ bound also
for $t=\ell$. For the second, we may impose $\omega(\sigma(n))\le L^4$. Indeed the mean contribution from primes is bounded by
$\sum_{r\le X,\ r\ {\rm prime}}\omega(r+1)/r\ll L^2$ by
Brun–Titchmarsh on each dyadic block for divisors at most its square
root and the trivial bound for larger prime divisors. Higher powers
cost a bounded mean by summing $\log(r^j+1)/r^j$ for $j\ge2$.
Primes from $Y$ to $L^6$ have bounded reciprocal sum.

For $z=X^\rho$ with $\rho$ small relative to $\beta$, the probability
of a square factor with prime in $(Y,z]$ is $o(1)$ by Brun–Titchmarsh.
The expected logarithm of the product of distinct such factors is
$O(\log z)$ by the same bound. Thus the product exceeds $X^{\beta/10}$
with arbitrarily small probability on choosing $\rho$ small.
For a specified squarefree product $E\le X^{\beta/10}$ of the
prime factors in this interval, the probability of this exact pattern
is at most

```math
 \ll_\rho \frac1E\prod_{Y\lt r\le z,\ r\ {\rm prime}}(1-1/r).
```

Indeed take the unique admissible class for $q$ modulo $E$, then
sieve out $q=0$ modulo all primes up to $z$ outside $E$ and
$R=0$ modulo the additional primes in $(Y,z]$ outside $E$.
These are distinct except at the coefficient primes, whose total
loss is bounded. The factors lost for primes dividing $E$ are
bounded on imposing $R/\varphi(R)\ll1$. The standard upper-bound
sieve of dimension at most two applies since $Q/E\gg X^{0.8\beta}$
and $\rho$ can be taken arbitrarily small. This proves domination
by a constant times the independent model including each prime
with probability $1/r$. Bounds for exceptional $q$ of size
$\epsilon Q/\log Q$ transfer to exceptional inputs of size
$O_\beta(\epsilon X)$ by summing first $p\ll X/(q\ell)$ over
primes and then reciprocals of $\ell,q$. The factors beyond $z$
have bounded total multiplicity. Independent means and variances
and Mertens give the stated prime counts and divisor bound.

For clarity, the scaled concentration estimate in this model also
follows from the usual unit-scale theorem. For $v\ge1$ with
$Z=z^{1/v}\to\infty$, consider the selected primes in $(e^v,z]$
with points $(\log r)/v$. Couple these to independent primes up
to $Z$ with points $\log r$. Below 1 there are at most a bounded
number of points in the latter model. On each $[j,j+1)$, $j\ge1$,
split into $j^2$ equal bins and truncate at $\log Z$.
Replace the Bernoulli variables by Poisson variables of means $1/r$,
which costs a bounded expected number of unmatched points by
$\sum 1/r^2\lt\infty$. The mean in a bin $[a,b)$ in either
model is $\log(b/a)+O(j^{-5})$ by the prime number theorem with
its classical remainder. Endpoint errors obey the same bound.
Couple the Poisson counts by matching the smaller intensity
and leaving the excess unmatched. The expected unmatched total
is bounded, and matched points have bounded expected total
displacement by $\sum_j O(j^{-3})$. Thus with arbitrarily high
probability both totals are bounded. Every subset sum of the
matched points changes by bounded distance. The unmatched points
multiply the concentration bound by at most a bounded factor.

Finally the independent product up to $Z$ is at most $Z^B$ with
arbitrarily high probability for $B$ sufficiently large, by its
expected logarithm. For each such squarefree product $F$ the model
probability is $\ll (F\log Z)^{-1} F/\varphi(F)$. We may bound
$F/\varphi(F)$ by a fixed constant outside a small exceptional
probability, by its bounded expectation. Among integers up to
$Z^{2B+2}$, those of the form $F$ times a prime above $Z$ have
proportion $\gg_B (F\log Z)^{-1}$ by the prime number theorem.
These families are disjoint. Applying the unit-scale theorem with
exponent $0.615$ proves the independent bound, absorbing constants
into $0.62$. For $v=1$ dropping primes below $Y$ only decreases
concentration. This proves the transfer.


**A short-interval sieve.** Put $I(x)=x\log x-x+1$, $I(0)=1$.
For $w\ge0.04L$ with $w\le 2\log X$, write

```math
 J(w)=(L^{10},\exp(w/(\log w)^3)].
```

Count integer parameters of an interval of length at most $C e^w$.
Suppose two or three integral affine forms have single, distinct
roots modulo each prime in $J(w)$ except a set of primes with
reciprocal sum $o(1)$. Drop the exceptional primes. Require that the
first form avoid these remaining primes, the second have at least
$(j-o(1))\log w$ distinct such prime divisors with fixed $j\ge3$,
and, optionally, the third have at most $(x+o(1))\log w$ such
prime divisors, $0\le x\le1$. The count is at most

```math
 e^w w^{-1-I(j)-I(x)+o(1)},
```

omitting $I(x)$ without the third test. This also holds with an
extra residue condition modulo one prime $r\le e^{w/10}$ and a
factor $1/r$ on the bound, dropping that prime from the tests.

Indeed use the independent residue model for each prime, whose
possible hits of a given form have probability $1/r$ and are
disjoint at that prime. Its generating function at nonnegative
arguments $0,j,x$ is at most
$\exp((-1+j-1+x-1)\sum 1/r)$, with the last summand omitted for
two forms. Markov's inequality gives the bound since
$\sum 1/r=(1+o(1))\log w$. Near zero replace $x$ by a small
positive number and pass to the limit, or optimize at the actual
upper threshold truncated to $[0,1]$.

For the comparison with an interval, choose $B$ a sufficiently large
constant. The probability of at least $B\log w$ hits is bounded by
the sum of probabilities for prescribed hits of that size, at most
$(4e/B)^{B\log w+O(1)}$ plus an exponentially small error.
For fewer hits fix all prescribed hits, and use upper
inclusion-exclusion through the next even integer above $B\log w$
for avoidance of all others. In the independent model the total
truncation error over all such prescriptions is at most
$\exp(4\log w)(4e/B)^{B\log w+O(1)}$ by the same factorial bound.
It may be made $O(w^{-100})$ for the values $j\le5$ used below.
The number of terms is $e^{o(w)}$, since each uses $O_B(\log w)$
primes at most $\exp(w/(\log w)^3)$. Each term incurs $O(1)$ error
by the Chinese remainder theorem. The optional single extra residue
condition does not change this error.

## Conditions on the retained integers

We detail the other exceptional sets used below. All are removed
from the original inputs, before forming pairs.

* The number of prime factors of $m$ is at most $2L$ and
  $v_2(d)$ is bounded, with arbitrarily small loss. There are at
  least $0.7L$ distinct prime factors of $m$ above
  $H=\exp((\log X)^{0.2})$. For the latter count use primes from
  $H$ to $X^{1/4}$ as above, subtracting one for $p$.
* Choose $\xi>0$ small and put $E_0=(\log X)^\xi$.
  The $E_0$-smooth part of $m$ is below $(\log X)^{0.1}$ apart
  from loss $O(\xi)$ by the mean logarithm. Above $E_0$ no two
  prime factors have ratio at most 2, outside $o(X)$ inputs:
  the sum of $1/(rt)$ over primes $E_0\lt r\lt t\le2r$ is
  $O(1/\log E_0)$. In particular for any tail $u$ made up of
  such primes, $s(u)\ll u/P^-(u)$ by a geometric sum.
* For the five largest primes of $m$, the numbers $r+1$
  each have at least $(1-o(1))\log w$ distinct prime factors in
  $J(w)$, simultaneously for $0.04L\le w\le2\log X$. No two of
  them share a prime above $L^{10}$ in this range. To see the
  lower bound, apply the usual first and second moments to
  $\omega_{J(w)}(r+1)$ on **integers** $r$ in a dyadic block
  starting at $Q\gg X^\beta$, with the upper endpoint of the
  prime range replaced by the minimum of that endpoint and
  $Q^{1/10}$. For the restriction to prime $r$ one needs a
  sieve as well: use the independent residue comparison just
  proved, with the two forms $r,r+1$, and sieve $r$ further
  up to $Q^\delta$ for small fixed $\delta$. More explicitly,
  for an exact pattern of at most $B\log w$ prime factors of
  $r+1$ in $J(w)$ the product is $Q^{o(1)}$. In its residue
  class sieve $r$ up to $Q^\delta$ and sieve $r+1$ by the other
  primes of $J(w)$. The upper-bound sieve gives at most a constant
  times $Q/\log Q$ times the independent pattern probability
  with parameters $1/(\pi-1)$ at each prime $\pi$.
  The lower tail at $(1-\epsilon)\log w$ is thus
  $O_\epsilon(1/\log w)$ of the primes by the variance bound.
  Use a grid with successive $\log w$ in ratio $1+\epsilon$,
  so the exceptional fractions sum to $O_\epsilon(1/\log L)$.
  Monotonicity and then arbitrarily small $\epsilon$ suffice.
  For a shared prime use Brun–Titchmarsh twice and
  $\sum_{\pi>L^{10}}1/(\pi-1)^2=o(1)$. Transfer these exceptional
  sets to inputs by reciprocal prime sums. These arguments also
  give $\omega_{J(w)}(R)\le(1+o(1))\log w$ for the finite list
  of scales $w\le L^{12}$ used below by the transfer above.
* If $u$ is the product of the three largest primes of $m$ and
  $a=m/u$, impose $\omega(s(u))+\omega(s(a))\le L^4$.
  Indeed one can vary the largest prime of each integer, which
  is at least $X^\beta$. For the remaining cofactor $v$ use
  $s(rv)=r s(v)+\sigma(v)$, whose coefficient gcd divides $d$
  since $v$ is a unitary divisor of $m$ (meaning $(v,m/v)=1$).
  The expected number of prime factors above $Y$ is $O_\beta(L)$
  by Brun–Titchmarsh up to $X^{\beta/2}$ and a bounded number
  above. Smaller factors number at most $Y$. As before one can
  fix all other factors, enlarge each prime block, and sum
  reciprocals. For clarity, for a varying prime $r$ and cofactor
  $v$, the weight after summing $p$ is $O_\beta(X/(rv\log X))$,
  with any other displayed large primes costing bounded
  reciprocal sums.
* For the two largest primes $q,r$ of $m$, require
  $\gcd(R,q-r)\le e^{0.02L}$. Indeed put $v=m/q$. A common
  divisor divides the nonzero integer $r s(v)+\sigma(v)$.
  A prime above $X^{\beta/2}$ dividing this integer forces $q$
  into one class; there are boundedly many such primes.
  For smaller primes above $Y$ use Brun–Titchmarsh, giving an
  upper exceptional proportion controlled by the reciprocal
  sum of prime divisors of this integer above $Y$.
  To see that the latter tends to zero, write $v=rz$ and note
  that the integer is $s(z)r^2+2\sigma(z)r+\sigma(z)$.
  At primes above $Y$ this polynomial is nonzero modulo the
  prime since $\gcd(z,\sigma(z))\mid d$. Varying $r$ in its
  large prime block and applying Brun–Titchmarsh to at most two
  roots gives total $O(\sum_{\pi>Y}1/\pi^2)=o(1)$ for primes
  up to $X^{\beta/2}$. Thus in fact the gcd can be taken to be 1.
  All these averages are over enlarged prime blocks as before,
  discarding cofactors failing the gcd condition before counting.


## Missing step

The intended use of the sieve is to split the second cofactor as $m'=au$ with $u$ small relative to $h$. When $a$ and $\sigma(a)$ are units modulo $h$ and $a,u$ are coprime, the collision conditions imply $u\equiv m/a$ and $\sigma(u)\equiv m/\sigma(a)$ modulo $h$. This fixes $s(u)$ modulo $h$. One still needs to bound the number of lifts, sum over the possible factorizations and divisors with the displayed weight, and handle the boundary ranges. These steps are needed even for the restricted target.
