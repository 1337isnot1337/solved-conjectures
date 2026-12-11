# Uniform eventual unimodality for all cycle profiles

**Partial theorem toward [Kurşungöz's Conjecture 4](https://arxiv.org/pdf/2502.17117v1#page=9).**
There is an absolute $`N_0`$ such that for every $`k\ge 2`$ and all
nonnegative $`n_1,\ldots,n_k`$ of weight

```math
N=\sum_{i=1}^k i n_i\ge N_0,
```

the polynomial $`b(n_k,\ldots,n_1)`$ in Theorem 3 of that paper is unimodal
in $`q`$. Equivalently the inversion number of a flattened permutation
is unimodal **within every conjugacy class** of $`S_N`$ for all sufficiently
large $`N`$, using the convention below.

Consequently there can be only finitely many exceptional profiles after
trailing zeros are removed. The proof gives no usable cutoff. Checking
a finite list up to an unrelated bound would leave a gap, so the full
conjecture remains open here. See [sources and checks](COEFFICIENT-SOURCES.md)
and [issue #166](https://github.com/1337isnot1337/solved-conjectures/issues/166).

## 1. The recurrence and why the tails need a separate argument

Use the [cycle reduction](STRUCTURE.md) already in this project. Write
$`A`$ for the multiset of cycle lengths, $`m`$ for its size, and

```math
p=N-m=\sum_{a\in A}(a-1),\qquad [j]=1+q+\cdots+q^{j-1}.
```

All sums over cycles count repetitions unless specified otherwise.
Reversing the source polynomial gives

```math
C_A=\sum_{a\text{ distinct in }A} C_{A\setminus\{a\}}
                   \prod_{h=1}^{a-1}[N-h],\qquad C_\varnothing=1 .
\tag{1}
```

The deletion removes one occurrence. In the permutation description
write each cycle with its minimum first, sort cycles by increasing
minima and erase the parentheses. The exponent counts inversions of
the resulting word. Reversal preserves unimodality.

Call $`[j]`$ a box of length $`j`$. Dividing any polynomial used below by
its value at one makes it a probability generating function. A box adds
an independent uniform integer from $`0`$ to $`j-1`$. Multiplication by a box
preserves unimodality. Indeed the new first differences are $`c_t-c_{t-j}`$
for the old coefficients extended by zero. They are nonnegative before
the two arguments straddle a mode, then nonincreasing while they straddle
it, and nonpositive afterwards.

We will prove a local limit theorem for the central first and second
differences, also after multiplication by extra boxes. Local information
alone would allow a second peak far from the center. For $`N`$ at most
polynomial in $`p`$, we rule this out by descending (1) from a putative
counterexample. **Keep** the boxes from previous steps. If their
largest member is too large, discard it. A product that fails to be
unimodal still fails when such a factor is removed. A decrease in a
sum of squares pays for each discard. The descent must end while the
number of factors is still large.

When the number of singleton cycles is very large, a different argument
uses a continuous log-concave density. We compare first differences with
its derivative by counting lattice points on two faces. A relative
error bound is important here since some of the coefficients are very
small.

## 2. Conditional boxes and the central estimate

Treat all cycles as distinguishable when sampling an order. Give a cycle
$`i`$ of length $`a_i`$ an independent key $`U_i`$ with
$`\Pr(U_i\le u)=u^{a_i}`$ on $`[0,1]`$. Delete the cycles in decreasing key
order. The negative logarithms are independent exponential clocks of
rates $`a_i`$, so the probability of each next deletion is proportional to
its length. In particular the first deletion has length $`a`$ with
probability $`a n_a/N`$. This is exactly the normalized weight of its term
in (1), by $`C_A(1)=N!/\prod_i(i^{n_i} n_i!)`$.

Conditionally on the order the score $`X_A`$ with polynomial $`C_A`$ after
normalization is a sum of $`p`$ independent uniforms with the lengths
from (1). These lengths are the integers from $`1`$ to $`N`$ except for
the remaining totals just **before** each deletion. Write $`D,V`$ for
the conditional mean and variance.

Here and below $`\asymp`$ denotes upper and lower bounds by positive
absolute constants. We allow extra independent boxes with lengths in a
list $`L`$, all at least $`\max(2,N)`$. Set

```math
S=pN^2+\sum_{\ell\in L}\ell^2,\qquad
M=\max(\{N,1\}\cup L).
```

**Central estimate.** Suppose $`S\to\infty`$ and $`M=o(\sqrt S)`$. If
$`P(t)`$ is the normalized coefficient sequence of
$`C_A\prod_{\ell\in L}[\ell]`$, with mean $`\mu`$ and variance $`\sigma^2`$,
then $`\sigma^2\asymp S`$ and for $`j=0,1,2`$,

```math
\sup_{t\in\mathbb Z}
\left|\sigma^{j+1}\nabla^j P(t)-
  \phi^{(j)}\left(\frac{t-\mu}{\sigma}\right)\right|\longrightarrow 0,
\tag{2}
```

where $`\nabla P(t)=P(t)-P(t-1)`$ and $`\phi`$ is the standard normal
density. This assertion is along every such sequence of profiles and
lists.

### 2.1. Conditional sizes and fluctuations

We first treat $`p\to\infty`$. With probability $`1-O(e^{-c p})`$ at least
$`c p`$ box lengths are at least $`c N`$, with $`c\gt 0`$ an absolute constant
that may decrease between occurrences. For $`p\ge N/4`$ this follows from
distinctness. Otherwise there are at least $`N-2p\gt N/2`$ singleton cycles.
With the stated probability at least $`N/8`$ of them have key below
$`1/2`$. Also, on writing $`d_i=a_i-1`$,

```math
Z=\sum_{i:d_i\gt 0}d_i 1_{\{U_i\le 1/2\}}
```

is at most $`p/2`$ except with exponentially small probability. Indeed
the logarithm of $`\mathbb E e^{sZ}`$ is at most

```math
\sum_{i:d_i\gt 0}2^{-d_i-1}(e^{sd_i}-1)
 \le sp/3
```

for a sufficiently small fixed $`s\gt 0`$, by
$`e^{sd}-1\le sd e^{sd}`$. The singleton bound is the elementary binomial
Chernoff bound. Each box of the earlier nontrivial cycles has length
at least the number of these remaining singletons. It follows from the
uniform variance $`(j^2-1)/12`$ that $`\mathbb E V\asymp pN^2`$.

We will also use

```math
\mathop{\mathrm{Var}} V=O(pN^4).
\tag{3}
```

Here is a bounded resampling calculation. Swapping adjacent cycles of
lengths $`a,b`$ changes one omitted total by $`|a-b|`$, and changes $`V`$
by at most $`N|a-b|`$. Resampling $`U_i`$ therefore changes $`V`$ by at most
$`N`$ times the sum of $`|a_i-a_j|`$ over crossed cycles. For a singleton
this sum is at most $`p`$. For a nonsingleton it is at most
$`N+a_i H_i`$ with $`H_i`$ the number crossed. Put $`E_i=-a_i\log U_i`$
and use a prime for its new value. Given these two values, the crossing
indicators are independent, with probabilities at most
$`a_j(E_i+E_i')/a_i`$. Thus

```math
\mathbb E(a_i H_i)^2=O(a_iN+N^2)=O(N^2)
```

by the first two moments of rate-one exponentials. There are at most
$`p`$ nonsingleton cycles. Summing the squared change bounds gives (3)
by the variance inequality for independent resampling (Efron–Stein).

### 2.2. The random conditional mean

Within-cycle contributions to $`D`$ are deterministic. A pair of lengths
$`a_i,a_j`$ contributes $`(a_i-1)a_j/2`$ when $`i`$ goes first and
$`(a_j-1)a_i/2`$ otherwise. Hence

```math
D-\mathbb E D=\frac12\sum_{i\lt j}(a_i-a_j)
\left(1_{\{U_i\gt U_j\}}-\frac{a_i}{a_i+a_j}\right).
\tag{4}
```

Subtract from each centered pair term its two conditional expectations
given one key. The remainders have conditional mean zero given either
key, so different pair remainders are orthogonal, also for pairs sharing
a key. They are orthogonal to all single-key functions. Their sum has
variance at most

```math
\frac14\sum_{\substack{i\lt j\\a_i\ne a_j}}
      \frac{(a_i-a_j)^2a_i a_j}{(a_i+a_j)^2}
 \le \frac14\sum_{\substack{i\lt j\\a_i\ne a_j}} a_i a_j
 =O(pN),
```

since the total length of nonsingleton cycles is at most $`2p`$.
The remaining sum consists of independent centered variables

```math
Y_i=\frac12\sum_{j\ne i}(a_i-a_j)
     \left(U_i^{a_j}-\frac{a_i}{a_i+a_j}\right).
```

For a singleton $`|Y_i|\le p`$. For the other cycles
$`|Y_i|\le C N(1+E_i)`$, by bounding the $`a_j`$ part trivially and using
$`a_i(1-U_i^{a_j})\le a_j E_i`$ for the $`a_i`$ part, also in expectation.
Consequently for $`h=2,3`$,

```math
\sum_i\mathbb E|Y_i|^h=O(pN^h).
\tag{5}
```

In particular $`\mathop{\mathrm{Var}}D=O(pN^2)`$. The upper bounds on the
mean fluctuations and on $`V`$ also hold for bounded $`p`$.

### 2.3. Small frequencies

By total variance,
```math
\sigma^2=\mathbb E V+\mathop{\mathrm{Var}}D+
             \sum_{\ell\in L}(\ell^2-1)/12\asymp S.
```

For this estimate if $`p`$ is bounded we simply use $`pN^2=o(S)`$.
We can reason along subsequences on which $`p`$ is bounded or tends to
infinity.

At frequency $`\theta=x/\sigma`$ for fixed real $`x`$, each centered
length-$`b`$ uniform has log characteristic function
$`-(b^2-1)\theta^2/24+O(b^4\theta^4)`$. The sum of errors, including the
external boxes, is $`O(M^2 S\theta^4)=o(1)`$. For the internal boxes
(3) allows replacing $`V`$ by its expectation in the exponential with
$`o(1)`$ error in mean, since $`\sqrt p N^2/S=o(1)`$ for $`p\to\infty`$.
For bounded $`p`$ their entire variance is negligible.

The centered conditional mean contributes a characteristic function
$`\exp(-\theta^2\mathop{\mathrm{Var}}D/2)+o(1)`$. Indeed the remainder
in Section 2.2 has negligible variance relative to $`S`$. For the
independent $`Y_i`$ use the second-order expansion with total third-moment
error $`O(pN^3|\theta|^3)=o(1)`$ from (5). The largest individual scaled
variance is $`O(N^2/S)=o(1)`$, so the product has the asserted exponential
form. Together these give pointwise convergence of the standardized
characteristic function to $`e^{-x^2/2}`$.

### 2.4. High frequencies, including very large numbers of singletons

For $`|\theta|\le\pi`$ and a box of length $`b\ge 2`$ the characteristic
function is bounded in modulus by

```math
\left|\frac{\sin(b\theta/2)}{b\sin(\theta/2)}\right|
\le \exp(-c\min(b^2\theta^2,1)),
\qquad
\left|\frac{\sin(b\theta/2)}{b\sin(\theta/2)}\right|
\le \frac{\pi}{b|\theta|}.
\tag{6}
```

For the first inequality use the Taylor bound at zero, the second
inequality for $`b|\theta|\ge 2\pi`$, and a uniform gap from one in between.
For bounded lengths this gap follows by compactness, and for lengths
tending to infinity by the limiting sinc function on a compact set away
from zero. Combining the two bounds gives
$`(1+b^2\theta^2)^{-c}`$ after decreasing $`c`$.

For the internal law with $`p\to\infty`$, Section 2.1 and (6) give

```math
|\mathbb E e^{i\theta X_A}|
\le C\exp(-c p\min(N^2\theta^2,1)).
```

We need a decaying bound even when $`N|\theta|`$ is arbitrarily large.
For this, average first over **uniform** orders of the distinguishable
cycles. The conditional box lengths $`b_1,\ldots,b_p`$ weight each such
order by $`\prod_j b_j`$ when passing to the actual order law. This follows
by expanding (1) and evaluating at one. The multiplicity of each length
order from distinguishing equal cycles is constant. Thus (6) gives

```math
|\mathbb E e^{i\theta X_A}|
\le \frac{(\pi/|\theta|)^p}
         {\mathbb E_{\rm unif}\prod_j b_j}
\le \left(\frac{2\pi e}{N|\theta|}\right)^p.
```

Indeed for $`p\ge N/2`$ the product is at least $`p!`$. Otherwise each
individual box has length at least its cycle's position counted from
the end of the order. This position is uniform from $`1`$ to $`m\gt N/2`$.
Apply Jensen's inequality to the sum of logarithms, using
$`\log(m!)/m\ge\log m-1`$.

Combining the last two bounds, splitting at $`N|\theta|=4\pi e`$, gives
$`C(1+N^2\theta^2)^{-cp}`$. By concavity of $`u\mapsto\log(1+u\theta^2)`$
between zero and $`M^2`$, the modulus for the whole polynomial is at most

```math
C(1+M^2\theta^2)^{-c S/M^2}.
```

When $`p`$ is bounded, apply the external bounds alone and decrease $`c`$,
since the external sum of squares is then asymptotic to $`S`$.

At $`\theta=x/\sigma`$ these bounds have an integrable majorant even
after multiplication by $`1+x^2`$. Indeed $`S/M^2\to\infty`$, and
$`(1+y/h)^h`$ is increasing in $`h\gt 0`$ for fixed $`y\ge0`$, so one can
use any sufficiently large fixed lower bound on $`S/M^2`$.
In Fourier inversion, $`\nabla^j`$ supplies the factor
$`(1-e^{i\theta})^j`$. After scaling it converges to $`(-ix)^j`$ and is
bounded in modulus by $`|x|^j`$. Dominated convergence in the inverse
integral, with the phase of modulus one for the point being evaluated,
now proves (2) uniformly.

## 3. Descent for polynomially bounded weight

Fix any finite $`B\ge1`$. Suppose there are counterexamples with
$`p=P\to\infty`$ and original weight $`N_*\le P^B`$. At a general step
the current nonunimodal polynomial has the form

```math
C_A\prod_{\ell\in L}[\ell]
```

as in Section 2. Initially $`L`$ is empty. With $`S`$ calculated at the
current step, do the following.

1. If some $`\ell\in L`$ satisfies $`\ell^2\gt S/\sqrt P`$, drop that box.
   Nonunimodality persists by Section 1.
2. Otherwise use (1), keeping the external boxes. We show there must
   be a nonunimodal summand, which is the next polynomial.

In step 2 deletion of $`a`$ adds $`a-1`$ boxes of lengths from $`N-a+1`$
to $`N-1`$. If $`N=a`$ the residual profile is empty and a length-one
factor is immaterial. A transition to a nonunimodal summand necessarily
leaves a nonempty profile with positive excess, since products of boxes
are unimodal. Thus retained boxes always have length at least two and
at least the remaining weight.

The quantity $`S`$ never increases. In step 2 replace $`pN^2`$ by
$`(p-a+1)(N-a)^2`$ and the new box squares, each at most $`N^2`$.
In step 1 the remaining fraction of $`S`$ is less than $`1-1/\sqrt P`$.
Since $`S`$ starts at most $`P^{2B+1}`$ and remains at least one, there
are $`O_B(\sqrt P\log P)=o(P)`$ drops. Hence throughout the descent

```math
p+|L|=P-o(P),
```

because the second step preserves this count. In particular
$`N^2/S\le 1/(p+|L|)`$ and in step 2 we have $`M=o(\sqrt S)`$.

To justify step 2, each summand has a sum of squares comparable to
$`S`$. For $`a\le N/2`$ the internal replacement and the new boxes together
give at least $`pN^2/4`$. For $`a\gt N/2`$ and large $`N`$, already the first
$`\lfloor N/4\rfloor`$ new boxes give a constant times $`N^3`$. For bounded
$`N`$ the old external boxes dominate as $`P\to\infty`$. These estimates
also cover the empty residual profile, omitting a trivial length-one box.

Each summand's mean differs from the parent mean by at most $`N/2`$.
Conditioning on the first cycle being the specified one leaves the
relative order of the rest with its original law, by the exponential
clocks. For a pair with the selected length $`a`$ and another length $`b`$,
the change in expected contribution is

```math
\frac{a-b}{2}\frac{b}{a+b},
```

by (4). Summing absolute values proves the bound.

All summands therefore satisfy (2) with standard deviations comparable
to $`\sqrt S`$ and means within $`o(\sqrt S)`$ of the parent mean $`\mu`$.
For some fixed small $`\delta\gt 0`$ take integer endpoints nearest
$`\mu\pm\delta\sqrt S`$. Every summand has positive first difference
at the left endpoint and negative first difference at the right endpoint.
It has strictly negative second difference between them, including the
endpoints, since $`\phi''\lt 0`$ on $`(-1,1)`$. These statements hold uniformly
for large $`P`$. Otherwise choose a sequence of violating steps and
summands and apply (2) to that sequence. If all summands were unimodal,
their first differences would also have the required weak signs outside
these endpoints. Summing would then give a unimodal parent. This proves
step 2.

The descent cannot continue indefinitely. Deletions decrease $`N`$ and
there are finitely many drops, yet we never reach a product of boxes.
This proves the theorem in this range for every fixed $`B`$.

## 4. A continuous model when singleton cycles abound

Let $`r`$ be the number of nonsingleton cycles, now indexed by
$`i=1,\ldots,r`$, and set $`d_i=a_i-1\ge1`$ for those cycles.
Thus $`\sum d_i=p`$. Use distinguishable nonsingletons in (1), multiplying
the polynomial by the harmless constant $`\prod_{a\ge2}n_a!`$, and denote
its coefficients by $`g_t`$. Give these cycles distinct slots
$`j_i\in\{1,\ldots,m\}`$ in the order read **backwards**. The singletons
fill unused slots. The box lengths of cycle $`i`$ are

```math
b_{i,h}=j_i+\sum_{j_l\lt j_i}d_l+h-1,\qquad 1\le h\le d_i .
\tag{7}
```

In particular $`0\le b_{i,h}-j_i\le p-1`$.
The coefficient $`g_t`$ counts these assignments and integer vectors
$`0\le z_{i,h}\lt  b_{i,h}`$ of sum $`t`$.

Ignore collisions and scale by $`m`$. The limiting polytope has coordinates
$`u_i,x_{i,h}`$ satisfying

```math
0\le u_i\le 1,\qquad 0\le x_{i,h}\le u_i .
\tag{8}
```

Write $`f(s)`$ for the volume density of $`\sum x_{i,h}`$ at $`s`$, with
unnormalized Lebesgue measure on (8). Volumes on a sum slice are taken
in coordinates eliminating one of the summed variables. This convention
has Jacobian one when integrating in $`s`$. The density is positive on
$`(0,p)`$ and log-concave by Brunn–Minkowski on parallel sections. Write
$`f_0=f/\int f`$. To draw the sum from $`f_0`$, choose independent $`U_i`$
with distribution function $`u^{a_i}`$, then for each $`i`$ take $`d_i`$
independent uniform coordinates in $`[0,U_i]`$. These are the conditional
laws obtained by integrating the volume in (8).

We first record a derivative comparison. Fix one of the $`p`$ coordinates,
say $`x_1`$ in cycle $`b`$, suppressing double indices when convenient.
Define $`F_0(s),F_1(s)`$ by imposing respectively $`x_1=0`$ and $`x_1=u_b`$
in (8), still imposing the total $`s`$. Integrate over the $`r`$ variables
$`u_i`$ and $`p-2`$ remaining free coordinates, eliminating one other
coordinate by the sum. For $`p\ge3`$,

```math
f'(s)=F_0(s)-F_1(s).
\tag{9}
```

Indeed differentiate the convolution with the interval $`[0,u_b]`$
at fixed $`u`$, and then integrate. One can equivalently use distributional
differentiation. The two integrals are continuous for $`0\lt s\lt p`$ since
the moving boundaries are hyperplanes of measure zero in the free
coordinates.

For $`0\lt s=t/m\le 11p/20`$ and $`p\ge3`$ put $`h_*= \min(s,1)`$. We claim
that if $`m h_*\ge C p^5`$ for a sufficiently large absolute constant, then

```math
\left|m^{-(p+r-2)}\nabla g_t-f'(s)\right|
     \le \frac{C' p^8}{m h_*^2}\, f(s) .
\tag{10}
```

Here constants are absolute. We give details to ensure uniformity in
both the number and the sizes of the cycles.

### 4.1. Thickness and face volumes

Both faces in (9), in their free coordinates, as well as the full
slice defining $`f(s)`$, have points satisfying every remaining inequality
with slack at least $`\rho=h_*/(100p)`$. For the full slice use
$`x_j=s/p`$ and $`u_i=(1+s/p)/2`$. For the lower face use
$`x_j=s/(p-1)`$ for $`j\ne1`$ and put the markers halfway from this
value to one. The ratio is at most $`33/40`$. For the upper face
take $`x_1=u_b=5s/(4p)`$ and the other coordinates all equal to
$`(s-x_1)/(p-1)`$, with other markers as in the full slice. In testing
slack omit the imposed equality and the redundant inequality on
$`x_1`$. All these points have the stated margins.

Moreover

```math
F_0(s)+F_1(s)\le C p^2 f(s)/h_* .
\tag{11}
```

In the full slice use coordinates including $`x_1`$ and eliminating a
different $`x`$. For the first face take height $`x_1`$, for the second
height $`u_b-x_1`$, leaving the other coordinates fixed. These changes
have determinant of absolute value one. The cone in the full slice
from the indicated face to the full interior point has height at least
$`\rho`$ in the respective coordinate and volume at least
$`\rho F_j(s)/(p+r-1)`$. This proves (11).

### 4.2. Counting the grids on each face

By multiplying one box by $`1-q`$, the difference $`\nabla g_t`$ is a
difference of two nonnegative counts. In the first count the corresponding
integer $`z_1`$ is zero. In the second it is $`b_1`$, the box length
itself. In either case eliminate a different coordinate by the sum.
All other boxes retain their original bounds. In dimension
$`d=p+r-2`$ place a grid cube of side $`1/m`$ at every accepted grid
point of the free coordinates, using $`j_i/m`$ for the markers.
Use half-open cubes starting at the grid points. Their union has
volume equal to the count divided by $`m^d`$.

For either face denote its defining polytope by $`Q`$. Let $`Q^+,Q^-`$
be obtained by relaxing or tightening each defining inequality in
Section 4.1 by $`\epsilon=10p/m`$ in its original linear form. The union
lies in $`Q^+`$ and contains $`Q^-`$ except possibly in the strips
$`|u_i-u_j|\le 2/m`$ for distinct markers. Indeed rounding free
coordinates down changes each by at most $`1/m`$ and the eliminated
sum by at most $`p/m`$. The deviation in each upper bound, including the
chosen value on the upper face, is at most $`p/m`$ by (7), also accounting
for the strict integer bound. The slacks cover all these changes, force
positive slot indices, and the strip exclusion guarantees distinctness.
Conversely the same estimates on every cube give the outer inclusion.

Let $`v`$ be the slack point. A homothety of $`Q`$ about $`v`$ by
$`1-\epsilon/\rho`$ lies in $`Q^-`$, and the one by $`1+\epsilon/\rho`$
contains $`Q^+`$, by linearity of the inequalities. Thus the relative
errors in volume from changing the margins are
$`O(d\epsilon/\rho)=O(p^3/(m h_*))`$, since this quantity is bounded
by a small absolute constant under our hypothesis.

For a collision strip in $`Q`$ the width of the full projection
$`u_i-u_j`$ is at least $`\rho`$. One may vary a marker other than the
one in the chosen face by this much at the slack point, with the
eliminated sum unchanged. The fraction of volume in a strip of
projection width $`w`$ is at most $`dw/\rho`$. In fact the cones to the
two projection extremes from any section give total volume at least
that section's coordinate volume times the full width divided by $`d`$.
Here replacing one marker coordinate by the difference has unit
absolute Jacobian. Summing over at most $`p^2`$ strips bounds the
additional relative loss by $`O(p^4/(m h_*))`$.
Apply (11) to the two volume errors and use (9). This proves (10),
with powers of $`p`$ to spare.

### 4.3. Two elementary end ranges

For definiteness suppose $`m\ge p^{30}`$ when $`p\to\infty`$, or let
$`m\to\infty`$ with fixed $`p\ge3`$. If $`1\le t\le p^{10}`$,
a fraction at least $`1-rt/m`$ of the slot assignments have all
$`j_i\gt t`$ and then all weak compositions of $`t`$ are allowed.
For $`t-1`$ bound all assignments by the unrestricted count. Thus
$`g_t\ge g_{t-1}`$ provided

```math
(1-rt/m)\frac{t+p-1}{t}\ge 1 ,
```

which holds in both ranges eventually.

For $`0\lt s\le1/2`$, integrating the markers in (8) and scaling the
simplex to sum one gives

```math
f(s)=s^{p-1}\int_{\sum y_j=1,\ y_j\ge0}
              \prod_{i=1}^r(1-s\max_{j\text{ in }i} y_j)\,dy .
```

The sum of the block maxima is at most one. Hence
$`f'(s)/f(s)\ge(p-1)/s-2\ge (p-2)/s`$. By (10) this proves
$`\nabla g_t\gt 0`$ for $`p^{10}\lt t\le m/2`$ when $`p\to\infty`$.
For fixed $`p`$ choose a sufficiently large constant $`T(p)`$ in place
of $`p^{10}`$ in both arguments to absorb the absolute constants.

At the other end every individual product in (7) is symmetric unimodal
with center at most $`p(m+p)/2`$. Thus $`\nabla g_t\le0`$ when
$`t/m\gt 11p/20`$ for large parameters in the stated ranges.

## 5. Many singleton cycles with growing excess

Let $`p\to\infty`$ and $`m\ge p^{30}`$. Write $`\nu,\tau^2`$ for the mean
and variance of $`f_0`$. Then $`\tau^2\asymp p`$ and

```math
\nu=\sum_i\frac{d_i a_i}{2(a_i+1)},\qquad
|\mathbb E X_A-m\nu|=O(p^2).
\tag{12}
```

For the last estimate use (7) under the key law. Each nonsingleton's
expected slot equals $`(m-r)a_i/(a_i+1)+O(r)`$ by comparison with the
singleton keys. Every box mean is half its slot plus $`O(p)`$.

The standardized law of $`f_0`$ tends to the standard normal. Here are
details. Its conditional mean given the independent keys is
$`\sum_i d_iU_i/2`$, with independent terms whose centered second and
absolute third moments are uniformly bounded because
$`d_i(1-U_i)\le E_i`$. Its conditional variance is
$`\sum_i d_iU_i^2/12`$. This has expectation comparable to $`p`$ since
$`\mathbb E U_i^2=a_i/(a_i+2)`$, and variance $`O(p)`$ by independence and
$`d_i(1-U_i^2)\le2E_i`$. This proves the variance bounds. At frequency
$`x/\tau`$ the centered conditional uniforms have total Taylor remainder
$`O_x(p/\tau^3)=o(1)`$ at second order, and the conditional variance may
again be replaced by its mean. The same second-order characteristic
function expansion applies to the independent mean terms. This gives
the normal limit.

For every fixed $`\eta\gt 0`$, log-concavity and this convergence imply,
for large $`p`$,

```math
\begin{aligned}
(\log f)'(s) &\ge c_\eta/\sqrt p
   &&(0\lt s\le\nu-\eta\sqrt p),
\\ (\log f)'(s) &\le -c_\eta/\sqrt p
   &&(\nu+\eta\sqrt p\le s\lt p).
\end{aligned}
\tag{13}
```

Indeed, standardize the variable and take two disjoint small intervals
of equal width strictly between zero and the positive standardized
threshold, bounded away from both. They may be fixed by the bounds on
$`\tau`$. The limiting average density on the first exceeds that on the
second by a fixed ratio greater than one. Choose points in the first
and second intervals respectively with density at least the first
average and at most the second average. The secant of the log density
gives the asserted derivative bound to their right by concavity.
Reflect for the left side.

On $`1/2\le s\le 11p/20`$ the relative error in (10) is
$`O(p^8/m)=o(1/\sqrt p)`$. Hence (13) and Section 4.3 give the required
first difference signs outside $`|s-\nu|\lt \eta\sqrt p`$. Inside that
window (2) with no extra boxes gives strictly negative second
differences, for $`\eta`$ sufficiently small. Indeed (12) and
$`\sigma\asymp N\sqrt p`$ put the entire window strictly inside the
region of negative Gaussian second derivative, with room for rounding.
Together the signs prove unimodality.

## 6. Bounded excess and arbitrarily many singleton cycles

It remains to check, for each fixed choice of the positive $`d_i`$, that
unimodality holds as $`m\to\infty`$. For $`p=0`$ the polynomial is constant.
For $`p=1`$ it is $`\sum_{j=1}^m[j]`$ and decreases weakly.
For $`p=2`$ the two possible polynomials before distinguishing cycles
are

```math
\sum_{j=1}^m [j][j+1],\qquad
\sum_{1\le j\lt k\le m} [j][k+1].
```

In each case the coefficients of the product with $`(1-q)^2`$ are
nonpositive at degrees $`1,\ldots,m`$. For the first polynomial, each
positive term at such a degree $`2j+1`$ is offset by a negative term
from the box of length $`2j+1`$. For the second, positive terms at degree
$`t=j+k+1\le m`$ number at most $`t-2`$ when $`t\ge3`$, offset by the
negative contributions from pairs with $`k=t-1`$. There are no positive
terms at degrees one or two. In both cases all individual centers are
below $`m`$. Thus first differences are nonincreasing up to $`m`$ and
nonpositive thereafter.

### 6.1. Curvature for a fixed profile

Suppose $`p\ge3`$. We claim that $`f_0`$ has a unique mode in the interior
and strictly negative second derivative there. Its independent block
densities for a block of $`d`$ coordinates are

```math
h_d(s)=(d+1)\int_0^1 u^{d-1}B_d(s/u)\,du
       =(d+1)s^d\int_s^d B_d(v)v^{-d-1}\,dv,\qquad 0\lt s\lt d ,
```

where $`B_d`$ is the density of a sum of $`d`$ independent uniforms on
$`[0,1]`$. Each $`h_d`$ is log-concave by (8), with
$`h_1(s)=2(1-s)`$ on $`(0,1)`$. For $`d\ge2`$ differentiation gives

```math
s h_d'(s)=d h_d(s)-(d+1)B_d(s).
\tag{14}
```

Here $`B_d`$ is symmetric and strictly increasing to $`d/2`$ with strictly
positive derivative on $`(0,d/2)`$. This follows from the triangular
density for $`d=2`$ and
$`B_d'(s)=B_{d-1}(s)-B_{d-1}(s-1)`$ for $`d\ge3`$.
The integral for $`h_d`$ is strictly decreasing from $`d/2`$ onwards,
and $`h_d'(d/2)\lt 0`$ by differentiating the first integral, since the
arguments strictly above $`d/2`$ on the support have negative derivative.
For $`d=2`$ one can use the one-sided derivatives under the integral.
The density vanishes at both endpoints for $`d\ge2`$. At any mode,
therefore, $`s\lt d/2`$ and (14) gives
$`s h_d''(s)=-(d+1)B_d'(s)\lt 0`$. This proves the claim for one block.

We detail the strictness needed for convolutions. Every $`h_d`$ has a
strictly decreasing logarithmic derivative on the open support.
For $`d=1`$ this is direct. For $`d\ge2`$, $`B_d`$ is piecewise polynomial
of degree at most $`d-1`$ by its convolution recurrence, so the second
integral for $`h_d`$ is piecewise polynomial as well. A linear piece of
$`\log h_d`$ would have to be constant, forcing $`B_d`$ constant on an
interval by (14). This is impossible.

For two continuous such densities $`h,g`$ vanishing at the endpoints,
let $`H=h*g`$. In the interior of its support, under the probability
density proportional to $`h(t)g(s-t)`$, one has

```math
(\log H)''(s)=
\mathop{\mathrm{Cov}}\left(\frac{h'(t)}{h(t)},\,
                             \frac{g'(s-t)}{g(s-t)}\right)\lt 0 .
\tag{15}
```

Indeed use $`H'=h'*g=h*g'`$ and $`H''=h'*g'`$.
One function in the covariance is strictly decreasing and the other
strictly increasing on the overlap. The sign follows by taking two
independent draws and multiplying the differences. The densities
in use are piecewise polynomial, with bounded one-sided derivatives,
so all the displayed integrals exist. The same argument works with
$`g=h_1`$ and continuous $`h`$ vanishing at the endpoints. In that case
the distributional derivative of $`g`$ also has a mass of two at zero.
Add to the right of (15) the term

```math
\frac{2}{H(s)}
    \left(h'(s)-h(s)\frac{H'(s)}{H(s)}\right).
```

It is nonpositive for $`s`$ in the open support of $`h`$, since
$`h'(s)/h(s)`$ is at most the weighted mean of $`h'(t)/h(t)`$ over $`t\lt s`$.
Outside the closed support the added term vanishes. At its upper
endpoint the one-sided corrections are nonpositive as well, and one
uses continuity of $`H''`$ when it exists there.

To initialize a convolution consisting only of singleton-coordinate
blocks, $`h_1*h_1`$ equals $`4(s-s^2+s^3/6)`$ for $`0\lt s\lt 1`$ and
$`2(2-s)^3/3`$ for $`1\lt s\lt 2`$. Its logarithmic derivative decreases strictly
on either piece, with no upward jump by log-concavity. It is continuous
as a density and vanishes at both ends. Starting with this pair or
a block of size $`d\ge2`$ and convolving one remaining block at a time
therefore gives strict curvature. In applying (15) the functions may
have finitely many breakpoints, interpreted almost everywhere. For total
dimension at least three the full second derivative is continuous in the
open support, as also follows from the face formula below. At a possible
endpoint of the preceding density in a convolution with $`h_1`$, the
covariance part is still strictly negative by the same overlap argument
and has the same limit from both sides, using only the absolutely
continuous part of $`g'`$. This proves the claim for all profiles.

### 6.2. Returning to the lattice

For fixed $`p\ge3`$ and any sequence $`t/m\to s\in(0,p)`$ we have

```math
m^{-(p+r-3)}\nabla^2 g_t\longrightarrow f''(s).
\tag{16}
```

Use two distinct coordinate boxes and expand their factors after
multiplication by $`(1-q)^2`$. This gives four signed counts with the
two coordinates fixed to zero or to their respective lengths.
Eliminate a third coordinate using the sum. For each count the scaled
grid cubes converge in volume to the corresponding integral with
these two coordinates set to zero or their markers. Indeed (7) gives
vanishing shifts, the coordinates stay in a fixed compact region and
the collision and boundary hyperplanes have measure zero. In particular
even for $`p=3`$ the restriction on the eliminated coordinate has
boundaries of measure zero in the markers at every $`s\gt 0`$. A boundary
with all coefficients zero would require $`s=0`$. The resulting
integrals are continuous in $`s`$ by the same argument. Differentiating
the two interval factors distributionally proves their signed sum is
$`f''(s)`$. This proves (16) and the continuity used above.

The mode of $`f`$ is at most $`p/2`$, since each conditional sum in (8)
has a symmetric unimodal density centered at most there. On a small
closed neighborhood of the mode the second differences are strictly
negative for large $`m`$ by (16), by passing to subsequences if necessary.
Outside its interior on $`[1/2,11p/20]`$ the strict first derivative
signs hold uniformly by (9)–(10), compactness and log-concavity with
a unique mode. Section 4.3 covers the two ends. This proves eventual
unimodality for fixed excess.

Finally any sequence of counterexamples with $`N\to\infty`$ has a
subsequence with bounded $`p`$ or with $`p\to\infty`$. In the first case
one may fix the nonsingleton lengths, contradicting Section 6. In
the second case, either $`m\ge p^{30}`$ along a subsequence, contradicting
Section 5, or $`N=m+p\le p^{31}`$ eventually, contradicting Section 3.
This proves the stated partial theorem.
