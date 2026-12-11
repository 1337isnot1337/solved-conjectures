# Summable overlap errors and uniform Fourier cancellation at critical mass

Working result for [#1427](https://github.com/1337isnot1337/solved-conjectures/issues/1427).
Use the [prefix notation and density theorem](prefix-density.md). The
purpose here is to handle every coin directly, including the powers one
cannot put in a disjoint reserve. These estimates concern density and
do not rule out an infinite set of isolated holes.

Write $`I_n=[0,L_n)\cap\mathbb Z`$ and $`h_n=1_{I_n\setminus P_n}`$.
All claims about steps $`n`$ start after a fixed initial segment, so
$`a_n\le L_{n-1}`$. Assume also $`a_n\ge bL_n`$ for a fixed $`b>0`$.
We can take $`b\le1/2`$. Then
$`q=(1-b)^{-1}\le L_n/L_{n-1}\le 2`$.

## 1. A random choice of a legal predecessor

Set $`p=(q-1)/32`$. From $`y\in I_n`$ there are up to two legal moves,
to $`y`$ and to $`y-a_n`$, when these belong to $`I_{n-1}`$. At least
one is legal. With probability $`1-p`$ choose the smaller legal value,
and with probability $`p`$ choose the larger. Denote the operator
pushing masses down one level by $`T_n`$.

If $`f`$ is a probability vector on $`I_n`$, define $`U(f)`$ as the sum of the
positive parts of successive differences $`f(x+1)-f(x)`$ within its domain.
Every entry satisfies $`f(x)\le 1/(x+1)+U(f)`$ by averaging over $`[0,x]`$.
For $`a=a_n`$ and $`l=L_{n-1}`$, the two deterministic outputs at $`0\le x\lt l`$ are

```math
   1_{x\lt a} f(x)+f(x+a),\qquad
   f(x)+1_{x+a\ge l} f(x+a).
```

Each output cuts the input at one point and adds the two pieces after
translation. In the first expression the extra endpoint jump is
downward. In the second it costs at most $`f(l)`$. In each expression the
internal differences charged to the two pieces are disjoint. Hence

```math
 U(T_n f)\le(1+p)U(f)+p/l,\qquad
 (T_n f)(0)\le f(0)+1/a+U(f).
```

Put $`A=1/8`$ and $`B=2+(1/b+A)/(q-1)`$. The inequalities
$`L_n U(f)\le A`$ and $`L_n f(0)\le B`$ persist at every lower level.
Indeed, the new bounds are at most $`(1+p)A/q+p`$ and
$`(B+1/b+A)/q`$, strictly below $`A`$ and $`B`$ respectively. Uniform
input satisfies both. More generally, from any fixed bounds on these
two scaled quantities the same inequalities enter this range after
a bounded number of steps. The first affine recursion has slope below
one and fixed point below $`A`$, and then so does the second relative
to $`B`$.

Such a vector is bounded above by $`C/L_n`$ for $`C=B+A`$ and below
by $`1/(2L_n)`$ for $`0\le x\lt L_n/(8C)`$. Indeed, if an entry there
were smaller, each following entry would be at most $`(1/2+A)/L_n`$,
and the total mass would be at most $`1/8+1/2+A<1`$.
Choose a fixed $`k`$ with $`q^k>8C`$. The next $`k`$ moves can all preserve
$`x`$ with probability at least $`p^k`$ whenever $`x\in I_{n-k}`$.
Consequently at the lower level the mass at **every** point is at least
$`\gamma/L_{n-k}`$ with $`\gamma=p^k/2^{k+1}`$.

## 2. A finite total loss

Define the set of disagreements

```math
 E_n=\{y:a_n\le y\lt L_{n-1},\ h_{n-1}(y)\ne h_{n-1}(y-a_n)\}.
```

Then $`\sum_n |E_n|/L_n`$ is finite. To see this, start a descent at a
uniform point of $`I_N`$. The hole indicator can only increase during
the descent, since either represented parent would represent the child.
At each point of $`E_n`$ it increases with probability at least $`p`$.
By Section 1, for $`n\le N-k`$ the expected increase at that step is
at least $`p\gamma |E_n|/L_n`$. All these increases telescope to at
most one. Let $`N`$ tend to infinity.

## 3. Twisted descent

Write $`e(t)=\exp(2\pi i t)`$. In $`T_n`$ give each term corresponding
to a subtraction the additional factor $`e(\theta a_n)`$, obtaining
$`T_n^\theta`$. On complex vectors this contracts the sum of absolute
values, and the absolute output is dominated pointwise by $`T_n`$
applied to the absolute input.

Start with $`g_N=1/L_N`$ on $`I_N`$, and put $`g_{n-1}=T_n^\theta g_n`$.
Then $`|g_n|\le C/L_n`$ throughout. For total variation $`V`$ (the sum
of absolute successive differences inside the domain), the same two
cuts give

```math
 V(g_{n-1})\le V(g_n)+C/L_n.
```

The only new jump in either cut costs at most the maximum input
modulus. Summing the geometric series gives $`V(g_n)\le C'/L_n`$
for a fixed $`C'`$.

Call a step good for $`\theta`$ at tolerance $`\rho>0`$ if
$`l-a\ge\rho L_n`$ and $`\|\theta a\|\ge\rho`$, where the norm is
distance to the nearest integer. Fix also $`\delta>0`$.
There are constants $`K`$ and $`\lambda>0`$, depending only on
$`b,\rho,\delta`$, such that passage from level $`n+K`$ to level
$`n-1`$ costs at least $`\lambda`$ in the sum of absolute values if $`n`$
is good and the initial sum of absolute values is at least $`\delta`$.

Here is the cancellation argument. Let $`g=g_{n+K}`$, and descend
$`|g|`$ by the untwisted rules for $`K`$ steps. By Section 1 the
resulting mass on $`[a,l)`$ is at least $`\delta\gamma\rho`$ for all
sufficiently large $`K`$. Indeed the normalized input has scaled upward
variation and first entry at most $`C'/\delta`$ and $`C/\delta`$,
respectively.

For each path from a starting point $`x`$ to a point $`y\in[a,l)`$
continue by keeping $`y`$. Pair it with the path starting at $`x+a`$,
following the same first $`K`$ decisions (subtract or keep), then
subtracting $`a`$ from $`y+a`$. Both arrive at $`y`$. The second path is
legal since it can be constructed backwards from $`y`$, adding the
chosen coins in increasing index order, which stays in every enlarged
interval. The pairs are disjoint as paths, since the final decisions
differ and the initial part determines its partner.

Let $`w`$ be the probability of just the first $`K`$ decisions of the first
path conditional on $`x`$. In the path expansion of the twisted product
we can use a common portion $`p^{K+1}w`$ of both full path coefficients.
Both coefficients before twisting are at least $`p^{K+1}`$. Their
phase ratio is $`e(\theta a)`$. Compared with adding their absolute
values, this portion saves at least

```math
 p^{K+1}w\big((2-2\cos(\pi\rho))|g(x)|-2|g(x+a)-g(x)|\big)
```

by the triangle inequality, taking $`0\lt\rho\le 1/2`$. The sum of
$`w|g(x)|`$ over these paths is at least $`\delta\gamma\rho`$, and
the sum of the weighted differences is at most
$`aV(g)\le C'q^{-K}`$ because the weights at each start sum to
at most one. Increasing $`K`$ makes the total saving strictly positive
uniformly. This proves the claim.

## 4. Application to all admissible finite power families

Assume $`D`$ finite with gcd one and $`\sigma\ge1`$ as in
[the density theorem](prefix-density.md). For every $`\theta\ne 0`$
modulo one there are infinitely many good steps at a fixed tolerance
depending only on $`D`$ and the cutoff.

First, some $`d\in D`$ has $`d^j\theta`$ nonintegral for every $`j`$.
Otherwise a common sufficiently large $`j`$ gives integrality for all
bases, impossible since their powers have gcd one. For this base
$`\|d^j\theta\|>1/(2d+2)`$ infinitely often. If not, the nearest
integer errors would eventually multiply exactly by $`d`$, forcing
them to vanish.

Choose $`r\in D`$ multiplicatively independent of $`d`$, possible by
gcd one. At least one of $`x=d^j,d^{j-1}`$ has $`p_r(x)/x`$ at least
$`1+\eta`$ for some fixed $`\eta>0`$. Otherwise the ratio of those
successive next powers of $`r`$ lies between $`d/(1+\eta)`$ and
$`d(1+\eta)`$, impossible for sufficiently small $`\eta`$ since
$`d`$ is not an integral power of $`r`$. At that coin the excess
$`L_{n-1}-x`$ is at least $`\eta x/(r-1)`$ once $`c`$ is taken at least
$`\sum_{u\in D}u^s/(u-1)`$, by the predecessor formula in the density
theorem. The phase distance is at least $`1/(d(2d+2))`$ even at the
earlier coin. The finite number of bases permits a common strictly
smaller tolerance.

Consequently, for fixed sufficiently large $`m`$ the norm
$`\sum_x|g_m(x)|`$ tends to zero as $`N\to\infty`$, uniformly on every
compact subset of the punctured circle. Indeed for each $`\delta>0`$
take more than $`1/\lambda`$ disjoint good blocks above $`m`$. Strict
phase inequalities persist on a neighborhood, so a finite subcover
suffices to choose a uniform upper endpoint. The contraction then
forces the norm below $`\delta`$.

Finally put $`F_n=\sum_{x\in I_n} g_n(x)e(\theta x)h_n(x)`$.
The twisting accounts exactly for the subtracted coin. In passing
to $`F_{n-1}`$ the only possible discrepancy is on $`E_n`$, so
$`|F_n-F_{n-1}|\le C|E_n|/L_n`$. Taking $`m`$ large in the summable
tail and then $`N`$ large proves

```math
 \sup_{\|\theta\|\ge\varepsilon}
 \frac{1}{L_N}\left|\sum_{x\in I_N}h_N(x)e(\theta x)\right|
 \longrightarrow 0
```

for each fixed $`0\lt\varepsilon\le 1/2`$. The proof also works starting
with the normalized indicator of any subinterval of $`I_N`$ of length
at least $`\eta L_N`$ for fixed $`\eta>0`$. In that case the initial
scaled variation and supremum are bounded in terms of $`\eta`$,
so the affine bounds and geometric variation sum hold with enlarged
constants. Section 2 already applies to the same sets $`E_n`$.

For $`[0,X)`$ take the last prefix with $`a_N\lt X`$ as in part 3 of the
density theorem. Fourier inversion modulo each fixed integer $`r\ge2`$
now gives the same limiting proportion $`1-\alpha`$ of omissions in
each residue class. This gives no positive lower bound on $`1-\alpha`$,
nor does it show that the proportion vanishes.
