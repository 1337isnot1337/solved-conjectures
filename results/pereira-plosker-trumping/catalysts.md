# Which catalysts can have finite entropy?

[Overview](README.md) · [Main proof](PROOF.md) · [Boundary examples](counterexample.md) · [Sources](audit.md)

In this note $x,y$ are probability vectors with distinct positive
multisets and finite Shannon entropies, and $Z,U$ are as in
[Section 5 of the proof](PROOF.md). Assume
```math
 H(x)>H(y),\qquad Z(s)>0\quad(s>1).
```
Thus there exists an exact countable catalyst. We study the
summability that can be required of it.

## 1. Finite entropy

**Criterion.** One can choose a catalyst $c$ with $`H(c)\lt\infty`$
if and only if
```math
 \int_0^\infty t\,U(t)_-\,dt\lt\infty,
 \qquad a_-=\max(0,-a).                                  \tag{1}
```

For necessity recall $`U\in L^1`$ and
$`W=\int t\,d|\mu|(t)\le H(x)+H(y)`$. For $`v\ge0`$ we have
```math
 \int_0^\infty t\,|U(t)-U(t-v)|\,dt
 \le 4v\|U\|_1+2vW .
```
Indeed $`0\le t\le2v`$ costs at most the first term. For $`t>2v`$
each contributing atom at $`z\in(t-v,t]`$ has $`t\le2z`$, and
contributes over a set of length at most $v$.
The convolution of $`r(t)\,dt`$ with the multiplier measure
$`\nu=\sum c_i\delta_{-\log c_i}`$ is a probability measure with
first moment $`1+H(c)`$. Averaging the estimate against this
measure shows that $`U-h*\nu`$ has integrable absolute first moment
if $`H(c)\lt\infty`$. Since $`h*\nu\ge0`$, this proves (1).

Conversely suppose (1). Shift and round as in
[Section 4 of the proof](PROOF.md). A fixed shift preserves the
finite absolute first moment of the measure and preserves (1).
The rounding error satisfies, in the shifted coordinates,
```math
 \int_0^\infty t\,|U(t)-U_\delta(t)|\,dt
 \le\delta\int (z+\delta)\,d|\mu|(z).
```
Thus the summable coefficients $`u_n=U_\delta(n\delta)`$ of $A$
satisfy $`\sum n(u_n)_-\lt\infty`$. Delete just the positive
coefficients beyond a sufficiently large index to obtain
$`\widetilde A`$ still strictly positive on $`[0,1]`$, by the
uniform bound on the deleted tail. Its coefficients have finite
absolute first moment.

The lemma in Section 3 of the main proof now gives a multiplier
$B_0$ of finite first moment. To see this, the polynomial step uses
only polynomials and geometric series of ratio below one. For the
remaining step let $`a=|f|/\epsilon`$ be the nonnegative series
with $`a(1)\lt1`$. The first moment of its $`k`$th power for $`k\ge1`$
is $`k a(1)^{k-1}a'(1)`$, summable over $k$. Finite products preserve
the property. So $`\widetilde A B_0`$ and therefore $`A B_0`$ are
coefficientwise nonnegative, with the required moment bound on $B_0$.
The integer rounding factor has exponentially decreasing coefficients.
Consequently the multiplier measure after normalization and translation
has finite first moment, exactly $`H(c)`$. This proves sufficiency.

### A pair for which every catalyst has infinite entropy

Use the [probability-vector construction](counterexample.md) with
the following different series. For $`L_k=4^k`$ take
```math
 C(w)=1-w-\sum_{k\ge2}L_k^{-2}w^{L_k}(1-w^{L_k})
     =\sum_{n\ge0}c_n w^n .
```
Here $`2^nc_n`$ is integral and $`\sum n|c_n|\lt\infty`$.
For clarity, if $`M=\sum_{c_n>0}c_n`$, use $`2^n|c_n|`$ copies of
$`2^{-n}/M`$ in $y$ for a positive coefficient and in $x$ for a
negative one. These give two probability vectors of finite entropy.
The coefficients of $`C(w)/(1-w)`$ are a unit at zero and,
in each range $`L_k\le n\lt2L_k`$, the constant $`-L_k^{-2}`$.
Thus this quotient is at least $`1-\sum_k L_k^{-1}>0`$ on
$`[0,1]`$, using its continuous value at 1. Since
$`Z(s)=M^{-s}C(2^{1-s})`$, both strict inequalities at the start
of this note hold, including $`Z'(1)>0`$.

On the time interval from $`\log M+L_k\log 2`$ to
$`\log M+2L_k\log 2`$, up to endpoints, we have
$`U(t)=-L_k^{-2}/M`$. Each interval contributes at least
$`(\log2)^2/M`$ to (1). Hence catalysts exist but all have
infinite entropy.

## 2. A prescribed power sum

**Criterion.** Let $`0\lt q\lt1`$ and suppose
$`\sum_i(x_i^q+y_i^q)\lt\infty`$. In addition to the two strict
inequalities at the start, the exact further condition for a
catalyst with $`\sum c_i^q\lt\infty`$ is
```math
 Z(s)\lt0\qquad(q\le s\lt1).                              \tag{2}
```

Put $`\beta=1-q`$. The hypothesis gives
$`\int e^{\beta t}\,d|\mu|(t)\lt\infty`$ and therefore
$`\int e^{\beta t}|U(t)|dt\lt\infty`$, using
$`U(t)=-\mu((t,\infty))`$ for $`t\ge0`$. Integrate this tail
formula to get $`\mathcal L U(u)=Z(1+u)/u`$ also for
$`-\beta\le u\lt0`$. For such a catalyst, $\nu$ has a finite
exponential moment at $\beta$, as does $`r(t)\,dt`$ because
$`\beta\lt1`$. Hence the Laplace transform of the nonzero
nonnegative $`h*\nu`$ is strictly positive throughout this
interval. The transform identity forces (2).

For sufficiency use (2) to extend the compact-interval step of
Section 4 of the [main proof](PROOF.md) to $`[-\beta,T]`$.
The new rounding error in integral norm with weight $`e^{\beta t}`$
is at most
```math
 \delta e^{\beta\delta}\int e^{\beta z}\,d|\mu|(z).
```
Thus the grid series $A$ converges absolutely and is strictly
positive all the way to $`S=e^{\beta\delta}`$ on $`[0,S]`$.
Apply the summable multiplier lemma to $`A(Sw)`$ and rescale its
multiplier by substituting $`w/S`$. This gives $`B_0(S)\lt\infty`$
and coefficientwise nonnegativity of $`A B_0`$. The integer rounding
factor converges at $S$ since $`S\lt e^\delta`$. Therefore
$`D(S)\lt\infty`$, and the constructed vector has
$`\sum c_i^q=M^{-q}D(S)\lt\infty`$ with the normalization $M$
from Section 4.

### Example with a sharp exponent

Let $x$ be uniform on ten entries and let $y$ have three entries
$`1/5`$ and eight entries $`1/20`$. With $`w=2^{1-s}`$,
```math
 Z(s)=5^{-s}(1-w)(3-2w).
```
Thus catalysts exist and a finite $q$-power sum for $`0\lt q\lt1`$
is achievable precisely for $`q>1-\log_2(3/2)`$. A finite catalyst
is impossible already by the support sizes. If it has size $k$,
the largest $`10k`$ entries of the first product exhaust its mass,
while the second has $`11k`$ positive entries.

The [exact finite diagnostic](check.py) uses the existing grid of
mesh $`\log 2`$, multiplies $A$ by 5 to get $`3-2w`$, and uses
$`B_0(w)=(1-2w/3)^{-1}`$. The integer rounding in the main proof
then gives a single catalyst achieving all the indicated strict
exponents simultaneously.
