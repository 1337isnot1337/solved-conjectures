# Moment formulas and their uniform bounds

Use the [notation of the proof](PROOF.md). Lengths always have distinct
**indices**, even when equal in value. A sum over pairs, triples or
quadruples uses unordered subsets of indices. The [rational checker](check_algebra.py)
performs the polynomial comparisons specified below.

## 1. Variance and cubic phase

Put

```math
\begin{aligned}
 F(N)&=(2N^3+3N^2-5N)/72,
 \\ W_1(a)&=(a^2-1)/12,\qquad W_2(a,b)=(ab/(a+b))^2,
 \\ W_3(a,b,c)&=\frac{4(abc)^2}{(a+b)(a+c)(b+c)(a+b+c)}.
\end{aligned}
```

Then

```math
 V=F(N)-\sum W_1-\sum W_2-\sum W_3,\qquad
 K=\sum K_2+\sum K_3+\sum K_4 .
\tag{M1}
```

Here $`K`$ is one sixth of the third central moment. To specify its
summands write $`u_{ab}=ab/(a+b)`$ and $`v_{abc}=2abc/(a+b+c)`$.
On a triple put $`U=u_{ab}+u_{bc}+u_{ca}`$. Then

```math
 K_2(a,b)=\frac{a^2b^2(a-b)^2}{12(a+b)^3},\qquad
 K_3(a,b,c)=v_{abc} U-\frac{U^3-u_{ab}^3-u_{bc}^3-u_{ca}^3}{3}.
```

On a quadruple, start $`K_4`$ at $`-6abcd/(a+b+c+d)`$. For each
triple, add its $`v`$ times the sum of the three $`u`$'s connecting
that triple to the remaining vertex. Then subtract the sum of
the edge products $`\prod u_{ij}`$ of spanning trees on the four
vertices, counting each path once and each star twice.

### Derivation

Use $`[N]!=\prod_{l=1}^N[l]`$. Take a separate variable $`x_i`$ for each
cycle. In the following product, the squarefree coefficient containing
all variables is $`C_A\prod n_i!/[N]!`$,

```math
 \prod_{h\ge0}\left(1-(1-q)\sum_i x_i q^{h a_i}\right)^{-1}.
```

To see it, multiply by the factor with $`h=0`$ inverted. The right
side then has $`x_i`$ replaced by $`q^{a_i}x_i`$. On the coefficient
for a given set of indices the resulting recurrence is (1) with
labelled choices after division by $`[N]!`$. This argument is valid
for $`0\lt q\lt 1`$ and gives rational identities. It is the form of
[Gessel's exponential formula](https://doi.org/10.1016/0012-365X(82)90189-3)
used here.

Expand the logarithm, then exponentiate to sum over set partitions.
On substituting $`q=e^z`$ and normalizing at one, the moment generating
function is the product of

* $`[N]!/N!`$,
* $`\prod_{a\in A} a/[a]`$,
* the sum over disjoint collections of subsets $`S`$ of size at least
  two, including the empty collection, of the products of the weights

```math
 (|S|-1)!\frac{\prod_{a\in S}(1-e^{az})}{1-e^{z\sum_{a\in S}a}} .
```

The first two factors give $`F(N)-\sum W_1`$ to the variance and
zero cubic log coefficient by uniform symmetry. For a block of
size $`r`$ the weight is

```math
 (-z)^{r-1}(r-1)!\frac{\prod a}{\sum a}
 \left(1-\frac{z^2}{12}\sum_{\{a,b\}\subset S}ab+O(z^4)\right).
```

In the log of the disjoint-collection sum, terms with disconnected
support cancel. Indeed, give each possible block a separate variable
and keep only the block types in the term. The sum factors over
components of the intersection graph, so its log is additive.
Through degree three a connected collection uses at most four
indices.

In degree two a repeated edge gives $`-u_{ab}^2/2`$. On a triple
the coefficient is $`v_{abc}-\sum u_{ab}u_{bc}=-W_3/2`$ with the
sum over the three choices of middle vertex. In degree three the
pair coefficient is $`u_{ab}ab/12-u_{ab}^3/3=K_2`$. On a triple
all pairs meet, giving $`K_3`$. On four indices the one-block
term and the triple-edge terms are as stated. Three distinct
edges forming a tree contribute minus twice their product from
the cubic log term. A path has one pair of disjoint edges which
adds back one copy from the quadratic log term. This proves (M1).

## 2. The surplus over the variance lower bound

Let

```math
 L_2(a,b)=ab/4-W_2(a,b),\qquad
 L_3(a,b,c)=(ab+ac+bc)/18-W_3(a,b,c).
```

Both are nonnegative by arithmetic-geometric mean inequalities.
Collecting terms in (M1) gives

```math
\begin{aligned}
 V-(p-1)N^2/36
 &=\frac{(2m-1)\sum a^2-5N+6m}{72}+\sum L_2+\sum L_3
 \\ &\ge\sum P_2+\sum L_3,\qquad
 P_2(a,b)=L_2(a,b)+(a^2+b^2)/36.
\end{aligned}
\tag{M2}
```

The slack is $`\sum(a-2)(a-3)/72`$. For the upper bound on $`V`$,
the contributions subtracted for any $`s`$ singleton indices alone
sum to $`F(s)`$, since that profile has zero variance. There are
at least $`N-2p`$ singleton indices and
$`F(N)-F(s)=\sum_{l=s+1}^N(l^2-1)/12`$. Hence $`V\le pN^2/6`$.

Multiply the last lower bound in (M2) by $`N`$ and group by the set
of indices occurring in each term. The contributions on two, three
and four indices are respectively

```math
\begin{aligned}
 T_2&=(a+b)P_2(a,b),
 \\ T_3&=(a+b+c)L_3(a,b,c)+\sum aP_2(b,c),
 \\ T_4&=\sum aL_3(b,c,d),
\end{aligned}
```

where the last sums choose the singled-out index once each.
The checker verifies $`0\le20K_i\le T_i`$ for $`i=2,3,4`$. Sort
the variables on that subset as $`a,a+b,a+b+c,a+b+c+d`$, using
the appropriate prefix. Clear denominators with the product of
the pair sums to power $`5-i`$ and the sums on all subsets of
size at least three to power one. All coefficients of the
numerators of $`K_i`$ and $`T_i-20K_i`$ are nonnegative. This proves
the first two bounds of (2).

### 2.1. Bounds for the cubic lost on deletion

Fix one selected index of length $`a`$. Then $`BN^3=K-K_c`$ sums
the $`K_i`$ on subsets containing this index. For a subset with
other indices $`Y`$ define the support operation

```math
 \mathcal{D}_Y f=\sum_{U\subseteq Y}(-1)^{|Y|-|U|} f(U).
```

For a polynomial in labelled weights this selects terms involving
all of $`Y`$, treating the selected weight as fixed. On such a subset
the checker verifies two upper bounds for $`K_i`$, namely

```math
 c_a\,\mathcal{D}_Y\left(a+\sum_{b\in U} b\right)^3,\qquad
 \frac1{24}\mathcal{D}_Y\left[
   \left(a+\sum_{b\in U} b\right)^2
   \sum_{b\in U} b\left(\frac{a-b}{a+b}\right)^2\right].
\tag{M3}
```

In this notation the bracketed function takes argument $`U`$. For
rational terms the support operation simply selects the indices from
the explicitly displayed sums, treating each ratio as a fixed factor
attached to its index. Use the following bounds for $`10^5c_a`$.

| $`a`$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | any |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $`10^5 c_a`$ | 172 | 267 | 340 | 458 | 552 | 608 | 640 | 660 | 878 |

For the universal column use the sorted substitution above with
each possible rank of the selected index. For the fixed columns
use the given $`a`$ and sort the other lengths as
$`1+x,1+x+y,1+x+y+z`$ with nonnegative gaps. For the second bound
multiply the common denominator also by $`\prod_{b\in Y}(a+b)^2`$.
When the selected rank is interior, sort the successive gaps
between lengths in all possible ways and write these gaps themselves
as partial sums of nonnegative variables. In each case the cleared
difference has nonnegative coefficients. These checks are in
$`\mathrm{cubic}`$.

For the remainder of this note a random length $`b`$ has the
size-biased law on **all** indices, with mass $`b/N`$ per index.
Let $`x=a/(a+b)`$, $`s=\mathbb E x=1/2+\delta`$. Summing (M3) gives

```math
 0\le B\le c_a,\qquad B\le(\delta^2+\mathop{\mathrm{Var}}x)/6.
```

Indeed the support decomposition of a cube uses at most three other
indices, and the selected index has ratio zero in the second formula.
When $`a=1`$ a nonzero term must involve a nonsingleton since $`K_i`$
vanishes on all ones. In the cube the total weight of ordered
triples meeting the nonsingletons is at most $`6(p/N)N^3`$ by a union
bound. Hence $`B\le .0104\,p/N`$ in that case.

## 3. A uniform bound for the variance lost on deletion

Write $`\beta=p/N`$, $`\alpha=1-\beta=m/N`$, $`q_0=1/p`$, $`z=1/a`$,
$`y=a/N`$, $`u=1-y`$, $`s_0=1/(1+z)`$. Assume $`p\gt 0`$. Use another
law $`\mathbb E_*`$ on the indices, with masses $`(b-1)/p`$. Set

```math
 h=\mathbb E_* \frac{b-2}{a+b},\quad
 \ell=\frac{h+2z}{(1+z)(1+2z)},\quad s=s_0-\beta\ell.
\tag{M4}
```

The last equality follows by subtracting $`x`$ from $`s_0`$ and changing
weights. For $`a=1`$ we have $`0\le h\le1/(1+2q_0)`$ since $`b\le p+1`$.
For $`a\gt 1`$ the selected occurrence alone gives

```math
 \frac{a-1}p(1/2-z)\le h\le1-\frac{a-1}p(1/2+z).
```

Let $`e=\alpha-1/N`$. Removing the selected term in $`s`$ and using
$`x\ge s_0/b`$ gives the lower bound below. Concavity of
$`t/(t+z)`$ in $`t=1/b`$ on the remaining mass $`u`$ gives the upper.

```math
 \frac{e}{1+z}-u/2\le\delta\le\frac{u(e-zu)}{2(e+zu)} .
\tag{M5}
```

Use $`\delta=0`$ if $`u=0`$. Also $`|\delta|\le u/2`$.
Since $`\mathbb E(1/b)=\alpha`$, the Jensen gap and two variance bounds
are

```math
\begin{aligned}
 g&=(\alpha+z)\ell-zs_0,\qquad
 \frac{\alpha}{\alpha+z}-s=\frac{\beta g}{\alpha+z}\ge0,
 \\ M&=\mathbb E\frac{(x-s)^2}{1-x}
    =\beta(1-s)g/z,\qquad
 \mathop{\mathrm{Var}} x\le\min(M,s\beta\ell).
\end{aligned}
\tag{M6}
```

Use $`\mathbb E(1/(1-x))=1+\alpha/z`$ and $`0\lt x\le s_0`$.
For $`a=1`$, $`g\ge0`$ also gives $`h\ge3/(1+\alpha)-2`$.

### 3.1. A positive kernel

Take independent copies $`x,x'`$ corresponding to lengths $`b,c`$.
Let $`t=b/a,\ t'=c/a`$ and put

```math
 H(x,x')=\frac{2tt'}{(1+t)(1+t')(t+t')(1+t+t')},
 \qquad H_0(x)=H(x,x)=\frac{x^2(1-x)}{2-x}.
```

This is a positive semidefinite kernel since the last two reciprocal
factors together equal
$`\int_0^\infty e^{-(t+t')v}(1-e^{-v})\,dv`$.
Write $`\mathbb E'`$ for sums with the selected occurrence omitted,
**without renormalizing**, in both arguments if there are two.
The exact identities for $`D`$ are

```math
\begin{aligned}
 D&=\frac{1-y^2}{12}-\mathbb E'H(x,x')
                  -y\,\mathbb E'\frac{x(1-x)}{2-x}
  \\ &=\frac1{12}-\mathbb E H(x,x')
          +y\,\mathbb E\frac{x(1-x)^2(2x-1)}{(2-x)(1+x)}.
\end{aligned}
\tag{M7}
```

To check the first line, the factorial difference in (M1) after
subtracting $`N^2 L`$ and $`W_1(a)`$ is $`(N^2-a^2)/12`$.
For the triple terms use $`W_3(a,b,c)=2bcH(x,x')`$.
The diagonal correction for $`b=c`$ at the same index combines with
$`W_2(a,b)`$ to give the last term of the first line. Restoring the
selected occurrence with $`x=1/2`$ gives the second line.

On $`[0,1]`$ we have

```math
 H_0(x)\le\min(.114,.172x,1-x),\qquad
 -.037\le \frac{x(1-x)^2(2x-1)}{(2-x)(1+x)}\le .012 .
```

For the numerical parts the function $`\mathrm{kernel}`$ clears the
denominators, substitutes $`x=(i+(i+1)t)/(32(1+t))`$ for
$`0\le i\lt 32`$, and checks coefficient signs. The last correction in
(M7) is nonpositive for $`a=1`$. The kernel satisfies
$`H(x,x')\le(H_0(x)+H_0(x'))/2`$ and $`H_0(x)-x^2`$ is concave.
Consequently

```math
 \mathbb E H\le\min\{.172s,H_0(s)+\mathop{\mathrm{Var}} x\}.
```

For a lower bound, $`\mathbb E H\ge2\mathbb E H(x,s)-H_0(s)`$
by positivity. With $`H_x`$ the derivative in the first argument,
direct expansion gives

```math
\begin{aligned}
 &\frac1{2(2-s)^2}
 -\frac{(1-x)(H_0(s)+H_x(s,s)(x-s)-H(x,s))}{(x-s)^2}
 \\ &\qquad =
 \frac{(1-s)((1+s)x-s)^2}
 {2(2-s)^2(s+x-sx)(s+x-2sx)}\ge0 .
\end{aligned}
```

Take the continuous value at $`x=s`$. Averaging proves
$`\mathbb E H\ge H_0(s)-M/(2-s)^2`$.

### 3.2. Estimates with the selected index removed

Put $`m_0=(1-y^2)/12`$. From the first line of (M7) we have

```math
\begin{aligned}
 D&\ge m_0-u\min\{.114u,.172(u/2+\delta),u/2-\delta\}-yu/4,
 \\ D&\le m_0 .
\end{aligned}
\tag{M8}
```

In particular, using the first entry in the minimum gives
$`D\ge-.04`$ by minimizing a quadratic. For $`a=1`$, $`H_0(x)\le1/12`$
on $`0\le x\le1/2`$, so $`D\ge-yu/12`$.

Use the reference point $`s_0`$ to improve the upper bound. With
$`C_0=H_0(s_0)=z s_0^2/(1+2z)`$ and $`c=\min(.192,1.25/a)`$,

```math
 H(s_0,x)\ge C_0+c(x-s_0).
```

Indeed $`H(s_0,x)=2ba^2/((a+1)(a+b)(1+b)(a+1+b))`$.
For $`1\le a\le6`$ use $`c=.192`$ and for $`a\ge7`$ use $`c=1.25/a`$.
Clear the denominators, put $`b=1+t`$ and cancel $`t`$. The resulting
quadratic in $`t`$ has nonnegative leading and constant coefficients
and nonpositive discriminant. For the last range verify these signs
coefficientwise after setting $`a=7+v`$. These are the remaining
checks in $`\mathrm{kernel}`$. By Cauchy–Schwarz for the kernel,

```math
 D\le m_0-
 \frac{\left[C_0u+c(\delta-(1-z)u s_0/2)\right]_+^2}{C_0}.
\tag{M9}
```

In the singleton case define $`X_1=q_0/12+.192\ell`$. Since
$`C_0=1/12`$ and the bracket before taking its positive part is
$`1/12-\beta X_1`$, we obtain

```math
 -q_0/12\le D/\beta\le 2X_1 .
```

If $`\beta X_1\le1/12`$ subtract
$`\beta(q_0^2/12+12X_1^2)`$ from this upper bound. Thus in particular
$`-.1\le D/\beta\le .4`$. The estimates from the second line of
(M7) can also be divided by $`\beta`$ whenever its interval stays
away from zero.

## 4. Improving the parent variance bound

Use three independent lengths $`b,c,d`$ under the size-biased law.
Define

```math
 G(b,c,d)=\frac{1/b+1/c+1/d}{3}
 -\frac{24bcd}{(b+c)(b+d)(c+d)(b+c+d)},\qquad
 R_0=1-\beta^2 q_0(1+7q_0)/2.
```

We claim that

```math
 \frac{36v}{p}\ge R_0+\frac{\mathbb E G}{\beta}.
\tag{M10}
```

In (M1) write the triple sum as one sixth of the ordered sum
allowing repetitions, subtracting the contributions of coincident
indices. In $`\sum W_1+\sum W_2+\sum W_3`$ this leaves, besides
the unrestricted triple term,

```math
 \sum_b (b^2/18-1/12)
 +\sum_{\{b,c\}}\left(W_2(b,c)-\tfrac12 W_3(b,b,c)
                               -\tfrac12 W_3(b,c,c)\right).
```

The pair term in parentheses is at most $`bc/12`$. The unrestricted
term times $`36/N^2`$ equals $`m-N\mathbb E G`$. Substitution in
(M1) therefore gives

```math
 36v\ge p+N\mathbb E G-
       \frac{\sum b^2-N+6p}{2N^2}.
```

Now $`\sum b(b-1)\le(p+1)p`$, proving (M10).

We give two lower bounds for the last term in (M10). The function
$`\mathrm{collisions}`$ checks the pair comparison above and the
following pointwise comparisons by clearing positive denominators
and sorting lengths via successive nonnegative gaps.

```math
 G(b,c,d)\ge\frac16\sum_{\{i,j\}\subset\{b,c,d\}}
                \frac{(1/i-1/j)^2}{1/i+1/j},
```
```math
\begin{aligned}
 3G(1,1,b)&\ge(1-1/b)\left(1+\frac{b-2}{b+1}\right),
 \\ 3G(1,b,c)&\ge .4(2-1/b-1/c)
\end{aligned}
```

in the last two lines for $`b,c\ge2`$, so the sorted substitution
starts at two. In the first line all three pairs of positions count.

For the first bound, Jensen in $`1/c`$ gives
$`\mathbb E G\ge\tfrac12\mathbb E[(1/b-\alpha)^2/(1/b+\alpha)]`$.
Put $`C=\max\{\alpha,z(1+\alpha)/(1+z)\}`$. For $`0\le t\le1`$,
$`t+\alpha\le C(1+at)`$ by testing the endpoints. Expanding the
Jensen gap in (M6) yields

```math
 \mathbb E\frac{(1/b-\alpha)^2}{1+a/b}
 =(\alpha+z)^2\left(\frac{\alpha}{\alpha+z}-s\right).
```

Thus $`\mathbb E G/\beta\ge g(\alpha+z)/(2C)`$.

For the second bound let $`T_s`$ be the fraction of singletons by
weight. We have $`T_s\ge T_*=[1-\beta(2-h)]_+`$ since
$`b/(b-1)\le 2-(b-2)/(a+b)`$ for $`b\ge2`$.
Separate cases of two singletons and one singleton among the three
draws. Since $`(b-2)/(b+1)\ge(b-2)/(a+b)`$ for $`b\ge2`$,
and $`\mathbb E(1-1/b)=\beta`$, this gives

```math
 \mathbb E G/\beta\ge
 T_s^2(1+h)+.8T_s(1-T_s)
 \ge T_*\big(.8+(.2+h)T_*\big).
```

Together with (2) and the child bound
$`v\ge(p-d-1)u^2/36+D+L`$, these give all variance estimates
used in the [interval proof](INTERVALS.md).
