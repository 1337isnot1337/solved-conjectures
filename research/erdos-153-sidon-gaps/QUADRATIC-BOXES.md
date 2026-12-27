# Rounded quadratic coordinates and gaps in Sidon sumsets

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/783>.
OpenAI Codex developed the argument below for Cinna Davis's project.

[Erdős problem 153](https://www.erdosproblems.com/153) asks whether the
mean square of consecutive gaps in the sumset of an integer Sidon set
must tend to infinity. We include doubles, as in the
[original Problem 2, p. 345](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=17).
Write $`n=|A|`$, $`t=n(n+1)/2`$, and list
$`A+A=\{s_1\lt\cdots\lt s_t\}`$. Put

```math
Q(A)=\frac1t\sum_{i=1}^{t-1}(s_{i+1}-s_i)^2,\qquad
L(x)=\frac{\log x}{\log\log x},\qquad c_0=\frac{\log 2}{2}.
```

The [profile obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/12a544e0d229f1cc412a6a1cd1d0af9b78983907/research/erdos-153-sidon-gaps/PROFILES.md)
suggests looking for constructions with increasing mark density near
both endpoints. One candidate leading coordinate is an ordinary
product $`ij`$. For independent uniform numbers on $`[0,1]`$ the
product has density $`-\log t`$ at $`0\lt t\lt1`$, by integrating
$`du/u`$ from $`t`$ to one. A reflected copy puts the same singularity
at the other end. We show that quadratic lower coordinates cannot make
this approach work, even after taking subsets.

## 1. A bound for marked boxes

Let $`d,k,C`$ be fixed positive integers. Assign to each
$`x\in\{1,\ldots,m\}^d`$ an integer

```math
F(x)=a_0+\sum_{j=1}^k a_j\lfloor q_j(x)\rfloor+e_x,
```

where each $`q_j`$ is a real homogeneous quadratic form, the $`a_j`$
are integers and the errors $`e_x`$ belong to a set of at most $`C`$
integers. All these data can depend on $`m`$.

**Box theorem.** Every Sidon subset of this image has size at most

```math
m^d\exp\left(-(c_0-o(1))L(m)\right).
\tag{1}
```

The error is uniform over the displayed data for fixed $`d,k,C`$.
In fact the proof uses only that fixing the matrix
$`xx^{\mathsf T}-yy^{\mathsf T}`$ leaves boundedly many possible
differences $`F(x)-F(y)`$.

Choose one preimage for each selected mark, giving a set $`E`$ of
size $`n`$ on which $`F`$ is injective. Fixing the matrix difference
fixes $`q_j(x)-q_j(y)`$ for every $`j`$. The difference of the floors
then has at most two possibilities. Consequently at most
$`K=2^kC^2`$ ordered pairs $`x\ne y`$ from $`E`$ have any given
matrix difference. Indeed every nonzero integer difference occurs at
most once in a Sidon set, by moving terms to the other side of the
equality.

Take a squarefree positive integer $`M\le m`$ with $`r`$ distinct prime
factors. At each prime independently prescribe either $`x\equiv y`$ or
$`x\equiv-y`$, using the same sign on all $`d`$ coordinates. Sum the
counts over the $`2^r`$ sign patterns. Including $`x=y`$, this gives
at least

```math
2^r n^2/M^d.
\tag{2}
```

To see this, group the vectors of residues modulo $`M`$ into orbits
under these sign changes. In an orbit of size $`h`$ containing $`b`$
members of $`E`$ counted with multiplicity, each ordered pair has
$`2^r/h`$ admissible patterns by the orbit-stabilizer formula. Sum
$`2^r b^2/h`$ over orbits and apply Cauchy–Schwarz using
$`\sum h=M^d`$.

At most $`2^r n`$ contributions in (2) have $`x=y`$. For every
remaining contribution put $`u`$ equal to the product of the primes
with the positive sign and $`v=M/u`$. Write

```math
U=(x-y)/u,\qquad V=(x+y)/v.
```

These vectors are integral. We have

```math
xx^{\mathsf T}-yy^{\mathsf T}
=\frac{M}{2}\big(UV^{\mathsf T}+VU^{\mathsf T}\big).
```

Thus a fixed $`U,V`$ admits at most $`K`$ ordered pairs. For a given
pair it admits only one sign pattern, since $`U\ne0`$ determines
$`u`$ from $`x-y=uU`$.

In a dyadic range $`H\le u\lt 2H`$ we have
$`\|U\|_\infty\le m/H`$ and $`\|V\|_\infty\le4mH/M`$.
Both upper bounds are at least one for nonempty ranges starting at
$`H=1,2,4,\ldots`$. There are $`O_d((m^2/M)^d)`$ vector pairs per
range. Comparing the total with (2) gives

```math
n^2\le nM^d+O_d\big(K\,m^{2d}(1+\log m)2^{-r}\big).
\tag{3}
```

Choose the largest product of consecutive primes starting at two with
$`M\le m\exp(-L(m))`$. Then $`r=(1+o(1))L(m)`$. Indeed the prime
number theorem gives $`\log(p_1\cdots p_r)\sim r\log r`$, with the
next factor contributing only $`O(\log r)`$ to the logarithm.
Either $`n\le2M^d`$ or the last term of (3) is at least $`n^2/2`$.
Both alternatives imply (1).

## 2. A product in the leading coordinate

Consider a patch of possible marks

```math
\left\{
m^2ij+r_{ij}:1\le i,j\le m,\quad
0\le r_{ij}\lt m^2
\right\},
\qquad
r_{ij}=\lfloor a i^2+b i j+c j^2\rfloor+e_{ij}.
\tag{4}
```

Here $`a,b,c`$ are real numbers and the integer errors take at most
$`C`$ values. Require each of $`|a|,|c|`$ to be either zero or at
least a fixed $`\eta\gt0`$. Only the displayed range of the lower
coordinate contributes marks. An arbitrary translation or reflection
of a patch is allowed.

**Gap theorem.** Let $`A`$ be an integer Sidon set contained in the
union of at most a fixed number of such patches. The parameters $`m`$
and the coefficients can vary from patch to patch. As $`n\to\infty`$,

```math
Q(A)\ge\exp\left((c_0-o(1))L(n)\right).
\tag{5}
```

We prove a diameter bound for any Sidon subset of a single patch.
Let $`n`$ temporarily denote the size of that subset and $`D`$ its
diameter. Translations and reflections make no difference. In this
proof all asymptotic statements concern $`n\to\infty`$, which also
implies $`m\to\infty`$. We will show

```math
\frac D{n^2}\ge\exp\left((c_0/2-o(1))L(n)\right).
\tag{6}
```

### A span at least one radix

Suppose $`D\ge m^2`$. All the products $`ij`$ are in an interval of
length at most $`2D/m^2`$. For a fixed positive product, a list of
$`s`$ of its grid points in increasing order of $`i`$ has strictly
decreasing $`j`$. The $`s-1`$ positive step pairs
$`(\Delta i,-\Delta j)`$ are distinct since the graph of the
reciprocal is strictly convex. Their coordinate sums total at most
$`2m`$. At most $`T^2`$ positive integer pairs have coordinate sum
at most $`T`$, so the total is $`\gg(s-1)^{3/2}`$ for $`s\ge2`$
by taking $`T=\sqrt{(s-1)/2}`$. Thus each product accounts for
$`O(m^{2/3})`$ marks.

If $`n\le2m`$ this gives $`n\ll m^{2/3}D/m^2`$ and hence
$`D/n^2\gg m^{1/3}`$, enough for (6).
For $`n\gt2m`$ put $`\delta=n/m^2`$ and $`w=2D/m^4`$. By (1)
with the two forms $`ij`$ and the one in (4),

```math
\delta\le\exp\big(-(c_0-o(1))L(m)\big).
```

If $`w\ge1`$ then $`D/n^2\ge1/(2\delta^2)`$. Otherwise, counting
the admissible $`j`$ separately for each $`i`$ gives

```math
n\le m+\sum_{i=1}^m\min(m,wm^2/i)
\le m+m^2 w(1+\log(1/w)).
```

The last bound follows by integrating the decreasing function from
zero to $`m`$. Thus $`w(1+\log(1/w))\ge\delta/2`$. As
$`\delta\to0`$ this gives $`w\gg\delta/(1+\log(1/\delta))`$,
by substituting a sufficiently small constant times the right side
in the increasing function on the left. It follows that

```math
\frac D{n^2}\gg\frac{1}{\delta(1+\log(1/\delta))}
\ge\exp\big((c_0-o(1))L(m)\big).
```

Since $`n\le m^2`$ we have $`L(n)\le(2+o(1))L(m)`$, proving (6)
in this case.

### A span below one radix

Suppose $`D\lt m^2`$. There are at most two possible integer products
$`ij`$ by the restriction on $`r_{ij}`$. Choose a product and an error
value common to at least $`n/(2C)`$ marks. On the corresponding
indices, $`a i^2+c j^2`$ varies over an interval of length at most
$`D+1`$.

If $`a,c`$ are both nonzero with the same sign, fixing $`ij`$ makes
$`a i^2+c j^2`$ a constant plus or minus
$`(\sqrt{|a|}i-\sqrt{|c|}j)^2`$. A real variable whose square is
confined to an interval of length $`D+1`$ lies in two intervals
of length at most $`\sqrt{D+1}`$. Keep the larger class. As $`i`$
increases, $`j`$ decreases, so both coordinate ranges have length
$`O_\eta(\sqrt{D+1})`$. If the signs are opposite, the absolute
change between the extreme points is at least
$`\eta((\Delta i)^2+(\Delta j)^2)`$ and the same range bound follows.
The step count used above now gives $`n\ll_{\eta,C}(D+1)^{1/3}`$.

If exactly one coefficient is nonzero, say $`a`$, let $`I`$ be the
largest selected $`i`$ on the chosen class. The distinct indices have
range at least $`n/(2C)-1`$, so
$`D+1\ge |a|I(n/(2C)-1)`$. The one-dimensional box theorem applies on $`[1,I]`$ to
$`\lfloor a i^2+b i j\rfloor`$ at fixed product. Indeed a constant
inside a floor can be removed at the cost of two possible integer
shifts. Thus

```math
n\ll_C I\exp\big(-(c_0-o(1))L(I)\big).
```

Also $`I\ge n/(2C)`$, so $`I/n\ge\exp((c_0-o(1))L(n))`$. The same
inequality $`D+1\ge |a|I(n/(2C)-1)`$ proves (6). If both coefficients
vanish, the chosen class has only one mark, impossible for large $`n`$.

This proves (6). In a union of a bounded number of patches, one
contains at least a fixed positive fraction of the marks. Applying
(6) there gives the same bound with $`D`$ the full diameter and
$`n=|A|`$, absorbing the constant in the error term. Finally the gaps
sum to $`2D`$. Cauchy–Schwarz gives
$`Q(A)\ge4D^2/(t(t-1))`$, proving (5).

## Scope and comparison

The sign count is related to the combinatorial sieve of
[Croot, Mao, Pohoata, Sheffer and Yip](https://arxiv.org/pdf/2606.17487#page=9).
Their theorem for subsets of the squares gives the corresponding
one-dimensional exponent. For ordinary squares the
[Holland manuscript](https://github.com/GitDrippin/Erdos773/blob/37b898e0a3dbe7a980238dcd5eaa862a5f6989eb/Manuscript.md)
gives a stronger fixed power saving. Here counting pairs of integral
vectors after division permits arbitrary simultaneous rounded
quadratic forms. The two-dimensional application also controls
selections occupying only a short part of the range of (4).

These restrictions concern a proposed construction. They give no
bound tending to infinity for unrestricted sets of diameter
$`O(n^2)`$. The general problem remains open.

## Review record

On 27 December 2026 a separate OpenAI Codex session checked the written
box and gap theorems at SHA-256
`1fd7f25dbdac824c08d0a9fba8cfd8cb886e3ca177e527e988c72161f50edcaf`
(the text above, ending at the last line of the previous section).
The reviewer checked the orbit count, diagonal, vector multiplicities,
short and long spans, change of scale and union step and found no
mathematical defect. The review excluded priority and computation.
There is no formal verification.
