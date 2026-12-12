# Transporting approximate periods through short overlaps

Use the notation in the [density-one theorem](density-one.md).
Here we prove estimate (1) there. For each base $d$ we will choose powers
$t=d^j$ with bounded gaps in $j$. We call a later step $n$ short for
$t$ if $`r_n=L_{n-1}-a_n\lt t`$. Deleting the label $t$ would make
an interval-covering argument fail at such a step. We keep the label.

## 1. Propagation on long overlaps

For any consecutive string of steps $k+1,\ldots,l$ with $r_n\ge t$
and $L_k\ge 2t$, we have

```math
 D_t(l)\le C\left(D_t(k)+\sum_{k\lt n\le l}\epsilon_n\right).       \tag{3}
```

The constant does not grow with the length of the string. Indeed
descend on the intervals $[0,L_n-t)$, always subtracting $a_n$ if
possible. The overlap condition makes this legal for both endpoints
of every pair at distance $t$. Starting uniformly at the top, the
maximum probability at level $n$ is $O(1/L_n)$ by the same nonincreasing
vector argument as for $f_n$ in the density proof. The two indicators
are inherited except on $E_n$ and its translate. Take expectations
and sum. The same proof works if $L_k\ge(1+\delta)t$ for any fixed
$\delta>0$, with a constant depending on $\delta$.

At the step introducing any coin $t$, the new word has
$`D_t(n)\le2\epsilon_n`$. Indeed positions at distance $t$ have
the same possible parent.

## 2. The comparison at a short overlap

Write $x=a_n$, $L=L_{n-1}$, and $W=h_{n-1}$. We will use the following
observation throughout. Compare the points $u,u+t$ in the new word.
If they both lie in $[0,L)$, or both in $[x,x+L)$, use the common
translation to the old word. The total number of disagreements on
these pairs is at most $`2L D_t(n-1)+2|E_n|`$. The only remaining
pairs have

```math
 L-t\le u\lt x,\qquad v=u+t-x\in[0,t).
```

On those pairs we must compare $W(u)$ with $W(v)$. The old indices
are at distance $x-t$. The two endpoints have unique parents.

First consider $x>Ht$ for a fixed $H>10\max D$. Let $y$ be the
least $d$-power at least $x$. Since $r_n<t$ and all terms
$`(p_b(x)-x)/(b-1)`$ in the surplus bound are nonnegative, we have

```math
 0\le\Delta=y-x\lt(d-1)t,\qquad y\equiv0\pmod t .
```

If $\Delta>0$, the copies of $W$ beginning at $x$ and $y$ agree on
their intersection up to a controlled error. In fact let $l$ be the
step adding $y$ on the $d$-ray. For $0\le z\lt L-\Delta$, the point
$y+z$ can be reached from $z$ by adding only $y$, and from
$z+\Delta$ by adding only $x$, during steps $n,\ldots,l$.
Each path is legal and injective in $z$ at every step. Thus

```math
 \sum_{0\le z\lt L-\Delta}|W(z+\Delta)-W(z)|
 \le 2\sum_{i=n}^{l}|E_i| .                                    \tag{4}
```

We may take $l=n$ if $\Delta=0$ and omit this comparison. In general
$`l\le n+B`$ for a fixed $B$ since $y<2x$ and there are finitely many
geometric rays.

For each remaining pair, subtract $t$ repeatedly from $u$ to reach
$w=u\bmod t$. Add $\Delta$ to reach $w+\Delta<L$, then subtract $t$
repeatedly to reach $v$, which is congruent to $w+\Delta$ modulo $t$.
This stays inside the old word. The $u$'s lie in an interval of length
at most $t$, so their residues are distinct. On each of the two
descending portions **each edge of length $t$ occurs at most once**
over all the pairs. Thus the whole cost on those portions is at most
$2L D_t(n-1)$ even when $x/t$ is large. The middle step costs (4).
We have proved for every such far short step

```math
 D_t(n)\le C\left(D_t(n-1)+\sum_{i=n}^{n+B}\epsilon_i\right).     \tag{5}
```

## 3. Choosing the powers and handling nearby steps

For each $d$, choose all sufficiently large $t=d^j$ with the following
property. Each base $b$ has a power $z_b$ in $[(1-\eta)t,(1+\eta)t]$,
and at least one $z_b$ is strictly below $t$. Here $\eta>0$ is a
sufficiently small fixed constant, say $`\eta<1/(100H)^2`$. Thus
$z_d=t$. These choices have bounded exponent gaps.

Indeed the rotation by $`(\log d/\log b)_{b\in D}`$ on the torus has
an irrational coordinate. Otherwise all the bases would be powers of
a common primitive integer by unique factorization, contradicting
gcd one. The closure of the integer orbit is a compact subgroup with
points arbitrarily close to zero having a nonzero coordinate. By
negation we can make that coordinate positive in centered coordinates.
A relatively open neighborhood of such a point satisfies the desired
conditions, since the normalized powers are $`z_b/t=b^{-e_b}`$ for
centered coordinates $e_b$. Returns to this open set have bounded gaps.
Indeed every translate of the orbit by a subgroup element is dense
there, so a finite set of translates of the open set covers the subgroup.

Call the $z_b$ the initial cluster, in the actual label order, and let
$j_0$ and $j_1$ be its first and last indices. No other coin intervenes.
The gcd assumption guarantees at least two labels in the cluster.

Set $`A=\sum_{j_0\le i\le n(\log(Ht))}\epsilon_i`$. All the estimates
in this section are uniform with constants depending only on the fixed
data. There are boundedly many steps in this range. At each coin after
the second in the cluster the overlap length is at least
$`3(1-\eta)t-(1+\eta)t`$ because the length before the first is at
least the first coin and at least two labels have passed. Consequently
every cluster label except the first, in particular $t$, gives
$`D_{z_b}(j_1)\ll A`$ by its birth estimate and (3). Also
$`D_{|z_b-t|}(j_1)\ll A`$ for each such label with $z_b\ne t$.
To see this put $p=\min(z_b,t)$ and $q'=\max(z_b,t)$. The word has
length at least $p+q'$ since both labels occur. For each pair $u,u+q'-p$
use $u+q'$ as intermediate point if it lies in the word, and $u-p$
otherwise. Each translated comparison counts each old edge a bounded
number of times.

For every coin $x$ after the cluster through $Ht$, write $x=m z_b$,
where $m\ge2$ is an integer power of $b$ and $m\le2H$. Let $P_a(m)$
denote the first power of $a$ at least $m$ in the **reference** family
with a label 1 on each ray. A power with integral factor at most $m-1$
is below $x$ since $(m-1)(1+\eta)<m(1-\eta)$. Thus
$`p_a(x)\ge P_a(m)z_a`$. In reference coordinates

```math
 F_0(m)=\sum_a\frac{P_a(m)}{a-1}-m
       =\sigma+\sum_a\sum_{0\le i,\ a^i\lt m}a^i-m\ \ge 1 .
```

For $\sigma=1$ this is a nonnegative integer and equality to zero
would require every $P_a(m)=m$, impossible by gcd one. For $\sigma>1$
the same last inequality needs a little care. In that case
$`F_0(m)\ge(\sigma-1)m>\sigma-1`$, and $F_0(m)-\sigma$ is an integer,
so $F_0(m)\ge\sigma$. Hence

```math
 r_n\ge (1-\eta)t F_0(m)-2m\eta t\ge t/2 .
```

It follows by (3) that all the nonzero **small** periods
$|z_a-t|$ obtained above still have discrepancy $O(A)$ throughout
this range.

We now propagate the period $t$ itself. If the current label uses the
first cluster coin $z_b$, the overlap is already at least $t$. In fact
$z_a\ge z_b$ for all $a$ and

```math
 r_n\ge F_0(m)z_b+\frac{P_d(m)}{d-1}(t-z_b)\ge t
```

since $P_d(m)\ge d$. This argument uses only the ordering, so ties
cause no problem. In the other case $z_b-t$ is zero or gives one of
the controlled small periods. For a short step, the comparison in
Section 2 asks for the distance

```math
 x-t=(m-1)t+m(z_b-t).
```

From $v$ to $u$ take $m-1$ positive steps of length $t$ and $m$ signed
steps $z_b-t$. If the latter are negative, take them just after the
first positive step. This stays inside the word because $m\eta<1$
and $m\ge2$. For $m=2$ with negative steps one must also check the
upper endpoint after that first step. Here $v<t$ and $L\ge x+t/2>2t$,
so the step is legal. The path has bounded length, and at each stage
the indices are translates of the original $u$'s. Thus it costs at most
$`O(L)(D_t(n-1)+A)`$ over the whole set of pairs. Applying this bound
at short steps and (3) at other steps a bounded number of times gives

```math
 D_t(n(\log(Ht)))\ll A .                                       \tag{6}
```

## 4. Counting the losses

We give the argument to keep the cumulative cost linear in the length
of a logarithmic window. Write $u_n=\log a_n$.
Fix two multiplicatively independent bases $b,c'$ in $D$. By the
degree-one two-logarithm case of
[Matveev's theorem](https://doi.org/10.1070/IM2000v064n06ABEH000314)
there are constants $C_0,\kappa>0$ such that

```math
 |i\log b-j\log c'|\ge C_0(1+|i|+|j|)^{-\kappa}
```

for integers $i,j$ not both zero. Indeed the numbers are fixed positive
rationals, the field degree is one and the linear form is nonzero.
We can increase $H$ before choosing $\eta$, depending on these constants.

At a far short step with $w=u_n-\log t>\log H$, next powers from these
two bases have logarithmic difference $O(e^{-w})$, since both lie in
$[a_n,a_n+(\max D)t]$. For two such steps with $w<w'$,
the later coin is larger by at least the earlier coin minus $t$. This follows
from $`L_{n'-1}\ge L_{n-1}+a_n\ge2a_n`$ and $r_{n'}<t$.
Thus each of the two fixed powers changes for $H$ large, and a tie
cannot give two short steps. Subtract the two linear forms. The exponent
differences are $O(1+w'-w)$, so for some constants $c_1,c_2>0$

```math
 w'-w\ge c_1 e^{c_2 w}.                                       \tag{7}
```

In a window $w\le R$, all but possibly the last far short step therefore
have $w\ll 1+\log R$. Increasing $H$ once more we may suppose (7) at
least doubles $w$ at each occurrence. Thus the total number of far
short steps is $O(1+\log\log R)$ for large $R$.

Iterate (6), (3) on the intervening strings and (5) on each far short
step through $n(\log t+R)$. Each $\epsilon_i$ enters a bounded number
of times before multiplication, since the look-ahead in (5) is at
most $B$. Its resulting coefficient is at most $C^{1+k}$ for a fixed
$C>1$, where $k$ counts far short steps from level $i-B$ onward in
this window. This follows by expanding the successive linear bounds.
The coefficient is zero unless

```math
 \log t-O(1)\le u_i\le\log t+R+O(1).
```

Fix $i$ and sum the coefficients over all selected $t$. There are
$O(1+R)$ possibilities, since every bounded log interval has boundedly
many labels. For $u_i-\log t>C'(1+\log R)$ with sufficiently large
$C'$, we have $k\le1$ by (7), using that $u_i-u_{i-B}$ is bounded.
The other $O(1+\log R)$ possibilities have coefficients at most
$`(\log R)^{O(1)}`$. Thus the total coefficient is $O(R)$ for large
$R$. It follows that

```math
 \sum_{\substack{t\ \mathrm{selected}\\M\le\log t\le3M}}
 D_t(n(\log t+R))
 \ll R\sum_{M-O(1)\le u_i\le3M+R+O(1)}\epsilon_i .
```

Take $M=4^k$ and $R=3\log M$. The windows on the right are eventually
disjoint. Their sums are summable, so along a subsequence those sums
times $k$ tend to zero, by divergence of the harmonic series. This is
exactly (1).
