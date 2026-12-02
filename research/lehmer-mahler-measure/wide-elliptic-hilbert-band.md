# A wider physical Hilbert band and the exact discriminant-loss target

The original binary coefficient Riesz vector satisfies
$`\|q\|^2\le\|\Phi\|^2D_F^{-1/2}C_w^d`$ with $`C_w<220`$.
This strengthens the [elliptic band estimate](elliptic-hilbert-band.md)
on the same physical source. Combined with the actual quaternion
source, density and orbit bounds, it makes the weaker condition
$`\eta_{\rm gen}\ge L D_F^{-1}\exp(-o(d))`$ a sufficient remaining
target along hypothetical Salem sequences tending to one, where
$`L`$ is the primitive positive period.
That lower overlap is not proved here.

Let $`F`$ be totally real of degree $`d`$, and let $`P`$ be a
half-open fundamental parallelepiped for $`O_F\subset\mathbb R^d`$.
Set

```math
\begin{gathered}
a=\frac1{25},\qquad b=\frac15,\qquad
\mathcal B=P\times(a,b)^d,
\\ j_w=\int_a^b e^{-4\pi y}\frac{dy}{y},\qquad
C_w=\frac{110}{j_w}.
\end{gathered}
\tag{WB1}
```

For the original binary coefficient Riesz vector $`q=Q_\Phi`$,
with the physical unitary coefficient norm, the assertion is

```math
\|q\|^2\le\|\Phi\|^2D_F^{-1/2}C_w^d,\qquad C_w<220.
\tag{WB2}
```

The translations, coefficient functional and quotient measure are
the ones in the [physical Hilbert band proof](hilbert-km-curve-adjunction.md#8-a-hilbert-band-with-uniformly-bounded-orbit-multiplicity).

## 1. Count actual lower rows

The norm-packing rule is exact: a rectangle of side lengths
$`\ell_i`$ contains at most $`\prod_i(\lfloor\ell_i\rfloor+1)`$
points of $`O_F`$. Partition each side into that many intervals
of length less than one. Two distinct algebraic integers in the
same product box would have a nonzero integer norm of absolute
value less than one. This argument does not assume independent
embeddings.

For $`z=x+iy\in\mathcal B`$ and $`g\in SL_2(O_F)`$ carrying it
back into $`\mathcal B`$, write $`(c,e)`$ for its lower row.
At each real place, putting $`r=y/a\in(1,5)`$, the height formula
gives

```math
(cx+e)^2+c^2y^2\le y/a=r.
```

For fixed $`c`$, the permitted $`e`$ interval has length
$`w(c)=2\sqrt{r-c^2y^2}`$ when the radicand is nonnegative.
Since $`w<2\sqrt5<5`$, its packing factor is

```math
\lfloor w\rfloor+1=\sum_{k=0}^4 1_{\{w\ge k\}}.
```

Expand the product of these indicators over all real places.
For each tuple $`(k_i)`$, the allowed $`c_i`$ interval has length

```math
\frac{2\sqrt{r_i-k_i^2/4}}{y_i}
=\frac{50}{r_i}\sqrt{r_i-k_i^2/4},
```

provided $`r_i\ge k_i^2/4`$; empty intervals contribute zero.
Apply norm-packing again and factor the sum. The number of actual
lower rows is at most $`\prod_i S(r_i)`$, where

```math
S(r)=\sum_{\substack{0\le k\le4\\k^2/4\le r}}
\left(\left\lfloor\frac{50\sqrt{r-k^2/4}}r\right\rfloor+1\right).
\tag{WB3}
```

A zero-radicand interval is allowed and gives a factor one.
Define $`F_m(r)=\sum_{k=0}^m\sqrt{r-k^2/4}`$ on
$`r\ge m^2/4`$. Then

```math
S(r)\le\frac{50F_m(r)}r+(m+1),
\qquad m=\min(4,\lfloor2\sqrt r\rfloor).
\tag{WB4}
```

## 2. A uniform square-root bound

We prove $`F_m(r)/r<21/10`$ for $`1<r<5`$.
For $`1\le r\le9/4`$ only $`k\le2`$ contributes, apart from
the zero term $`k=3`$ at the upper endpoint. Concavity bounds
$`F_2(r)=\sqrt r+\sqrt{r-1/4}+\sqrt{r-1}`$ by its tangent
$`Ar+B`$ at $`r=6/5`$, where

```math
\begin{aligned}
A&=\frac12\left(\sqrt{\frac56}+\sqrt{\frac{20}{19}}+\sqrt5\right),
\\ A+B&=\frac{11}{10}\sqrt{\frac56}
       +\frac{17}{20}\sqrt{\frac{20}{19}}+\frac1{10}\sqrt5.
\end{aligned}
```

The rational bounds
$`\sqrt{5/6}<9129/10000`$,
$`\sqrt{20/19}<513/500`$ and
$`\sqrt5<22361/10000`$, each checked by squaring, give
$`A<21/10`$ and $`A+B<21/10`$. Thus
$`Ar+B=(A+B)+A(r-1)<(21/10)r`$ for $`r\ge1`$.
This is the same tangent estimate used in the earlier band proof.

For $`9/4\le r\le4`$, use the tangent of $`F_3`$ at $`r=3`$.
Its slope and intercept are

```math
A=\frac{\sqrt3}{2}+\frac1{\sqrt{11}}+\frac{\sqrt2}{4},
\qquad
B=\frac5{2\sqrt{11}}+\frac{\sqrt2}{4}>0.
```

Concavity gives

```math
\begin{aligned}
\frac{F_3(r)}r
&\le A+\frac Br
\le A+\frac{4B}{9}
=\frac{\sqrt3}{2}+\frac{19}{9\sqrt{11}}+\frac{13\sqrt2}{36}
\\ &<\frac78+\frac{19}{27}+\frac{65}{126}
=\frac{3167}{1512}
=\frac{21}{10}-\frac{41}{7560}.
\end{aligned}
\tag{WB5}
```

Here $`\sqrt3<7/4`$, $`\sqrt{11}>3`$ and $`\sqrt2<10/7`$,
all verified by squaring. The $`k=4`$ term is zero at the upper
endpoint.

For $`4\le r\le5`$, use the tangent of $`F_4`$ at $`r=5`$:

```math
\begin{aligned}
A&=\frac34+\frac1{2\sqrt5}+\frac1{\sqrt{19}}+\frac1{\sqrt{11}},
\\ B&=\frac{\sqrt5}{2}+\frac9{2\sqrt{19}}
       +\frac1{2\sqrt{11}}-\frac34>0.
\end{aligned}
```

Consequently

```math
\begin{aligned}
\frac{F_4(r)}r
&\le A+\frac B4
=\frac9{16}+\frac9{8\sqrt5}
       +\frac{17}{8\sqrt{19}}+\frac9{8\sqrt{11}}
\\ &<\frac9{16}+\frac9{16}+\frac{17}{32}+\frac38
=\frac{65}{32}<\frac{21}{10}.
\end{aligned}
\tag{WB6}
```

The inequalities use $`\sqrt5>2`$, $`\sqrt{19}>4`$ and
$`\sqrt{11}>3`$. The concave sums are continuous at their
endpoint square roots, and the tangents are taken where every
radicand is positive. In particular the tangent at five bounds
the whole interval to its left.

WB4 now gives $`S(r)<105+5=110`$. Hence every $`SL_2(O_F)`$
orbit meets $`\mathcal B`$ at most $`110^d`$ times.
For a fixed unimodular lower row, two upper rows differ by
$`\lambda(c,e)`$ with $`\lambda\in O_F`$: if $`(a_0,b_0)`$
is one upper row, then
$`\lambda=a_0\Delta b-b_0\Delta a`$. The two images differ by
translation $`\lambda`$, so at most one lies in the half-open
$`P`$. Counting matrices only overcounts stabilizer
identifications. The same bound holds for every subgroup used
by the original band construction.

## 3. An exact rational lower bound for the integral

Use $`\pi<22/7`$ and put $`u=88/175`$, $`v=88/35`$.
Monotonicity in $`\pi`$, substitution $`t=4\pi y`$ and the
degree-seven odd Taylor lower bound for $`e^{-t}`$ give

```math
j_w>\log5+\sum_{k=1}^7\frac{(-1)^k(v^k-u^k)}{k\,k!}.
```

The integral remainder in this Taylor bound is positive for
$`t>0`$. The positive series
$`\log5=2\sum_{m\ge0}(2/3)^{2m+1}/(2m+1)`$ can be truncated
after $`m=4`$ for a lower bound. Exact rational arithmetic gives

```math
\begin{aligned}
&2\sum_{m=0}^4\frac{(2/3)^{2m+1}}{2m+1}
 +\sum_{k=1}^7\frac{(-1)^k(v^k-u^k)}{k\,k!}-\frac12
\\ &\hspace{12mm}
=\frac{10700267113174856240767}
        {436311060743957519531250}>0.
\end{aligned}
\tag{WB7}
```

Thus $`j_w>1/2`$. No numerical quadrature enters this certificate.

## 4. The same coefficient source and the remaining overlap target

Parseval in the physical band gives
$`\sqrt{D_F}\,j_w^d|a_f(\Phi,1)|^2/\|\Phi\|^2`$ as a lower
bound for its vector norm. The orbit multiplicity is at most
$`110^d`$, so the squared norm of the original Petersson
coefficient functional is at most
$`\|\Phi\|^2D_F^{-1/2}(110/j_w)^d`$. This proves WB2.
The source and physical measure are unchanged; no compact index
or probability-normalization factor is added.

Thus $`C_H`$ can be replaced by $`C_w<220`$ in the
[actual source baseline](quaternion-auxiliary-rallis-interface.md#4-physical-norm-scalar-evaluation-and-the-source-scale),
the [mass/volume cancellation](quaternion-marked-density.md#4-mass-and-source-cancellation-without-the-missing-overlap)
and the [rank conclusion](quaternion-auxiliary-orbit-rank.md#7-the-exact-remaining-overlap-budget).
With the unchanged definitions of $`\rho_{\mathfrak m}`$ and
$`\eta_{\rm gen}`$ this gives

```math
r(h_{\min})\frac{\mathcal V_G}{m_H}N_{\min}
\le4\pi^2\rho_{\mathfrak m}D_F^{-1}
\left(\frac{3C_w}{8\pi^4}\right)^d
\frac{\exp(o(d))}{\eta_{\rm gen}}.
\tag{WB8}
```

The classical bound $`\pi>25/8`$ and $`C_w<220`$ imply

```math
\frac{3C_w}{8\pi^4}
<\frac{660\cdot512}{390625}
=\frac{337920}{390625}
<\frac78<1.
\tag{WB9}
```

Therefore the actual lower bound

```math
\eta_{\rm gen}\ge D_F^{-1}\exp(-o(d))
\tag{WB10}
```

along every hypothetical Salem sequence tending to one would
force the left side of WB8 to tend to zero exponentially, since
$`\rho_{\mathfrak m}\le1`$. The period-two tube inequality says
$`L\ge2A_5(R)`$ divided by that left side. Any fixed positive
admissible collar radius would then contradict $`L\to0`$.
Such a collar exists eventually by the
[arithmetic Margulis argument for this actual source](quaternion-auxiliary-rallis-interface.md#11-axis-classification-and-disjoint-collars-in-dimension-five).
The rank, scalar, mass and marked-volume factors are exactly those
in the linked proofs. Degrees tend to infinity along such a
sequence by finiteness of algebraic integers of bounded degree
and bounded Mahler measure. WB10 is only a sufficient target;
its lower bound remains unproved.

The exact tube inequality gives a weaker sufficient condition:

```math
\eta_{\rm gen}\ge L D_F^{-1}\exp(-o(d)).
\tag{WB11}
```

Indeed, write $`\mathrm{Cost}`$ for the left side of WB8.
The tube inequality is $`L\,\mathrm{Cost}\ge2A_5(R)`$.
Under WB11, multiplying WB8 by $`L`$ cancels its period factor
and gives

```math
L\,\mathrm{Cost}
\le4\pi^2\rho_{\mathfrak m}
\left(\frac{3C_w}{8\pi^4}\right)^d\exp(o(d))
\longrightarrow0,
```

contradicting any fixed positive admissible collar radius.
This corollary changes neither the actual source nor its period
normalization. WB11 also remains unproved; the available upper
bound for the binary torus lift supplies no lower overlap.

## Written-proof review

The coordinating researcher derived and read the complete WB1–WB10
draft. The tensor and five-flow researchers independently read the
entire argument and reopened the complete elliptic-band proof and
the physical HB coefficient/norm interface. The tangent estimates,
the exact rational certificate WB7 and the substitution into the
symbolic QO budget passed. The rational certificates were also
recomputed with exact fractions. No floating-point computation is
used as proof evidence.

The additional sufficient condition WB11 follows by multiplying the
same bound by the actual period before applying the tube inequality.
The coordinating, tensor, three-flow and five-flow researchers each
checked this algebraic corollary.

The author read the complete saved conversion and checked all local
dependency targets, scoped Markdown and repair idempotence. The
coordinating and five-flow researchers read the complete saved proof
and all final corollary, link and receipt changes. The three-flow
researcher checked WB11 and the navigation consequences, while its
complete new-proof saved review concerned QO. All three reviewed the
package's exact H6/QD consequence and navigation deltas. No lower
overlap or full Lehmer conclusion is asserted.
