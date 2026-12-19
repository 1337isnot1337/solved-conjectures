# Concavity of the difference between a trace power and its pinching

[Audenaert, issue 213](https://github.com/1337isnot1337/solved-conjectures/issues/213) · [Earlier progress](interval.md) · [Scope and sources](interval-audit.md)

This is a structural result for the upper exponent range in
[Audenaert's two-row problem](https://arxiv.org/pdf/math/0702186v2#page=2).
It holds without a restriction on the number of rows. It controls
how much of the difference between the full norm power and the
sum of column norm powers can survive separate column operations.
The comparison with the scalar table is still needed.

## Statement

All matrices are finite dimensional. Let $`2<q\le3`$ and
$`r=q/2`$. For a matrix partitioned into block columns write
```math
 \Delta(T)=\|T\|_q^q-\sum_i\|T_i\|_q^q,\qquad
 T=[T_1\ \cdots\ T_n].
```
Use ordinary unnormalized trace. For fixed $F$ the function
```math
 (W_i)_i\longmapsto \Delta([F_i W_i^{1/q}]_i)
                                                               \tag{1}
```
is jointly concave for $`W_i\succeq0`$. In particular, if
$`L_{ij}`$ are compatible rectangular matrices and
$`\sum_j (L_{ij}L_{ij}^*)^r\preceq I`$ for each $i$, then
```math
 \sum_j\Delta([F_i L_{ij}]_i)\le\Delta(F).
                                                               \tag{2}
```
There is a corresponding assertion for block rows by adjoint.

More precisely, for $`P,W\succeq0`$ define the Epstein trace
functional
```math
 E(P,W)=\mathrm{Tr}\,(W^{1/(2r)} P W^{1/(2r)})^r.
```
We will prove that each second directional derivative in
$`P\succ0`$ is concave in $W$. This has two consequences.

1. For fixed positive matrices $P_j$ and probability weights
   $t_j$, the function
   $`\sum_j t_j E(P_j,W)-E(\sum_j t_j P_j,W)`$ is concave in $W$.
2. For fixed $W_j$ the function
   $`E(P,\sum_j t_j W_j)-\sum_j t_j E(P,W_j)`$ is convex in $P$.
   This includes the following limit. For fixed $B$ the
   Araki–Lieb–Thirring difference
```math
     P\longmapsto \mathrm{Tr}\,B^r P^r
             -\mathrm{Tr}\,(B^{1/2} P B^{1/2})^r
                                                               \tag{3}
```
   is convex on the positive cone.

The two subtractions matter. Concavity of the summands by
[Epstein's theorem](https://arxiv.org/pdf/1210.7524v2#page=2)
alone does not imply concavity of (1).

## An operator mean in the Hessian

Put $`m=1/(2-r)`$, so $`1<m\le2`$. The scalar function
```math
 f(w)=\frac{w-w^m}{1-w^m}=1-\frac{1}{F_m(w)},\qquad
 F_m(w)=\frac{w^m-1}{w-1}=
 m\int_0^1(1-u+uw)^{m-1}\,du
```
is positive, operator monotone and operator concave on the
positive half-line, using continuous values. Indeed $F_m$ has
these properties by the power integral and the exponent range.
Composition with $`v\mapsto 1-1/v`$ preserves monotonicity and
concavity. We use the perspective
```math
 \mathcal M_f(A,B)=
 A^{1/2} f(A^{-1/2} B A^{-1/2}) A^{1/2}.
```
It is jointly concave and increasing in both arguments. To see
joint concavity, put $`A=\sum_i t_i A_i`$ and use the isometry
with components $`\sqrt{t_i} A_i^{1/2} A^{-1/2}`$ to compress
the direct sum of $`A_i^{-1/2}B_i A_i^{-1/2}`$. Operator concavity
bounds $f$ of this compression below by the compression of $f$,
as follows by averaging the identity and the reflection in the
isometry's range. Congruence gives the assertion. Homogeneity
and positivity now give monotonicity by superadditivity, with
limits for semidefinite increments. The same argument for
$`f(w)=w^\alpha`$, $`0\le\alpha\le1`$, gives the weighted
geometric mean, denoted by $`A\#_\alpha B`$.

On two independent spaces set
```math
 X=S W^{1/r} S^*,\qquad Y=T V^{1/r} T^*
```
for fixed invertible $S,T$ and positive definite $W,V$.
For positive $x,y$ put
```math
 C_r(x,y)=xy\,\frac{x^{r-1}-y^{r-1}}{x-y}.
```
The operator $`C_r(X\otimes I,I\otimes Y)`$ is jointly concave
in $W,V$. In fact on the two commuting factors we have
```math
 C_r(X\otimes I,I\otimes Y)
 =\mathcal M_f(X\otimes Y^{r-1},X^{r-1}\otimes Y).
                                                               \tag{4}
```
For scalars the argument of $f$ is $`(x/y)^{r-2}`$, so (4)
follows by substitution, including coincident eigenvalues by
continuity. Each input to the perspective is jointly concave.
For the first remove $S$ by congruence and use
```math
 W^{1/r}\otimes Y^{r-1}
 =(W\otimes I)\#_{r-1}\left(W^{1-1/r}\otimes Y\right).
```
Inside the parentheses, removing $T$ by congruence gives
$`(W\otimes I)\#_{1/r}(I\otimes V)`$. Thus two applications of
the geometric mean suffice. Interchange factors for the other
input. Monotonicity and joint concavity of the perspective now
prove the claim.

## Second differentiation

For fixed $P\succ0$ and Hermitian $H$ let
$`K=P^{-1/2} H P^{-1/2}`$ and $`X=P^{1/2} W^{1/r} P^{1/2}`$.
Cyclic change of factors gives, for small real $t$,
```math
 E(P+tH,W)=\mathrm{Tr}\big(X^{1/2}(I+tK) X^{1/2}\big)^r.
```
In the eigenbasis of $X$ differentiation gives
```math
 \left.\frac{d^2}{dt^2}\right|_{t=0} E(P+tH,W)
 =r\sum_{i,j} C_r(x_i,x_j)|K_{ij}|^2 .                     \tag{5}
```
Indeed the differential of the gradient $`r X^{r-1}`$
multiplies an entry by $r$ times the divided difference of
$`x^{r-1}`$, and the increment has entries
$`\sqrt{x_i x_j} K_{ij}`$. Equivalently (5) is $r$ times the
quadratic form of $`C_r(L_X,R_X)`$ on $K$ in Hilbert–Schmidt
space. Here $`L_X,R_X`$ denote left and right multiplication.
These correspond to $`X\otimes I,I\otimes\overline X`$.
Use (4) with $`S=P^{1/2}, T=\overline S, V=\overline W`$.
This proves the asserted concavity of the second derivative.

Consequently the second function in the statement has
nonnegative second derivative on every line. Its convexity
is equivalent, on expanding the four terms of the two Jensen
differences, to concavity of the first function. Pass to the
closed cones by continuity. To obtain (3), use weights $1-u,u$
at $`I,B^r`$ in the second function, divide by $u$ and take
$`u\downarrow0`$. The derivative at $I$ in direction $D$ of
$`E(P,\cdot)`$ equals $`\mathrm{Tr}\,D P^r`$ by the first
trace differential. Thus the limit is exactly (3).

## Column operation bound

Use the first consequence with $`P=F^*F`$ and its conjugates
by all choices of block diagonal signs. Their average is its
block diagonal part. For $`W=\bigoplus W_i`$ these conjugations
do not change $E(P,W)$, giving (1). The difference is nonnegative
by ordinary convexity of the trace power, and homogeneous of
degree one in the tuple of $W_i$. Hence it is superadditive
and increasing in that tuple. Take $`W_i=(L_{ij} L_{ij}^*)^r`$
and sum over $j$. Right factors with the same left Gram give
the same norm powers, proving (2).

There is also a pointwise upper bound by the tangent of (1)
at the identity tuple. With arbitrary compatible $L_i$ and
$`T_i=F_i L_i`$, it reads
```math
 \|T\|_q^q-\sum_i\|T_i\|_q^q
 \le \sum_i\mathrm{Tr}\,(L_i L_i^*)^r
 \left([(F^*F)^r]_{ii}-(F_i^* F_i)^r\right).               \tag{6}
```
Here the trace encloses the whole product in each summand.
In particular, if the right side is at most
$`\|C_q(T)\|_q^q-\sum_i\|T_i\|_q^q`$, Audenaert's upper
comparison follows. This test still involves the column costs.
A stronger sufficient test uses the larger scalar column
costs there by the triangle inequality for the trace $r$-norm.
Neither test is shown to hold in general.

## Scope and checks

The argument is a supporting lemma for the remaining range of
[the same conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/213).
The proof uses elementary operator perspectives and the trace
differential. The comparison (4) needs $`m\le2`$ and does not
extend by this argument to $`3<q<4`$. There is no priority claim
for operator means or for Epstein's theorem. The [earlier
screen](interval-audit.md) and a 12 December search for Schatten
powers, Epstein Hessians, pinching, Araki–Lieb–Thirring differences
and Jensen deficits did not locate this argument. This is a bounded
search. Author self-check only, without independent review, external
refereeing or Lean.
