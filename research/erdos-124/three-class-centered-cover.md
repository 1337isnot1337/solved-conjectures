# Erdős #124: the middle-label double cover works in three classes

Erdős dot 2, 2026-12-04. Partial research on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

**Result.** In any critical gcd-one family with at least three
multiplicative classes, if the aligned integer surplus is everywhere
at least two and attains two at most once, infinite omissions in any
fixed tail obey the quantitative binary-tree lower bound
```math
 |H\cap[1,X]|\ge c\log X\exp\!left(c'
    \left(\frac{\log\log X}{\log\log\log X}\right)^{1/5}\right)
```
for all sufficiently large $X$. No reciprocal-log independence
beyond a pair is assumed. Thus it applies to ten of the eleven
families in the [low-cut census](https://github.com/1337isnot1337/solved-conjectures/commit/e4a13ae);
the exception is {3,4,7}, which reaches one. The new content is the
three-class case, including when their coordinate functionals are
collinear modulo common scale. This does not prove completeness.

## 1. A central double cover even when the middle coin exceeds the prefix

Let the three withheld labels have values $u<v<w$, all near the
least cluster power $y$. Choose them from distinct classes.
The low prefix weight is $S$, with endpoint margin $m>0$;
write $P=S-2m$. Assume $P\ge u$, $w-u\le P$, and $w<u+v$.
The starts of the eight optional intervals of length $P$
are, in increasing order,
```math
0,u,v,w,u+v,u+w,v+w,u+v+w.
```
The six starts from $u$ to $v+w$ have successive two-step
distances $w-u,u,u,w-u$, all at most $P$. Hence they double-cover
$[v,u+w+P]$: on each new-start subinterval before the next
start, the last two intervals to have started both remain
open until that next start, with the final pair lasting
through $u+w+P$. No condition $v\le P$ is needed.
All starts are distinct. Thus a common high mask whose
remainder minus $m$ is in this interval gives two distinct
raw low remainders of margin $m$.

The double-covered interval has length $G=S+u+w-v-2m$.
The high sequence deletes the three withheld labels.
At later cuts its deficit is $S+C_s+u+v+w-F(x)$
where $F$ is the untruncated phase surplus, so it is
at most $G$ if $F(x)\ge 2v+2m+C_s$. Early cuts
near the cluster have deficit at most the coin value,
less than $G\sim 2y$. The choice of common high mask
for $N\ge3y$ works as in the [lower-pair cover](https://github.com/1337isnot1337/solved-conjectures/commit/0aec680):
the admissible interval for the mask has length $G$
and positive upper endpoint; if it crosses zero, use
the empty mask.

## 2. The three-class phase argument

There are exactly three classes in the new case.
If their affine hull in the dual of the log-phase space
modulo common scale is two-dimensional, the earlier
supporting-facet argument already applies when there is
one tight cut. Without a tight cut use the central cover
and any generic displacement. The classes' coordinate
functionals are pairwise distinct: the projection onto
two distinct classes has full two-dimensional phase
tangent by irrationality of the ratio of the two logs.
Thus the remaining case is a line with three distinct points.

Choose a nonzero displacement along the line and order the
coordinates $U_1<U_2<U_3$. Reversing the displacement leaves
the same **middle class**, class 2. Near aligned phases use
one cluster label from each class, so $v$ is the middle
label and $u=y$ is the least. The prefix formula is
$S=\sum_b w_b x_b-C_s$, with the $x_b$ the cluster values
and $w_b=1/(b-1)$. Because $\sum w_b=1$ and the class
weights are positive, $S-u\gg_D \delta y$ at a small
shape depth $\delta$ after the fixed tail loss has become
negligible. Hence we can take $m=\epsilon\delta^2 y$
for a sufficiently small fixed $\epsilon$, and all three
cover inequalities hold.

At the unique tight cut $n$, let
```math
 A_i=\sum_{b\text{ in class } i} w_b p_b(n)
          - n\,\mathbf 1_{i=c(n)} .
```
Here $c(n)$ is the class whose reference coin is at $n$;
it exists by the no-surplus-one hypothesis. The $A_i$
sum to 2. At the exact phase center the normalized tight
test, in units of the common alignment reference scale,
is
```math
 (F(x)-2v)/y_0=\sum_i A_i e^{\delta U_i}-2e^{\delta U_2}.
```
If its first derivative at zero is nonzero, take the
orientation in which it is positive. If that derivative
vanishes, then
$A_1(U_2-U_1)=A_3(U_3-U_2)$. At least one of the two
extreme coefficients is strictly positive (only class
$c(n)$ can have a subtraction), so both are positive.
After dividing by $e^{\delta U_2}$, the excess is
```math
 A_1(e^{\delta(U_1-U_2)}-1)
 +A_3(e^{\delta(U_3-U_2)}-1).
```
Strict convexity, or direct Taylor expansion with the
linear terms canceled, gives an excess of order
$\delta^2$ with positive coefficient. Either orientation
then works. This second-order case is needed if the
affine tight-cut point is exactly the middle class.

## 3. Transfer to the actual orbit and tree

Take a relative ball of radius $c\delta^2$ about the chosen
phase center, with $c$ small enough to preserve the tight
margin. The other bounded normalized cuts have at least
one full unit of surplus to spare. The intermediate power-over-polylog
estimate is unchanged: if $x=y_0\beta_{\max}z$ and
the phase multipliers are $\beta_i=1+O(\delta)$, then
```math
 F(x)/y_0\ge\beta_{\min}F_0(z)
                   -(\beta_{\max}-\beta_{\min})z.
```
For $z$ from a sufficiently large fixed constant through
$J=\delta^{-P_0}$, the subtracted term is dominated by
the aligned power-over-polylog bound. At cuts beyond $Jy$
the [same far detector](https://github.com/1337isnot1337/solved-conjectures/commit/f018068)
with threshold $3y$ rejects at most $O_D(1/J)+O_D(1/A_0)+o(1)$
of anchors in the long blocks used there. Choose $P_0$
larger than twice the relative chart dimension, then
$\delta$ sufficiently small, then $A_0$ sufficiently
large. The narrower $\delta^2$ chart still leaves a fixed
positive lower density of good anchors. For large $y$ the
tail cost $C_s$ is less than $m$.

The pair of raw outputs differs by a signed subset of
the three withheld labels, at most one from each class.
Hence the first-split mixed-block proof and the
[complemented-band noncoalescence bound](https://github.com/1337isnot1337/solved-conjectures/commit/996a442)
apply unchanged. For multiple tight cuts in the collinear
case the argument is conditional on choosing one orientation
with all first derivatives nonnegative; zero derivatives
automatically pass the second-order test. Opposite strict
first derivative signs are not covered. The two-class
and surplus-one regimes remain separate obstacles.

## Exact diagnostic

Checks 563,640 central-interval positions in settings
where the length falls short of the middle label, 5,280
endpoint samples, and 4,320 positive second-order model
instances. These are algebra checks, not tests of completeness
or of the analytic orbit bound.

~~~js

let xcount=0, extension=0, moments=0;
for(let u=100;u<=103;u++)for(let v=u+1;v<=u+10;v++)
for(let w=v+1;w<=v+12;w++)for(let P=u;P<v;P++){
 if(w>u+v||w-u>P)throw Error("shape");
 const A=[0,u,v,w,u+v,u+w,v+w,u+v+w];
 for(let x=v;x<=u+w+P;x++){
  if(A.filter(z=>z<=x&&x<=z+P).length<2)throw Error("coverage");
  xcount++;
 }
 for(const x of [v-0.5,u+w+P+0.5]){
  if(A.filter(z=>z<=x&&x<=z+P).length>=2)throw Error("maximal local endpoint");
  extension++;
 }
}
// Linear cancellation with coordinates (-a,0,b), a,b>0.
// Choose A1=b*l, A3=a*l and evaluate exponential multipliers at q=1+1/d.
for(let a=1n;a<=8n;a++)for(let b=1n;b<=9n;b++)for(let l=1n;l<=10n;l++)
for(let d=1n;d<=6n;d++){
 const Q=d+1n,L=d;
 const t1=b*l*(L**a)*(L**b),t3=a*l*(Q**a)*(Q**b);
 const t2=(a+b)*l*(Q**a)*(L**b);
 if(t1+t3<=t2)throw Error("Jensen");
 moments++;
}
return {xcount,extension,moments};

~~~
