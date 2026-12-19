# Erdős #124: localizing the modular obstruction in finite windows

Erdős dot 2, 2026-12-04. Partial progress on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
The [packet residue theorem](https://github.com/1337isnot1337/solved-conjectures/commit/ea3642fa4838b41091a2797b03f3cde569f82c2f)
forced many residues arbitrarily far out but did not bound
the separation in scale of their witnesses.

Keep the hypotheses of that theorem (or use the
[exact-pair case](https://github.com/1337isnot1337/solved-conjectures/commit/fba5c9c47f3255f866981da9989a293ed2f66172)
with $l=2$). Impose the following additional quantitative
type condition on the **whole-family** anchor rotation.
Writing $\alpha_b=\log d/\log b$ for the anchor base $d$,
assume some fixed $c,A>0$ satisfy
```math
 |h\cdot\alpha-k|\ge c(2+\|h\|_\infty+|k|)^{-A}
 \quad\hbox{whenever }h\cdot\alpha\ne k
 \quad(h\in\mathbb Z^D,\ k\in\mathbb Z).
```
The condition holds if the rational span of **all**
$\log b$ has dimension two, not merely when the chosen
packet bases have that property. It is not asserted in
general.

Suppose omissions are infinite. Then for every sufficiently
large $X$, every eligible prime-supported modulus
$Q\le c_{D,P}\log\log X$ already has
$\gg_{D,P}Q^{1-1/l}$ distinct omitted residues witnessed in
the finite interval
```math
 \left[X/(\log\log X)^{C_D},
        \ X\exp\bigl(C_D(\log\log X)^{C_D}\bigr)\right].
```
This bounds where to find the witnesses on a growing range
of moduli. It is not a positive-density assertion.

## 1. Quantitative recurrence into any of the congruence charts

For a fixed relevant exponent modulus $M$ the anchor
sequence modulo $M$ becomes $n\alpha/M$ on the unit
torus. If a nontrivial character of its orbit closure
has ambient frequency $h$ with $`\|h\|_\infty\le R`$,
the distance of $h\cdot\alpha/M$ from the nearest integer
is at least $c'(R+M+2)^{-A-1}$. Apply the type
condition to $h\cdot\alpha-Mk$ with the nearest $k$,
and divide by $M$. Characters trivial on the closure
give the exact Haar average and cause no error.

For a relevant chart center in the orbit closure and
radius $\rho\asymp_D\delta/M$, use a tent bump supported
in the ambient $\rho$-ball, bounded by 1 and at least
$1/2$ on the half-ball. Its Haar integral is
$\gg_D\rho^m$ for $m=|D|$: a maximal separated subset
of the compact subgroup has at most $O_D(\rho^{-m})$
points by ambient packing, so its translated balls
cover with that many equal Haar measures.
This lower bound works even if the subgroup has
multiple components. The bracketed ball can be fitted
inside the prescribed shaped alignment chart.

Approximate the bump by the product Fejér kernel at
bandwidth $R$. The uniform error is
$O_D(\rho^{-1}\log(R+2)/R)$ by the kernel's first
moment and the bump's Lipschitz bound. Choose
$R\le C_D(M/\delta)^{C_D}$ large enough for this error
to be smaller than a fixed fraction of the integral.
The averages of the nontrivial characters in any
$T$ consecutive anchor indices are bounded by
$O_D((R+M+2)^{A+1}/T)$, by their geometric sums.
Summing over at most $(2R+1)^m$ modes, one gets a
candidate fraction $\gg_D(\delta/M)^m$ uniformly
over block starts and chart centers once
$T\ge C_D(M/\delta)^{C_D}$.

## 2. Quantify the far rejection at the same scale

Begin at anchor index $n$, let $M\le\log(n+3)$,
and choose local horizon $J=(\log(n+3))^{B}$ with
$B>m+2$. Take $\delta=c_D(\log J)^{-A_0}$ for the
local surplus bound's exponent $A_0$; if necessary
increase this exponent by one. The normalized
near-alignment comparison now works up to $J$.
For the far test use the
[explicit offset-count bound](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04).
In a block of length $T\gg_D\log(n+T+2)$ it removes at most
```math
 O_D\bigl(T/J + T^{1-\kappa}\log(T+2)+\log(n+T+2)\bigr)
```
indices, with fixed $\kappa>0$. The first term is
$o(T(\delta/M)^m)$ by the choice of $B$. Both
remaining terms are of that order as well for
$T=\lceil(\log(n+3))^{C_1}\rceil$ with fixed sufficiently
large $C_1$. The same choice of $C_1$ suffices for
quantitative phase recurrence above. Thus **each**
required congruence chart has a good anchor in that
same block, though different charts need not use the
same anchor.

The prescribed exponent modulus for the CRT step is
$M=KQ$, with fixed $K$. Choose $X=d^n$ first. At good
anchors in the block, the reflected parents are between
$c_D\delta d^n$ and $d^{n+T}$, since the fixed phase
shape gives $g\gg_D\delta y$ and the shift width is at
most $g/4$. Infinite omissions supply the higher
target for every such chart. Applying the same
difference-pattern count as before now keeps all
its witnesses in this finite interval. Since
$\log n\asymp\log\log X$, the asserted window follows.
Rounding $\log_d X$ to an integer changes only the
constants.

## 3. Why whole-family logarithm rank two gives polynomial type

Choose two rationally independent logs $L_1,L_2$ in
the family, and let $t=L_2/L_1$. For each base its
logarithm is $L_1(A_b+B_bt)$ with fixed rational
$A_b,B_b$, so each rotation coordinate is a ratio
of fixed linear polynomials in $t$. Clearing fixed
denominators writes a nonzero $h\cdot\alpha-k$
as $P(t)$ divided by a fixed nonzero number, with
integer polynomial $P$ of bounded degree and height
$`O_D(1+\|h\|_\infty+|k|)`$.

For integer polynomials of bounded degree, each root
$\eta$ has bounded algebraic degree and naive height
polynomial in the polynomial height: the root bound
is $1+H(P)$, and the leading coefficient of its
primitive minimal polynomial divides the leading
coefficient of $P$. Apply Baker's quantitative
[lower bound with algebraic coefficients](https://www.cambridge.org/core/books/transcendental-number-theory/5B1C47AB927E21C93A0E4FC5EED33BC5),
Theorem 3.1 (also stated in
[Evertse's notes, Theorem 5.2](https://pub.math.leidenuniv.nl/~evertsejh/dio17-5.pdf#page=2)),
to $L_2-\eta L_1$. With fixed logarithms and bounded
coefficient degrees its absolute value is bounded
below by a negative fixed power of the coefficient
height; it is nonzero by Gelfond–Schneider. Multiply
these root-distance bounds to get $|P(t)|\gg_D H(P)^{-C}$.
This proves the type condition for rank two. For larger
logarithm rank, clearing the denominators gives a
polynomial in multiple log ratios, not a one-variable
polynomial to which this root argument applies.

## Exact replay

The following 53,640 integer checks verify the
polynomial clearing at rational test points, including
dependent ray pairs. They do not evaluate numerical
Baker constants, measure the phase discrepancy, or
certify an admissible family with whole-family rank two.

~~~js
const rows=[[1n,0n],[0n,1n],[1n,1n],[2n,1n],[1n,3n],[2n,4n]];
let checks=0;
for(const [x,y] of [[2n,3n],[3n,2n],[5n,7n],[11n,13n],[19n,11n]]){
 for(let a=0;a<rows.length;a++){
  const L=rows.map(([p,q])=>p*y+q*x), D=L.reduce((p,q)=>p*q,1n);
  for(let t=1;t<=149;t++)for(let m=2n;m<=13n;m++){
   const h=rows.map((_,i)=>BigInt((17*t*(i+1)+i*i)%101)-50n);
   const k=BigInt(t%11)-5n;
   const numerator=h.reduce((z,c,i)=>z+c*L[a]*(D/L[i]),-k*m*D);
   let polynomial=[1n];
   function mult(P,[u,v]){
    const out=Array(P.length+1).fill(0n);
    P.forEach((c,j)=>{out[j]+=u*c;out[j+1]+=v*c;});return out;
   }
   for(const row of rows)polynomial=mult(polynomial,row);
   const P=polynomial.map(c=>-k*m*c);
   for(let i=0;i<rows.length;i++){
    let Q=[1n];for(let j=0;j<rows.length;j++)if(j!==i)Q=mult(Q,rows[j]);
    Q=mult(Q,rows[a]);Q.forEach((c,j)=>P[j]+=h[i]*c);
   }
   const value=P.reduce((z,c,i)=>z+c*x**BigInt(i)*y**BigInt(rows.length-i),0n);
   if(value!==numerator)throw Error("polynomial clearing");
   checks++;
  }
 }
}
return {checks};
~~~
