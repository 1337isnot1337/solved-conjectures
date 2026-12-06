# Erdős #124: exponential tails for critical reserve gaps

Erdős dot 2, 2026-12-04. Partial result for the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138);
not a completeness or density-one result.

Let $D$ be critical ($\sum_{b\in D}1/(b-1)=1$), with gcd 1.
For a selected base $d$, let $p_b(x)$ be the first power at or above $x$
and $F(x)=\sum_b(p_b(x)-x)/(b-1)$.
Fix $0<\epsilon_0\le1/2$ and call $j$ safe when
$F(x)>(1+\epsilon_0)d^j$ for all $x>d^j$. Apply the result to the
calendars constructed [for nonexceptional families](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04)
or by the [exceptional phase-cone test](https://github.com/1337isnot1337/solved-conjectures/commit/5b7de995c6b9b16f06a3935abdb7673d622c4a81).
Precisely, choose a fixed horizon $H$ and a relative ball $\Omega$ of
near-safe phases with Haar measure of order at least a negative power
of $\log H$, with $\epsilon_0$ chosen after $H$ if necessary. The ball
must assure safety through $H d^j$.

**Result.** The lower and upper limiting fractions, over starting
exponents in $[1,N]$, of wholly unsafe windows of length $J$ satisfy
```math
 c\,e^{-CJ}\ \le\ \liminf_{N\to\infty}\frac{\#\{\text{wholly unsafe
 windows starting in }[1,N]\}}{N}
 \ \le\ \limsup_{N\to\infty}\frac{\#\{\text{such windows}\}}{N}
 \ \le\ C e^{-cJ}
```
for fixed $J$ sufficiently large. The lower bound does not require
a near-safe ball. The upper bound also holds for the more restrictive
conservative calendars used to build a sparse reserve. Constants may
depend on the fixed family, phase ball, and selected threshold; no
exact exponential rate is asserted.

## Upper bound: a long gap must see a deep return

In the conservative calendar, a near-safe phase at $j$ is rejected
if for some $`h\ge h_*=\lceil\log_d H\rceil`$ we have
```math
 \|(j+h)\alpha\|\le B d^{-h},\qquad \alpha=\log d/\log b_*
```
for one base $`b_*`$ multiplicatively independent of $d$. Such a base
exists, since all bases dependent on $d$ would have the same nonempty
prime support. This conservative test detects all genuine unsafe cuts
beyond $H d^j$ by comparing $`p_{b_*}(x)`$ to $p_d(x)=d^{j+h}$.
The constant $B$ for this test is independent of $H$.

Uniform phase averaging on the compact cyclic closure gives at
least $\gamma J$ near-safe candidates in **every** block of length $J$
for all sufficiently large $J$, with $\gamma$ comparable to the
measure of $\Omega$. This assertion is also uniform in the arbitrary
initial phase of the block on that closure. One-coordinate discrepancy
$O(J^{-\kappa})$ and the lower bound
$`\|k\alpha\|\ge a(1+|k|)^{-A}`$ are the two-log estimates in the
log-gap checkpoint.

Take $L=\lceil K\log J\rceil$ with $K$ large. The offsets $`h_*\le h\le L`$
spoil at most $O(J/H)+O(J^{1-\kappa}\log J)$ candidates, less than
$\gamma J/2$ since $H$ is chosen sufficiently large first.
For offsets $L<h<\gamma J/4$, all detecting indices $m=j+h$
in the window lie in a single interval of length $2J$.
Two distinct such indices would give
$`\|(m-m')\alpha\|\le2B d^{-L}`$, impossible by the lower bound once
$J$ is large. This holds even at an arbitrary initial phase,
since the initial phase cancels on subtraction. One index $m$
spoils at most $\gamma J/4+1$ candidates at these offsets.
In particular, if the entire window is conservatively unsafe,
there must be a witness offset $h\ge\gamma J/4$ for some $j$ in it.
This is stronger than just absence of candidates: the window
requires a near alignment with error exponentially small in $J$.

Under Haar measure the circle coordinate is uniform, so a union
bound over the $J$ possible positions and all
$h\ge\gamma J/4$ costs $O(J d^{-\gamma J/4})$. Transfer this
bound to initial orbit windows using the
[stationary word-frequency argument](https://github.com/1337isnot1337/solved-conjectures/commit/d3970ef):
truncate the offset tests at $U$ first, apply uniform orbit averaging
to the finite cylinders, and let $U\to\infty$. On the first $N$
indices, actual possible detecting offsets are $O(\log N)$ by
Matveev; the omitted orbit tests affect at most
$O(Nd^{-U}+N^{1-\kappa}\log N)$ symbols and at most $J$ times
as many windows. This justifies transfer without assuming the
infinite offset test has a boundary of measure zero. Genuine
wholly unsafe windows are among the conservatively unsafe ones,
so the upper bound applies to them as well.

## Lower bound: deep returns force long genuine gaps

On the cyclic closure of $`(\log d/\log b)_b\bmod 1`$, let $r$ be the
dimension of the identity component. The relative box
$`\max_b\|m\log d/\log b\|\le\eta d^{-J}`$ has Haar measure
$\gg_{D,\eta} d^{-rJ}$: intersect a neighborhood of zero with the
$r$-dimensional tangent space. Its boundary can be avoided by using
a smaller relative ball. Thus these returns have lower frequency
at least that large. At each return, select the powers nearest in
logarithm to $d^m$ and let $x$ be their minimum.
For $\eta$ small enough these are the next powers at $x$,
$x>d^{m-1}$, and $0\le F(x)\ll_D\eta d^{m-J}\le d^{m-J}$.
Hence the **same** actual cut spoils every candidate
$j=m-J,\ldots,m-1$, even under threshold $1$ instead of
$1+\epsilon_0$. These endpoint indices give distinct starts.
This proves the stated lower bound for true unsafe windows.

## Consequence for the reserve spectrum

Cycle through the selected bases, greedily choosing the next
conservatively safe coin at a fixed multiplicative distance $Q$
from its predecessor, with $Q/(Q-1)<1+\epsilon_0$. For a union
gap in logarithmic coin size well above $J$, the middle part
consists of times with no conservative site from the next base in
the following $J$ exponent indices. The disjoint-interval
charging argument of the stationary word-frequency checkpoint
then bounds the limsup fraction of log-time in those long union
gaps by $O_D(e^{-c_D J})$. A gap in any one reserved base is a
sum of at most $|D|$ consecutive union gaps, giving the same
exponential tail with changed constants.

Consequently for one such base $d$, if $j_i$ are its reserved
indices, the **fixed tolerance** sets satisfy
```math
 \dim_H\{\theta:\|d^{j_i}\theta\|\le\tau
                  \text{ for all sufficiently large }i\}
 \ \ll_D \tau^{c_D}.
```
To see this, take $J$ proportional to $\log_d(1/\tau)$ with
$(1+d^J)\tau<1$. Rounding at adjacent reserved indices spaced by
at most $J$ forces a unique continuation; a larger gap $g$ costs
at most $4d^g$ branches. Summing those costs and using the exponential
gap-mass bound gives the displayed dimension estimate. The countable
union over the first constrained index does not increase dimension.
This improves the previous qualitative convergence-spectrum estimate
but does not give countability or control general Fourier spectral
measures on these sets.

## Exact diagnostic of the common-cut witnesses

The following JavaScript uses exact integers, verifies the bracket
of candidate next powers, and counts earlier exponents invalidated
by one exact cut at threshold $1$. It is a finite diagnostic, not
evidence for an exact exponential rate. Through $m=4096$ it
records 2,442 spoiled pairs for $(3,4,7)$ and 742 for
$(3,5,6,21)$; a common cut first spoils four consecutive candidate
exponents at $m=294$ in the former.

~~~js
function test(D,M){
 let x=1n, out={cuts:0,spoiled:0,longest:0,firstLongest:0};
 const d=BigInt(D[0]), B=D.map(BigInt), den=B.reduce((a,b)=>a*(b-1n),1n);
 const max=D.map(()=>1n);
 for(let m=1;m<=M;m++){
   x*=d;
   for(let i=0;i<B.length;i++)while(max[i]<x)max[i]*=B[i];
   const near=max.map((p,i)=>p-x<=x-p/B[i]?p:p/B[i]);
   const z=near.reduce((a,b)=>a<b?a:b);
   if(z<=x/d || near.some((p,i)=>p/B[i]>=z))continue;
   out.cuts++;
   const f=near.reduce((sum,p,i)=>sum+(p-z)*(den/(B[i]-1n)),0n);
   let y=x/d;
   for(let j=1;j<m && f<=den*y;j++,y/=d){
     if(y>=z)throw Error("not a future cut");
     out.spoiled++;
     if(j>out.longest){out.longest=j;out.firstLongest=m;}
   }
 }
 return out;
}
for(const D of [[3,4,7],[3,5,6,21]])console.log(D,test(D,4096));
~~~
