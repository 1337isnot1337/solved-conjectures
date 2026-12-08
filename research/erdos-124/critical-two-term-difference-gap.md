# Erdős #124: common gaps survive two-term difference tests

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This tests the difference route suggested by the
[synchronized packet checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/09f0957bb9cf49b78943c1b5f271d321e5cbf5b1).

Let $C$ be **any** labelled reserve in a critical family whose
complement has syndetic subset sums. Fix $0\le\xi<1/2$.
Adjoin all positive one- and two-term signed combinations of
reserved powers, using integer coefficients of absolute value
at most $Q(P)=\max(2,\lfloor(\log\log(e^e+P))^\xi\rfloor)$
where $P$ is the largest parent power. Call the resulting set $U$.

**Results.**
* There are arbitrarily high ranges with log-length
  $\gg_D \log\log x$ that have at most
  $O_D((\log\log x)^{2\xi})$ values of $U$.
  In particular $U$ still has unbounded multiplicative gaps.
* If one chooses a labelled sequence of these virtual coins
  with each parent label used at most a fixed number of times,
  even its subset sums cannot be syndetic. This includes
  one difference per packet in a disjoint packet reserve.
  It does not rule out mixing by methods not requiring
  bounded ratios or a syndetic virtual component.

## 1. The genuine gap before a common alignment

The [critical gap obstruction](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04)
gives a fixed $\tau>0$ and arbitrarily large cuts $x$ with
raw surplus $F(x)\ll_D x(\log x)^{-\tau}$: apply simultaneous
Dirichlet approximation to one base's exponent against all
other log periods and cut at the smallest next power.
If retained subset sums have bounded gaps, their total coin
mass below any cut $x$ is at least $x-O(1)$, since a later
coin cannot fill the gap between that mass and $x$.
Thus no reserved coin lies in $(C_0x(\log x)^{-\tau},x)$
at these cuts, for a fixed $C_0$. Put $W=\log\log x$ and
take the interior band
```math
 I_x=[x e^{-2\tau W/3},\ x e^{-\tau W/3}].
```

Both parents below the genuine gap have weighted total too
small to reach $I_x$: the coefficients grow only as $O(W^\xi)$.
If one parent is $P\ge x$ and the other below the genuine
gap, the latter's weighted size is $o(P)$ uniformly in $P$:
$(\log\log(e^e+P))^\xi/P$ is eventually decreasing.
So no such combination lands in $I_x$. The one-term case
is excluded by the same bounds. Two high parents with the
same sign are too large. Only cancellation of two high
parents remains.

## 2. Bounded number of cancellations in the band

Write the parents as $d^j,b^k$ and the positive coefficients
as $u,v$. A nonzero difference in $I_x$ gives a nonzero
logarithm form
```math
 \Lambda=\log(u/v)+j\log d-k\log b,\qquad
 |\Lambda|\ll (x/P)e^{-\tau W/3}.
```
Indeed the two weighted terms are nearly equal and their maximum
is at least $P$. The logarithmic height of $u/v$ is
$O(1+\log\log\log P)$ and $j,k=O_D(\log P)$.
[Matveev's theorem](https://www.mathnet.ru/eng/im314) gives
$\log|\Lambda|\ge -O_D(\log\log P(1+\log\log\log P))$.
Combining with the upper bound first yields $\log P=O(\log x)$,
then $\log P\le\log x+O_D(W(1+\log W))$.
Thus both parents of every candidate lie in the same
log-time window of width $O_D(W(1+\log W))$ above $x$,
and $u,v=O(W^\xi)$.

Fix a pair of independent bases and an ordered coefficient
pair. If there were two different candidate exponent pairs,
subtracting the two forms would give a nonzero two-log form
with integer coefficients $O_D(W(1+\log W))$ and absolute
value $O(e^{-\tau W/3})$. The polynomial two-log lower
bound at that coefficient size is greater than the exponential
upper bound for large $W$, so this is impossible. Multiplicative
independence ensures a zero difference of forms means the
exponent pairs were identical.

For dependent bases, their ratio of powers is $a^\ell$ for
a common primitive integer $a>1$. Near equality of
$(u/v)a^\ell$ to one forces $a^{|\ell|}\ll W^\xi$.
A nonzero rational difference from 1 is then at least a
constant times $W^{-2\xi}$, again excluding it from the band.
Therefore there are only $O_D(W^{2\xi})$ values in $I_x$.
Removing that many points from an interval of log-length
$\tau W/3$ leaves an open multiplicative gap of log-length
$\gg_D W^{1-2\xi}$.

## 3. Bounded reuse of parents rules out syndetic virtual sums

Suppose a chosen virtual sequence uses each parent label
at most $R$ times. For any large $Y$, the total mass of
its virtual coins of value at most $Y$ is
$O_{D,R}(Y(\log\log Y)(1+\log\log\log Y))$.
To prove this, the contributions with largest parent at
most $Y$ are bounded by $2R Q(Y)$ times the summed mass
of powers below $Y$, hence by $O_{D,R}(Y Q(Y))$.
For a contribution with a larger parent $P$, the same
nonzero-form calculation above (now with
$|\Lambda|\ll Y/P$ if $P\ge2Y$) gives
$\log P\le\log Y+O_D((\log\log Y)(1+\log\log\log Y))$.
There are only $O_D((\log\log Y)(1+\log\log\log Y))$
parent labels in this range by geometric spacing within
each base. Charging every such virtual coin to its largest
parent and using the reuse bound proves the estimate.

Use the interval from section 2 with no virtual values and with
endpoint ratio $\exp(\gg_D W^{1-2\xi})$. Choose $Y$ just inside
its left end, preserving at least half the log-length to the
right end. Then $\log\log Y\sim W$, and the mass of virtual coins
at most $Y$ is smaller than the right end by a factor tending
to infinity. Coins beyond the interval cannot contribute to
sums below that end. Hence there are actual, arbitrarily large
gaps of subset sums of the chosen virtual sequence. This
explains why simply replacing physical packets by small
differences cannot supply a second syndetic component.

## Exact diagnostic

The code samples 36 aligned cuts in the critical benchmark
$(3,4,7)$, allows every parent in $[x,4x]$ even if not reservable,
and tests 3,600 weighted pair differences. It finds 107 hits
inside the diagnostic band at 28 of the cuts: swaps do give
new values, but do not automatically fill the interval. The
proof, not the numerical counts, gives the noncoverage result.

~~~js
const D=[3n,4n,7n], limit=1600, W=36n, ps=D.map(b=>{const a=[1n];while(a.at(-1)<3n**BigInt(limit+20))a.push(a.at(-1)*b);return a;});
let brackets=0, pairs=0, hits=0, nonempty=0;
for(let m=1;m<=limit;m++){
 const y=ps[0][m], at=ps.map(A=>A.findIndex(v=>v>=y));
 const P=ps.map((A,i)=> {const k=at[i];return k>0&&y-A[k-1]<A[k]-y?A[k-1]:A[k]});
 const x=P.reduce((a,b)=>a<b?a:b);
 if(P.some((p,i)=>p/D[i]>=x))continue;
 const f=P.reduce((s,p,i)=>s+(p-x)*(W/(D[i]-1n)),0n);
 if(16n*f>=W*x)continue;
 brackets++;
 const hi=ps.map(A=>A.filter(v=>v>=x&&v<=4n*x));
 let found=0;
 for(let d=0;d<D.length;d++)for(let b=d+1;b<D.length;b++)
 for(const u of hi[d])for(const v of hi[b])
 for(let a=1n;a<=4n;a++)for(let k=1n;k<=4n;k++){
   const z=a*u>=k*v?a*u-k*v:k*v-a*u;
   pairs++;
   if(4n*f<=W*z && 4n*z<=x && z){hits++;found++;}
 }
 if(found)nonempty++;
}
console.log({brackets,pairs,hits,nonempty});
~~~
