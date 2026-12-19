# Erdős #124: rigid large jumps in one-parent hole lifts

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
Return from the reserve-spectrum route to genuine omissions.
This studies an exact transport rule for holes of the full
labelled power set, not a conjectured counterexample.

Fix starting exponent $s$, admissible family $D$, and let $H$
denote the positive integers absent from its finite subset sums.
For a distinct coin value $a$, let $b$ be the next distinct
value and $S$ the summed mass of all labels strictly below $a$.
The following **exact** strip allows a one-parent lift:
```math
 I(a)=\{h\in\mathbb Z: \max(1,S-a+1)\le h\le\min(a-1,b-a-1)\}.
```
In this strip, $h+a\in H$ if and only if $h\in H$.
Indeed $a+h<b$ excludes every later coin, $S<a+h$ forces
at least one label of value $a$, and $a+h<2a$ allows only one.
Nothing depends on which tied label is used.

A lift chain means $h_i=h_{i-1}+a_i$ with
$h_{i-1}\in I(a_i)$ for each step. The conditions force
$a_{i+1}>h_i>a_i$. This definition also permits *potential*
chains whose first value is not known to be a genuine omission.

## 1. Exact phase restrictions on a lift

For sufficiently large cuts write
$F(a)=\sum_d p_d(a)/(d-1)-a$,
$\sigma=\sum_d1/(d-1)$, and $C_s=\sum_d d^s/(d-1)$.
Then $S-a=F(a)-C_s$. Every lift has
$F(a)<h+C_s$. Put $`w(a)=\sum_{d:\,p_d(a)=a}1/(d-1)`$,
the mass of the rays with a label tied at the cut. For
other rays, $p_d(a)> a+h$ by the strip condition.
Hence a sharper necessary inequality is
```math
 \sum_{d:\,p_d(a)>a}\frac{p_d(a)-(a+h)}{d-1}
   < C_s + (1-\sigma+w(a))h-(\sigma-1)a.
```
In particular in strict mass, ties with $w(a)<2(\sigma-1)$
cannot produce arbitrarily large lifts, since $h<a$.
If $\sigma>1$, all sufficiently late steps of a lift chain
have ratio $a_i/a_{i-1}\le O_D(1/(\sigma-1))$:
use $F(a_i)\ge(\sigma-1)a_i$ and
$h_{i-1}<2a_{i-1}$.

## 2. Exponential escalation of consecutive large jumps

As $\sigma\ge1$ and all reference surplus terms are
nonnegative, $F(a_i)<h_{i-1}+C_s$ implies that for every
ray
```math
 a_i\le p_d(a_i)\le a_i+O_D(h_{i-1}+C_s).
```
Write $g_i=\log(a_i/a_{i-1})$ for $i\ge2$ and take a fixed
multiplicatively independent pair $d,e$ in the family
(the only base-2-alone case fails gcd 1, and otherwise gcd 1
ensures an independent pair). If $g_i$ is large, the
specific next powers $d^{m_i},e^{n_i}$ at this lift satisfy
```math
 |m_i\log d-n_i\log e|\ll_D e^{-g_i},
 \qquad m_i\log d=\log a_i+O_D(e^{-g_i}).
```
Use $h_{i-1}<2a_{i-1}$ and absorb the fixed $C_s$.
Thus the large jumps of an exact hole-transport path force
near returns of one *fixed* logarithmic rotation.

For two consecutive jumps $g_i,g_{i+1}$ above a fixed
large threshold, subtract the two forms. The two pairs of
powers are distinct since their log scales differ by
$g_{i+1}$. The coefficient sizes of the nonzero subtracted
two-log form are $O_D(g_{i+1}+1)$, while its absolute value
is $O_D(e^{-\min(g_i,g_{i+1})})$.
The [Matveev bound](https://www.mathnet.ru/eng/im314) implies
```math
 g_{i+1}+1 \gg_D \exp(\kappa\,\min(g_i,g_{i+1}))
```
for some $\kappa>0$. For sufficiently large jumps this is
impossible if $g_{i+1}\le g_i$. Thus any consecutive run
of large jumps is strictly increasing and escalates at
least exponentially in the log jump size. In particular an
infinite chain cannot use only large jumps after some point:
each $g_i$ is at most $O_D(\log(2+\log a_i))$ by applying
the same lower bound to the individual pair of powers;
during an escalating run $\log a_i$ grows by the sum of the
$g_i$'s, dominated by the last term plus its initial value.

## 3. Most log progress must be made by short jumps

For all jumps of size at least $G$ up to scale $e^T$, the
witness indices $m_i$ are distinct. Any two such pairs have
separation in log time $\gg_D e^{\kappa G}$ by subtracting
their two-log forms, without any adjacency assumption.
Consequently their count is $O_D(1+T e^{-\kappa G})$.
Sum the count bound as a function of the threshold from
$G$ to the $O_D(\log(2+T))$ maximum possible jump, and add
$G$ times the count at $G$. This bounds the total log
progress contributed by jumps of size at least $G$ by
```math
 O_D(T(G+1)e^{-\kappa G}+\log(2+T)).
```
It follows that in any infinite lift chain, a fixed bound
$G$ can be chosen so that eventually at least half the
total log progress comes from jumps no larger than $G$.
Such a chain needs $\gg_D\log X$ exact lifts up to scale $X$,
not merely an unbounded sequence of arbitrarily far apart
near-alignments. This also constrains attempts to build
a counterexample via rare one-parent jumps. It does not
exclude recurrent bounded jumps, nor show that every
omission belongs to such a chain.

## Exact diagnostic: search every potential lift, not just sampled starts

Interval dynamic programming intersects each lift strip with
the possible endpoints of every prior chain length, then
adds the coin. The zero-length initial state can start at any
positive integer. Thus the result is an upper bound on
actual omission chains in the sampled range, without needing
to enumerate subset sums. The twelve runs through $10^{12}$
test 104 nonempty lift strips and give maximum lengths at
most 3. This is a finite diagnostic only; it does not
assert a uniform finite bound.

~~~js
function liftDP(D,start,limit){
 const A=D.flatMap(d=>{const z=[];for(let p=d**start;p<=limit;p*=d)z.push(p);return z}).sort((a,b)=>a-b);
 let S=0, cuts=0, intervals=0, states=[[]], finish=[];
 function union(X,Y){
  const Z=[...X,...Y].sort((a,b)=>a[0]-b[0]), U=[];
  for(const [l,h] of Z){
   if(U.length&&l<=U.at(-1)[1]+1)U.at(-1)[1]=Math.max(h,U.at(-1)[1]);
   else U.push([l,h]);
  }
  return U;
 }
 for(let i=0;i<A.length;){
  const a=A[i];let j=i+1;while(A[j]===a)j++;
  const b=A[j]??limit+1, l=Math.max(1,S-a+1), h=Math.min(a-1,b-a-1);
  if(l<=h){
   cuts++;
   for(let k=states.length-1;k>=0;k--){
    const V=[];
    for(const [u,v] of k===0?[[l,h]]:states[k]){
     const low=Math.max(l,u),high=Math.min(h,v);
     if(low<=high){V.push([low+a,high+a]);intervals++;}
    }
    if(V.length){
     states[k+1]=union(states[k+1]||[],V);
     if(finish[k]===undefined)finish[k]=[a,V[0][0]];
    }
   }
  }
  S+=(j-i)*a;i=j;
 }
 return {D,start,cuts,intervals,maxPotentialChain:states.length-1,finish};
}
for(const D of [[3,4,7],[3,5,6,21],[3,4,5],[4,5,6,7,8]])for(const s of [1,2,3])console.log(liftDP(D,s,10**12));
~~~
