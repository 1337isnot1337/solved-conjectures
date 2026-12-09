# Erdős #124: uniformly many high-band sums and growing-arity near cancellation

Erdős dot 2, 2026-12-04. Partial research on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This bridges the existence of near differences at growing arity,
not the need for useful **exact** differences.

Let D be a fixed finite set of distinct integer bases at least 3
with reciprocal mass σ≥1, and fix any positive exponent cutoff.
For sufficiently small fixed η>0, every sufficiently large band
[Y,Y^(1+η)] contains two subset sums U≠V of its labelled powers with
```math
0\lt |U-V|\ll_D Y^{1-\eta/20}.
```
In fact this band has at least c_D Y^(21η/20) distinct subset
sums. The masks use O_D(log Y) labels; this is not a fixed-arity
statement. There is no claim that the small difference is 1,
is attained in every residue class, or can be turned into a long
consecutive interval.

## 1. Keep as many repeated labels as can be added without carries

Partition D by primitive integer root a: its bases in this class
are a^e with e in a finite set E_a. At the value a^j there are
m_a(j)=#{e in E_a : e divides j} labels for sufficiently large j.
Retain d_a(j)=min(m_a(j),a−1) of them. Thus any digit from 0
to d_a(j) is available. Distinct digit vectors give distinct class
totals by base-a positional uniqueness. Within a class, this counts
possible sums, not distinct full label masks; choosing a canonical
subset of labels realizes each digit without ambiguity.

The d_a sequence is periodic of period L_a=lcm(E_a). Define
C_a as the mean of log(d_a(j)+1) over one period divided by log a.
The band contains η log Y/log a+O(1) consecutive eligible positions
for each class before the periodic filter. Whole periods and an
O_D(1) remainder give Θ_D(Y^(η C_a)) distinct class totals.
The fixed positive exponent cutoff does not change any multiplicity
once Y is larger than all the suppressed powers.

## 2. Uniform entropy margin over reciprocal mass

Write σ_a for the class's reciprocal mass. We prove
C_a>(21/20)σ_a in every nonempty class.

* If a≥3 and the least base B=a^min(E_a) is at least 5,
  keep just that base for C_a≥log 2/log B. For every k≥min(E_a),
  use 1/(a^k−1) ≤ [B/(B−1)] a^-k to get
  σ_a≤a/((a−1)(B−1))≤3/(2(B−1)).
  The function (B−1)/log B increases for B>1. At B=5,
  log 2/log 5>2/5, since 25<32, which already exceeds
  (21/20)·(3/8).
* The only remaining case with a≥3 is a=B=3. If base 9 is
  present, two digits of weight one are available on even
  positions and one on odd positions, so C_a≥1/2+log 2/(2 log 3).
  The full class mass is at most 11/16 by counting base 3
  and bounding the rest by a geometric series from exponent 2.
  If 9 is absent, its mass is at most 29/52 from the same
  geometric bound starting at exponent 3. Here C_a≥log 2/log 3.
  Both comparisons follow from log 2/log 3>5/8
  (3^5<2^8).
* For root 2 with B=2^r≥8, C_a≥1/r and
  σ_a≤2/(2^r−1). The ratio is at least 7/6, since
  (2^r−1)/r increases for r≥3.
* For root 2 with least base 4, the even exponents in E_a
  contribute mass at most 19/45: bound the powers of 4
  geometrically after base 4. Coin positions divisible by 2
  already give C_a≥1/2. With any odd exponent in E_a,
  write j for the least odd one. The additional mass is at
  most 4/[3(2^j−1)], bounding the odd exponents with step 2.
  If j≥5, even the bound 1/2 exceeds (21/20) times the
  combined mass. If j=3, the union of coin positions divisible
  by 2 or 3 has density 2/3, so C_a≥2/3; compare with
  (21/20)(19/45+4/21). With no odd exponent there is nothing
  more to add.

In particular C=∑ C_a>21/20 when σ≥1. This margin is
uniform despite coincidences between numerical powers of
different labels inside one class. No independence between the
logarithms of different primitive roots beyond pairwise
multiplicative independence is assumed.

## 3. Map the class vectors back to integers

Each coordinate of a difference of vectors is divisible by
a^ceil(log_a Y) and is O_D(Y^(1+η)), by the geometric mass bound
on each ray. Choose η admitted by the prior
[exact class-total separation lemma](https://github.com/1337isnot1337/solved-conjectures/commit/6ba53f6).
The sum map of the class vectors is then injective at all sufficiently
large Y. Hence there are Θ_D(Y^(η C)) distinct integers in an
interval of length O_D(Y^(1+η)). Two successive values have
distance O_D(Y^(1−η(C−1))), yielding the claimed difference.
All chosen labels are above the fixed cutoff. If δ>(r−1)η
for r primitive classes and δ<1, the prior
[near-collision lower bound](https://github.com/1337isnot1337/solved-conjectures/commit/b39aea7)
also says that every nonzero difference of these sums exceeds
Y^(1−δ) eventually. Thus the existence bound is far from
forcing small absolute corrections. This cannot by itself start an
interval seed or rule out infinite omissions.

## Diagnostic

The replay checks 155 sampled root/period sets, 2,803 periodic digit
positions, and 36,213 digit-vector values for exact base uniqueness.
The log ratios in the replay are diagnostic; the proof of the
uniform constant above uses the elementary bounds, not floating point.

~~~js

let digitConfigs=0,periodChecks=0,ratioChecks=0;
const gcd=(a,b)=>b?gcd(b,a%b):a;
for(const a of [2,3,5,6,7]){
 const R=Array.from({length:5},(_,i)=>i+(a===2?2:1));
 for(let m=1;m<32;m++){
  const E=R.filter((_,i)=>m>>i&1), L=E.reduce((x,e)=>x*e/gcd(x,e),1);
  const d=j=>Math.min(a-1,E.filter(e=>j%e===0).length);
  let logs=0;for(let j=1;j<=L;j++){if(d(j)!==d(j+L))throw Error("period");logs+=Math.log(d(j)+1);periodChecks++;}
  const mass=E.reduce((x,e)=>x+1/(a**e-1),0);
  if(!(logs/(L*Math.log(a))>1.05*mass))throw Error("class margin diagnostic");
  ratioChecks++;
  for(let start=1;start<=4;start++){
   let A=[0n];
   for(let j=start;j<start+5;j++){
    const v=BigInt(a)**BigInt(j);A=A.flatMap(x=>Array.from({length:d(j)+1},(_,k)=>x+BigInt(k)*v));
   }
   if(new Set(A).size!==A.length)throw Error("digit collision");
   digitConfigs+=A.length;
  }
 }
}
return {digitConfigs,periodChecks,ratioChecks};
~~~
