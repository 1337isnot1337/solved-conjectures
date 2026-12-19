# Erdős #124: whole-class packets replace singleton mask digits

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This is an alternative sufficient condition for the mask and
boundary lemmas, not an eventual representation theorem.

Suppose a critical admissible family has a multiplicative
class $A$ of size $m$ and aligned surplus $F_0(n)>m$ at every
integer $n>1$. Then the conclusions of
[aligned-mask amplification](https://github.com/1337isnot1337/solved-conjectures/commit/1fdfdf6d53cd4b72bd3fe0e92c1dd650bf8d6b8c)
and [boundary folding](https://github.com/1337isnot1337/solved-conjectures/commit/7e79aa5138fe8036c795d9498fe1a49f4a5caa53)
hold without assuming there is a singleton class. It suffices
to use the smallest class size for $m$. More precisely the
shared input to both lemmas, polynomially many class-distinct
reference masks avoiding two prescribed initial labels,
follows under this surplus condition.

## 1. Reserve all labels of one class at selected values

Start with the aligned reference sequence of all nonnegative
powers and prescribe two exponent-zero labels from different
classes for deletion. For integers $n>1$, the reference
prefix before $n$ has weight $n+F_0(n)-1$.
Since $F_0(n)$ is integer and $F_0(n)\ge m+1\ge2$,
deleting just the two ones leaves a sequence representing
all nonnegative integers by the interval-extension criterion.

The [synchronized-packet argument](https://github.com/1337isnot1337/solved-conjectures/commit/09f0957)
can reserve **all $m$ labels of $A$** at once, as follows.
In the continuous orbit closure choose a rational tangent
vector with nonzero coordinates, so projected log scale
displacements are distinct across classes and identical
within each class. Choose its sign so some other class lies
strictly before $A$ in this order. Use a ray in an earlier,
unreserved class as the anchor at $y=d^j$. Its projected
phase ball of fixed small radius $c_D\delta$ about the
displacement $\delta v$ is attainable and of frequency
$\gg_D\delta^r$ where $r$ is the anchor orbit dimension.
In this ball, every ray has a power near $y$, and the $m$
near powers from $A$ are **exactly equal** to one value $z$:
their ratios are integer powers of a common primitive,
and all are close. Reserve the $m$ labels of value $z$.

At any cut after that packet but inside the first cluster,
at least one smaller cluster label was retained. After
subtracting the current packet, the normalized surplus
there is at least $1-O_D(\delta)$. For cuts just beyond
the cluster one may either use its full prefix directly
while the normalized cut is $1+O_D(\delta)$, or use the
aligned comparison with $w>1$ thereafter. The latter
comparison gives $F_0(w)-O_D(\delta w)\ge m+3/4$
through $H=\delta^{-P}$ for any fixed $P$ and small enough
$\delta$: for bounded $w$ use $F_0(w)\ge m+1$, and for large
$w$ use the power-over-polylog surplus bound as in the
synchronized-packet argument. The packet costs at most
$(m+1/4)y$. For $x>Hy$, reject the anchor if any cut has
$F_0(x)\le (m+3/4)y$. The same one-coordinate far detector
applies, with fixed threshold $m+3/4$. Choosing $P>r+2$
and then the block constant large leaves positive lower
density in anchor exponent time, by the estimates of that
checkpoint. (Its consecutive gaps need not be bounded.)

Greedily space accepted anchors by a sufficiently large
constant factor so all earlier packets have weight at most
$y/4$ when a packet at scale $y$ begins. This loses only
a bounded number of candidate exponent indices per choice,
so keeps positive lower density. Also space the corresponding
$z$ values by at least a factor of four. After the latest
packet, the preceding estimates leave surplus at least
$y/4$, which exceeds 2 if packets begin sufficiently late.
At its exact start, the packet is not yet in the prefix.
Thus at every reference coin value $n>1$, the removed
positive weight is at most $F_0(n)-2$. With the two
prescribed ones deleted the retained prefix before $n$
still has weight at least $n-1$. Since a 1 remains, the
reference complement represents every nonnegative integer,
not only an interval of bounded gaps.

## 2. Read a class digit even though the class has multiple rays

Write the bases of $A$ as powers of a common primitive $p$.
At a packet value $z=p^e$, each base in $A$ has its next
power exactly $z$. The total weight of all class-$`A`$ labels
strictly below $z$ is
```math
 \sum_{b\in A}\frac{z-1}{b-1}=W_A(z-1)\lt z
```
because the full mass is one and at least one other class
has positive mass. All higher $A$ labels are divisible by
$pz$. Therefore $\lfloor T_A/z\rfloor\bmod p$ is precisely
the number of copies of $z$ used modulo $p$, where $T_A$
is the class total of any mask. This assertion does not
require the multiplicity $m$ to be less than $p$.

At target reference height $q$, use packets with $z\le q/4$.
Choose zero or **one** designated copy at each of these
packets. Their sum is at most $q/3$. Represent the remainder
using the reference complement, which contains none of the
reserved labels. Each decoded digit is now exactly the
corresponding choice, zero or one. Distinct packet-choice
vectors therefore give distinct class totals, regardless
of how each remainder is completed. There are at least
$c_D\log(q+1)-O_D(1)$ such packet values, so the number of
distinct class-total masks is $\gg_D(q+1)^{c'_D}$. Use $q=k-1$
for boundary folding, or add back one of the deleted labels
after representing $q=k-1$ for central-band transfer.

The strengthened surplus hypothesis matters: deleting one
label and toggling it is not a digit test at a level where
another copy remains in the complement. Reserving every copy
solves that ambiguity at the price of a larger removal.
This does not show that every critical family meets the
surplus threshold or that a fixed collection of alignment
bands captures all hypothetical omissions.

## Exact digit replay

The following 73,728 exact integer checks test the digit
identity on synthetic class masks. They include a class with
more copies at every packet than the primitive radix. They
do not test the orbit or surplus hypothesis for a full family.

~~~js
let checks=0;
for(const [p,exps] of [[2n,[2,4,6]],[3n,[1,2,3]],[5n,[2,3]]]){
 const reserve=[12,24,36], powers=reserve.map(n=>p**BigInt(n));
 const optional=exps.flatMap(a=>{const r=[];for(let n=0;n<=45;n+=a)if(!reserve.includes(n))r.push(p**BigInt(n));return r;});
 let state=130943;
 for(let trial=0;trial<8192;trial++){
  let z=0n;
  for(const c of optional){
   state=(Math.imul(state,1664525)+1013904223)>>>0;
   if(state>>>31)z+=c;
  }
  for(let i=0;i<reserve.length;i++)if(trial>>i&1)z+=powers[i];
  for(let i=0;i<reserve.length;i++){
   const digit=z/powers[i]%p;
   if(digit!==BigInt(trial>>i&1))throw Error("class digit");
   checks++;
  }
 }
}
return {checks};
~~~
