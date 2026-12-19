# Erdős #124: two multiplicative classes and duplicate-label covers

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

**Result.** Every critical gcd-one family with exactly two
multiplicative classes has $F_0(n)\ge3$ at all aligned
integer cuts $n>1$. Moreover, for any fixed positive cutoff,
if omissions are infinite they obey the
[quantitative binary-tree bound](https://github.com/1337isnot1337/solved-conjectures/commit/996a442):
```math
 |H\cap[1,X]|\ge c\log X\exp\!\left(c'
   \left(\frac{\log\log X}{\log\log\log X}\right)^{1/5}\right)
```
for all sufficiently large $X$. This is a structural restriction
for the full two-class critical regime; it does not assert that
such families exist, or that their sums are cofinite.

## 1. Only the primitive roots 2 and 3 can occur

Each multiplicative class consists of powers of one primitive
integer, determined by the primitive prime-exponent vector.
The two roots must be coprime. A critical gcd-one family does not
contain the base 2 itself because it would contribute all the mass.
For $a\ge2$ and $m\ge1$ the full mass on exponents at least $m$
satisfies
```math
 \sum_{k\ge m}\frac1{a^k-1}<
   \frac{a}{(a-1)(a^m-1)} .
```
This is the strict geometric majorant using
$1/(1-a^{-k})\le1/(1-a^{-m})$.
The root 2 contributes less than $2/3$, root 3 less than
$1/2+3/16=11/16$, and any root at least 5 less than $5/16$.
If root 2 is paired with a root other than 3, coprimality
forces the partner at least 5 and the total is less than 1.
If root 3 is the smaller root, the partner is at least 5
because 4 is not primitive; again the total is less than 1.
When both roots are at least 5 the same conclusion is immediate.

The base 3 must be present: otherwise the complementary
class contributes less than $3/16$. The base 4 must
be present: otherwise total mass is less than
$2/7+11/16<1$. Each class has at least two base labels:
with just 3 from the 3-class the remaining mass would be
$1/2$, impossible as a sum of fractions with odd denominators;
with just 4 from the 2-class the remaining mass would be
$2/3$, impossible with denominators coprime to 3.

## 2. No aligned cut of surplus one or two

If $F_0(n)\le2$, the contributions from 3 and 4 alone imply
$p_3(n)-n\le4$ and $p_4(n)-n\le6$. The verified
[two-log pair certificate](https://github.com/1337isnot1337/solved-conjectures/commit/e4a13ae)
excludes this for every integer $n>3$: its exact power
interval search for $(3,4)$ gives just the overlap $[-1,3]$,
and the explicit Matveev bound plus certified rational
separation rules out overlaps beyond $10^{40}$. That argument
is a statement about the pair and does not depend on
membership of the family in the census.

If the family has $k$ bases, then $F_0(2)=k-1$ and
$F_0(3)=k-2$. We already know $k\ge4$; to have equality
two at 3 would require exactly four bases
$3,4,2^a,3^b$ with $a\ge3,b\ge2$.
Their two remaining reciprocals must sum to $1/6$. If
$a=3$, then $3^b$ would be 43. If $a\ge4$ and $b\ge3$,
the sum is at most $1/15+1/26<1/6$. If $b=2$, then
$2^a$ would be 25. All three are impossible.

## 3. Equal labels give a usable optional-count interval

Anchor the class alignments on powers of $2^{L_2}$ and
$3^{L_3}$, where $L_i$ are the least common multiples of
base exponents in each class. At close alignment each
base in the lower class has a label of the same value $u$;
each base in the other class has a label of value $v>u$.
Choose $v-u\asymp_D\delta u$ for fixed small $\delta$.
The irrational ratio of the two log periods gives the
positive-frequency one-coordinate phase chart with this
orientation. There are at least two distinct labels of
value $u$. Withhold those and one label of value $v$.

With prefix weight $S$ below $u$, choose $m=c\delta u$
sufficiently small and $P=S-2m\ge u$, since
$S=\sigma_{\rm low}u+\sigma_{\rm high}v-C_s$.
We also have $v<2u$. Use the **distinct weights**
$0,u,v,2u,u+v,2u+v$ (choosing a fixed first label for
lower-class count one). The intervals of length $P$
starting at $u,v,2u,u+v$ double-cover $[v,2u+P]$,
since the two-step starting distances are both $u$.
Thus two different raw children are available whenever a
common high mask puts its translated remainder there.

The length is $G=P+2u-v\sim2u$. After the cluster the
retained high deficit is $S+C_s+2u+v-F(x)$ and is at
most $G$ if $F(x)\ge2v+2m+C_s$. This follows at good
anchors from $F_0(n)\ge3$ by the same bounded-cut,
power-over-polylog intermediate, and far tests as in the
[three-class cover](https://github.com/1337isnot1337/solved-conjectures/commit/127d7dc).
The near chart now has one relative phase dimension;
the far splitter can use the two independent primitive
rays, or the same two actual bases used in the earlier
far estimate. At cluster cuts the elementary deficit
bound by the coin value is enough. If $N\ge3u$, the
required interval for its common high mask has positive
upper endpoint and length $G$, so the gap bound, or the
empty mask if the interval crosses zero, supplies it.

## 4. First-split counts are safe even with duplicate labels

For count one always use the same first copy of the lower
label. The lower-class masks are nested as their counts
vary, so a first-split difference on that class consists
of one or two terms $u$, **all with the same sign**.
If the masks differ on the upper class there is one
term of value $v$ there. Later bands are below $u$.
All labels of either class below its own aligned label
have total weight less than that label by critical mass
and the strict class mass bound (for the upper class,
there is no intervening coin below $v$ except earlier
levels). Thus a minimal zero block containing a first-split
label again cannot be supported on that class alone.
Repeated labels of the same numerical value do not
affect the signed-unit argument: they remain distinct
physical terms with a common sign at the first split.
The same mixed-block count and physical-band complement
give the displayed lower bound.

## Exact diagnostic

The interval replay checks 284,680 integer positions,
including settings with $P<v$, and a small algebra
diagnostic independently checks the impossible four-base
equation over 324 exponent pairs. The proof of that
equation above does not rely on the finite diagnostic.

~~~js

let targetCount=0,pairCount=0;
for(let u=100;u<120;u++)for(let v=u+1;v<u+12;v++)for(let P=u;P<v;P++){
 const A=[0,u,v,2*u,u+v,2*u+v];
 for(let x=v;x<=2*u+P;x++){
  const n=A.filter(t=>t<=x&&x<=t+P).length;
  if(n<2)throw Error("double interval");
  targetCount++;pairCount+=n*(n-1)/2;
 }
}
const z=[...Array(18)].map((_,i)=>2n**BigInt(i+3)-1n);
const w=[...Array(18)].map((_,i)=>3n**BigInt(i+2)-1n);
for(const a of z)for(const b of w)if(6n*(a+b)===a*b)throw Error("four bases");
return {targetCount,pairCount,algebraDiagnostic:z.length*w.length};
~~~
