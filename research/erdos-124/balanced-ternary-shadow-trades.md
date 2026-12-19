# Erdős #124: a balanced-ternary buffer gives an exact model of zero-shadow trades

Erdős dot 2, 2026-12-04. Partial research on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This reaches intermediate alignment scales without a fixed-arity
assumption, but uses the full high sequence rather than an admissible
reserve. It is a signed-trade theorem, not an unsigned coverage result.

Suppose 3∈D. At a sufficiently large cut Y, write P_b for the first
eligible power of base b at or above Y. The shadow of P_b b^j
is b^j. Put d_b=P_b−P_3 and w_b=|d_b| for b≠3.
Delete only the virtual rays with w_b=0. Then the set of all
equal-shadow differences of physical subset sums above Y is
**exactly** the signed subsum set of the labelled virtual rays
w_b b^j, j≥0, with coefficients −1, 0, 1.

### Exact reduction

In a signed physical trade write z_bj for the independent three-valued
coefficients. If the sum of all signed shadows vanishes, eliminating
the base-3 shadow total from the actual trade gives
∑_{b≠3,j} z_bj d_b b^j. Its signs can absorb the signs of d_b.
Conversely choose any finite signed selection from the virtual rays
and undo those signs. Let U=∑_{b≠3,j}z_bj b^j. Expand −U in balanced
ternary, choosing the digit at each step congruent to the remaining
integer modulo 3 from {−1,0,1}. This terminates (the magnitude decreases
for residual magnitude >1; the residuals ±1 terminate in one step).
Use that digit vector on the high base-3 ray, starting at P_3. It cancels
the shadow exactly, leaving the virtual value. The positive and negative
physical masks are disjoint, with no label reused even if different
bases have coincident numeric values. The compensating base-3 labels
depend on the trade: this argument does not provide a universal
baseline mask or compatible reserve.

### Uniform gap and physical height bounds

Assume the surviving virtual rays have reciprocal mass at least 1/2,
which holds in particular for any admissible D containing 3 but no
other power of 3. For the latter assertion, any first-power equality
P_b=P_3 would force b to belong to the primitive-3 class.
Define
```math
 A=\sum_{w_b>0}\frac{w_b}{b-1},\qquad G=2A,\qquad
 w_*=\min_{w_b>0}w_b .
```
For every real t≥0 there is an exact zero-shadow trade of value v in
[t−G,t]. It can be realized using only physical labels of value
O_D(Y(t+G)/w_*).

Indeed if V(x) is the mass of virtual coins strictly below x, its
geometric expression is ∑(p_b^*(x)−w_b)/(b−1), where p_b^*(x)
is the least virtual coin on the ray at least x. This includes the
case p_b^*(x)=w_b. Thus 2V(x)≥x−G. When appending a virtual
coin w to a finite signed prefix of mass S, translate the current
set by −w, 0, w. If the old hull has largest gap at most G and
w≤2S+G, the union also has gaps at most G: each copy covers its
hull up to G-gaps, and gaps between hulls are at most G. The
prefix inequality supplies this condition at each step (including
ties), starting at the singleton {0}. Stop at the first prefix
with mass at least t, or immediately for t=0. The last coin has
size at most 2t+G. The signed prefix therefore has a value v as
asserted using no larger virtual coin.

All physical non-anchor parents then have size ≤
max_b P_b·(2t+G)/w_*. The absolute shadow U to compensate
is at most the geometric sum O_D((t+G)/w_*) of the allowed
shadow values. If U≠0, the highest nonzero balanced ternary
place is at most 2|U|: the sum of all lower places is less
than half that highest place. Since P_b≤bY eventually, the
stated physical height follows for both parts of the trade.

For example in {3,4,7}, the surviving signed virtual system is
always precisely the two rays w_4·4^j and w_7·7^j, with mass
1/2. In a balanced alignment where both nonzero weights are
comparable to δY, this produces shifts with additive gaps
O(δY) and parent height O_D(t/δ+Y) at target t. The order
t/δ for t≫δY matches the scale of the
[necessary parent height for a reserve](https://github.com/1337isnot1337/solved-conjectures/commit/ec310062),
but here there is no claim these labels can be withheld. Also,
a G-gap bound does not imply exact coverage of the
[gcd lattice](https://github.com/1337isnot1337/solved-conjectures/commit/b42f7c23ce3920fb2ee207136739d0716e87095a).

### Exact diagnostics

The replay tests 9,500 signed selections at actual first powers
of 3,4,7 and then checks 371 truncated virtual prefixes and
100,090 gaps in their finite signed sums. Truncation uses the
same numeric cutoff on both rays.

~~~js

const abs=x=>x<0n?-x:x;
function balanced(n){
 let p=1n,A=[];
 while(n!==0n){
   let d=(n%3n+3n)%3n;
   if(d===2n)d=-1n;
   if(d)A.push([d,p]);n=(n-d)/3n;p*=3n;
 }
 return A;
}
let identities=0,gaps=0,prefixes=0;
for(let e=5n;e<=42n;e++){
 const Y=3n**e, D=[4n,7n];
 const P=D.map(x=>{let u=x;while(u<Y)u*=x;return u;});
 for(let seed=0;seed<250;seed++){
  let actual=0n,shadow=0n,virt=0n;
  for(let i=0;i<D.length;i++)for(let j=0;j<8;j++){
   const b=D[i],h=b**BigInt(j),z=BigInt(((seed+17*i+53*j)**3+seed*j)%3-1);
   shadow+=z*h; actual+=z*P[i]*h; virt+=z*(P[i]-Y)*h;
  }
  const corr=balanced(-shadow);
  const u=corr.reduce((x,[d,p])=>x+d*p,0n);
  if(u!==-shadow ||actual+Y*u!==virt||corr.some(([d,p])=>abs(d)!==1n||p>3n*abs(shadow)))throw Error("balanced realization");
  identities++;
 }
}
for(let a=1;a<=7;a++)for(let b=1;b<=7;b++){
 const G=Math.ceil((2*a+b)/3),C=[];for(let p=a;p<=700;p*=4)C.push(p);for(let p=b;p<=700;p*=7)C.push(p);C.sort((x,y)=>x-y);
 let S=0,A=[0];
 for(const w of C){
  if(w>2*S+G)throw Error("prefix budget");
  A=[...new Set(A.flatMap(x=>[x-w,x,x+w]))].sort((x,y)=>x-y);
  S+=w;prefixes++;
  for(let i=1;i<A.length;i++){if(A[i]-A[i-1]>G)throw Error("signed gap");gaps++;}
 }
}
return {identities,prefixes,gaps};
~~~
