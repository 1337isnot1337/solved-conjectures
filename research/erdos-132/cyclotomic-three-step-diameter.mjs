/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03
Full problem: every n>=5 distinct planar sites have a positive
subdiameter distance with at most n unordered realizations.
Erdős–Fishburn Conjecture 4:
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. Suppose normalized points are in a CM field and an
overfull component of the runner-up graph has only roots of
unity as ratios of incident unit rays. Then in a counterexample
D^2=5-2 sqrt(3), and the overfull component's 2-core is exactly the six
sites specified below. (Overfull means more edges than vertices;
if there is any counterexample, some component is overfull.)
This is a partial result, with no restriction on conductor.
Uses the two-step obstruction of commit 28daa5ddf95ef395038e747f4ed3f012d6fa416a.

1. Algebraic three-ray lemma. Let v,w be roots of unity with
arguments in (0,60°]. Set d=|v+w-1|^2, s=|v-1|^2, t=|w-1|^2.
If d-s and d-t are totally positive, then v=w or {v,w} is
{z,z^2} with z=exp(pi*i/7).
For a root of order m the normalized trace of its real part
is tau(m)=mu(m)/phi(m), by the primitive root sum. Put A=tau
for v, B for w and C for v/w. We have d-s=1+2 Re(v/w-w),
d-t=1+2 Re(v/w-v). They are algebraic integers and, unless
equal to 1, their normalized trace is at least 3/2 by Siegel
(1945 Annals 46, pp. 302–312; see p. 405 of Smyth,
https://aif.centre-mersenne.org/item/10.5802/aif.975.pdf).

If d-t=1, then cos(arg(v/w))=cos(arg(v)), so w=v^2 (w=1 is
not allowed). Analogously d-s=1 forces v=w^2. Both cannot
hold under the angle constraints, so assume w=v^2. Write
m=ord(v)>=12 (arg(v)<=30°). The other trace requires
tau(m)-tau(m/gcd(m,2))>=1/4. Odd m and m divisible by 8 give
zero. For m=4s with s odd >=3 the difference is mu(s)/phi(s);
phi(s)<=4 leaves s=3,5, both of negative Möbius value.
For m=2s with odd s>=7 the difference is -2mu(s)/phi(s),
so phi(s)<=8 leaves s=7,9,15, of which only 7 works. The
unique positive angle of order 14 at most 30° is pi/7.

Otherwise if v!=w, the two trace inequalities give
C>=1/4+max(A,B). The orders of v,w are >=6, whose tau values
are >=-1/6; the order of v/w is >=7, whose positive tau values
are <=1/6 except tau(10)=1/4. Thus if ord(v/w) is not 10,
both A and B are <=-1/12. The only orders >=6 with this
property are 7,11,13,30,42. The exact finite arithmetic
below checks all pairs of allowable original arguments for
these five orders: none satisfies the two trace inequalities.
The bounds and finite tables are exhaustive by phi(m)^2>=m/2
(the product factors p^(a-2)*(p-1)^2 are >=1 except for p=2,
where the factor is >=1/2).

If ord(v/w)=10, choose an embedding with the quotient at
angle +108° or -108°, then allow every automorphism fixing
that quotient. The two strict inequalities imply both rays
have cosine <1/2+cos(108°)<cos(72°). Thus each angle is in
(72°,288°), and the allowed angles for v with w displaced
by 108° lie in a single arc of length at most 108°; there
is no second overlap since 216°+108°<360°. Therefore the
complex average of the images of v in this fiber has absolute
value at least cos(54°)>1/2. On the other hand, in the joint
cyclotomic field, fixing the quotient of order 10 constrains
the exponents only modulo 10. If 4 or 25 divides ord(v),
the average over the lifts on that prime-power part is zero.
If ord(v) has a prime-to-10 part s>1, the average over that
part has magnitude |mu(s)|/phi(s)<=1/2, independently by CRT.
So ord(v)|10, and also ord(w)|10. The only angle in (0,60°]
in mu_10 is 36°, contradicting v!=w. This proves the lemma.

2. Apply it in an overfull 2-core. Translate a branching
vertex to 0; its rays lie in a 60° arc since no two-step
diameter is allowed. An interior ray is normalized to 1.
Its tip continues to r=1-v within the core. The direction v
makes angle at most 60° with 1, by the same two-step rule,
and is not 1. By reflection take positive angle. Choose a
same-side outer tip w and an opposite-side outer tip z0.
Then |r-w|^2=1+2 Re((v-1) conj(w-1))>1, so equals D^2=d.
Both s and t are actual labels <=1. The unique rare label is
the diameter and remains the diameter under every embedding
of the CM field, by Hopf–Pannwitz. Thus d-s,d-t are totally
positive. All local rays relative to the normalized first
edge are roots of unity: take products of signed incident
ratios along paths in the component.

3. The heptagonal option from part 1 is impossible. Put
a=pi/7, and write z0=exp(-i*c), c>0. The square e=|r-z0|^2
is <1 by the opposite-side chord dot product, so d-e is
totally positive. Denoting tau of a root q by T(q), its
mean is 2(C-B+T(z0)-T(v/z0)). If v=exp(2i*a), w=exp(i*a),
then C=B and c<=60°-a<36°. Both z0 (order >=11) and v/z0
(angle <=60°+a<90°) have T(z0)<=1/6 and T(v/z0)>=-1/4
respectively. These exact order bounds follow from the trace
table or phi(m)^2>=m/2. So the mean is <=5/6, contradicting
the AM–GM lower bound 1 for a totally positive algebraic
integer. If v=exp(i*a), w=exp(2i*a), then C-B=1/3,
c<=pi/21, ord(z0)>=42 and arg(v/z0)<=4*pi/21<36°.
Here T(z0)<=1/12 and T(v/z0)>=-1/8. The mean is <=13/12
and Siegel forces d-e=1. But in the original embedding
d-e <= (2-2 cos(2a))+8 sin(a/2)sin(c/2) <=4a^2+2ac
<=2*pi^2/21<1. Thus in every case v=w.

4. The repeated ray has angle a in (0,60°) and D^2=5-4cos a.
Extend r in the core by a different unit edge to r+x (x!=v).
Set y=x/v and z=1/v. Relative to the tip w=v, the new
pair's squared distance is b=|1+x-2v|^2, and
D^2-b=-1+4 Re(y)-2 Re(z/y) is nonnegative under every
embedding (if the pair coincides, this remains true).
The original unsigned angle of y is <=60°: this pair of
rays at r cannot have a diameter chord by 28daa5d. Thus y
has order >=6. For every order >=7 at least one primitive
root has real part <=-1/4, in fact strictly smaller (see the
nearest-to-half residues in 28daa5d). That embedding would
make D^2-b<0. So y is a primitive sixth root. The inequality
now requires Re(z/y)<=1/2 at every embedding; hence z/y has
order at most 6 since order >=7 admits cosine >1/2.
If y=exp(-i*pi/3) then z/y has original unsigned angle <60°,
impossible. Hence y=exp(i*pi/3); the angle a+60° is strictly
between 60° and 120°, with order at most six. It must be
72° or 90°, giving a=12° or 30°.

At the vertex 1 there are three unit rays to 0, r, and
r+x=1+exp(i*(a+120°)). The ray to 0 is interior and continues
back to the old opposite tip z0. Apply part 1 in this
reflected branch: the same-side outer ray differs from the
interior ray by 60°-a (48° or 30°), neither of the two
exceptional heptagonal angles. Thus z0=exp(i*(a-60°)).
If a=12°, the square from z0 to r+x is 5-4 cos(48°)>D^2,
impossible. If a=30°, the resulting six sites, centered at
1/2, are precisely (+-1/2,0) and (+-(sqrt(3)-1)/2,+-1/2)
with both signs independent. Their unit graph has seven
edges, so this component itself is not excluded by a simple
unit-graph edge count. 5. The six-site 2-core is sealed. Write h=sqrt(3)/2,
g=h-1/2, and use the centered coordinates just given.
At either horizontal endpoint there are already outer rays
separated by 60° and their midpoint ray. Any additional
core neighbor would be strictly between the two outer rays
(all pairs of rays are separated by <=60°). Using the new
ray as the interior ray in parts 2–4, with the existing
two outer rays as the witnesses, forces the angle to the
same-side outer ray to be 30°. It would be the already
occupied midpoint ray, impossible.

At a corner, by the two reflection symmetries it suffices
to consider P=(g,1/2). The two known unit rays are
(-h,-1/2) and (0,-1), separated by 60°. Again any added core
ray must be their midpoint (-1/2,-h) by parts 2–4.
The new tip R=(g-1/2,1/2-h) then has to continue back by
one of the two known outer rays, since the repeated ray was
forced in part 3. These two possible continuations give
Q1=(2h-1,1-h) and Q2=(h-1,3/2-h).
Relative to the fixed corner (-g,-1/2), their squared
distances are 12-12h and 10-10h, respectively. The first
exceeds 5-4h (since 7>4sqrt(3)); the second is strictly
between 1 and 5-4h (since 5/6<h<9/10). Both are forbidden.

No core edge extends from any of the six sites, proving the
theorem as the 2-core of a connected component is itself
connected when nonempty: a connecting path between core
vertices cannot be pruned. Trees attached to this core and
other components have not been excluded, and the seven unit
edges on six vertices mean that simply bounding the unit
multiplicity by n cannot finish the argument. Nor does the
argument cover non-root ratios or unrestricted fields.
*/
import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):a;
function trace(n){
  let mu=1,phi=n;
  for(let p=2;p<=n;p++)if(n%p===0){
    phi=phi/p*(p-1);mu=-mu;n/=p;
    if(n%p===0)mu=0;
    while(n%p===0)n/=p;
  }
  return [mu,phi];
}
const cmp=([a,b],[c,d])=>a*d-c*b;
const list=(a,b,f)=>Array.from({length:b-a+1},(_,i)=>a+i).filter(f);
const ord=list(6,288,n=>cmp(trace(n),[-1,12])<=0);
assert(JSON.stringify(ord)==="[7,11,13,30,42]");
for(const n of list(6,288,()=>true)){
  assert(cmp(trace(n),[-1,6])>=0);
  if(n>=7&&n!==10)assert(cmp(trace(n),[1,6])<=0);
  if(n>=11){
    assert(cmp(trace(n),[-1,8])>=0);
    assert(cmp(trace(n),[1,6])<=0);
  }
  if(n>=42)assert(cmp(trace(n),[1,12])<=0);
}
assert(JSON.stringify(list(3,32,n=>n%2&&trace(n)[1]<=4))==="[3,5]");
assert(JSON.stringify(list(7,128,n=>n%2&&trace(n)[1]<=8))==="[7,9,15]");
let pairs=0;
for(const n of ord)for(const m of ord)for(let a=1;6*a<=n;a++)if(gcd(a,n)===1)
for(let b=1;6*b<=m;b++)if(gcd(b,m)===1&&a*m<b*n){
  const l=n*m/gcd(n,m),p=b*(l/m)-a*(l/n), c=trace(l/gcd(l,p));
  const A=trace(n),B=trace(m),[x,y]=cmp(A,B)>=0?A:B;
  assert(cmp(c,[4*x+y,4*y])<0);
  pairs++;
}
// All coordinates below are in Q(h), where h^2=3/4.
// Represent a+b*h as [a,b]; fractional coefficients here are dyadic.
const add=([a,b],[c,d])=>[a+c,b+d];
const sub=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c+3*b*d/4,a*d+b*c];
const sqDist=(a,b)=>a.map((x,i)=>sub(x,b[i])).map(x=>mul(x,x)).reduce(add);
const eq=([a,b],[c,d])=>a===c&&b===d;
const pts=[[[-.5,0],[0,0]],[[.5,0],[0,0]]];
for(const a of [-1,1])for(const b of [-1,1])pts.push([[-a/2,a],[b/2,0]]);
let unit=0;
for(let i=0;i<6;i++)for(let j=0;j<i;j++)if(eq(sqDist(pts[i],pts[j]),[1,0]))unit++;
assert(unit===7);
const pin=[[.5,-1],[-.5,0]];
assert(eq(sqDist([[-1,2],[1,-1]],pin),[12,-12]));
assert(eq(sqDist([[-1,1],[1.5,-1]],pin),[10,-10]));
console.log({negativeTraceOrders:ord,anglePairs:pairs,unit,cornerObstructions:2});
