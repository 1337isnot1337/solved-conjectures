/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=35 the Erdős–Pach conclusion holds for runner-up /
diameter <=.7417. Full target (Erdős–Fishburn Conjecture 4):
every n>=5 distinct planar sites determine a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
The unrestricted conjecture remains open.

Normalize diameter to 1. Take .74095<r<=R=.7417, D=.050119.
As in 90c3e6d only the triangle-free induced matching case
needs a stronger argument in this band. Use the same
clusters and incidence counts, checked below.

1. Signed midpoint penalty for a potential central witness.
Orient the two matched axes so a chosen cross witness has
length e=|m+(v-u)/2|, b=|m|, c=-(u dot v)/2, delta=r^2-.5.
The same bounds from 90c3e6d give
 e^2>=max(.5-3D+4b^2,.5-D+2b^2-2b*sqrt(.5-D+b^2)).
They also give |c|<=delta-b^2. Assume two lens points
have distance e; put their direction d and shrink the
segment concentrically to length 2t, any certified lower
bound on e. This does not change the direction or midpoint.
Write p_i=|d dot u_i|, Z_i midpoint from the ith pair
center, and A_i=2t*d+sgn(d dot u_i)*u_i.
Do not drop the signed term in the disk inequalities:
the same two opposite disk inequalities, taken as a
maximum rather than only as an average, give
 t^2+|Z_i|^2+t*p_i+|A_i dot Z_i|<=r^2-.25.
Use B0=R^2-.25, A^2=.5-D+b^2, K=(B0-t^2)/t.
As in 90c3e6d, p_i<=K, p_1+p_2>=K+sqrt(2A^2-K^2)
when A<=K<=sqrt(2A^2), and each p_i>=H=sqrt(2A^2-K^2).
The simple half-difference bound also gives
 e<=Ehi=sqrt(A^2+4B0)-A.

When the earlier averaged midpoint bound does not suffice,
the exact checks below establish the following hypotheses.
First c<0: otherwise the cross-length estimate at c=0
gives e^2>=.5+b^2-sqrt(2)*b>.5-1.415*.075>Ehi^2.
Here the same monotonicity in c as in 90c3e6d applies.
Put k=v-u and h=v+u. Then |h|>=sqrt(2), |k|>=1.34.
The projection signs on u,v must be opposite. Indeed
if they agree then |d dot (h/|h|)|<=2K/sqrt(2),
|d dot (k/|k|)|<=(K-H)/1.34, whose squared upper
bounds add to less than 1 by the check. Choose sign of d
so that d dot v>0>d dot u. Thus A_1+A_2=4t*d+k and
A_1-A_2=-h. Define eta=(K-H)/sqrt(2); then the component
of d along h/|h| has magnitude <=eta and its component
along k/|k| is >=sqrt(1-eta^2).

The identity e^2=.5+b^2+c + m dot k yields
 -m dot (k/|k|) >= (.5-D+2b^2-Ehi^2)/(2K) = Q >0:
indeed |k|<=2K from the two-axis projection bound using
c<0, and the numerator is an upper-bound deficit.
The following C is the exact absolute midpoint residual
at the average of the pair centers:
 C=|(A_1+A_2) dot m|/2.
It is at least ((4t*sqrt(1-eta^2)+2A)*Q-4t*eta*b)/2
by the projections above and |k|>=2A.
For Z the common midpoint measured from the average
pair center, z=|Z|, then the two residual magnitudes
sum to at least max(0,C-L*z), with L=|h|. This is the
triangle inequality on their signed difference, since
Z_1=Z+m/2, Z_2=Z-m/2. Also
 (|Z_1|^2+|Z_2|^2)/2=z^2+b^2/4.
Now z^2+max(0,C-L*z)/2>=C^2/L^2: the expression
decreases up to z=C/L and increases thereafter, since
C<=L^2/4. The latter is automatic: b<.075, t<.35,
so C<.128 and L^2>=2. Therefore a necessary inequality is
  t^2+t*(K+H)/2+b^2/4+C^2/L^2 <= B0.
The replay covers b in [0,.075] by exact interval
comparisons, bounding L^2 above by 2+4D-4b^2. It finds
a strict contradiction, using this additional term in
1,191 boxes and the simpler bound in the others. Each
test is on an entire interval, not a sampled point.

2. Matching geometry and counts.
For the fixed matching, keep the EW frame from 90c3e6d.
We have v_y>.99496, |m_y|<.05543, |m|<.075,
|v_x|<=2D, and S=(x,-j) has .4471<j<.54784,
|x|<.10024 using v_y minus the upper N height for j.
Single ties obey the same transverse inequality,
so |t0|<.204, s<.022 and |P-W|<.2053. The west branch
follows from |P-m|<.54784 as before (otherwise x>=.5
and x<.598, while |t0|<.604). Opposite gap >.956>r;
adjacent distance-square increase is at most
.022*(1+.101)+2*.204*.54784<1-R^2.
The adjacent angular derivative sign follows from
|Q_y|>.4471-.2053=.2418 and .2418*.9788>.551*.204.
Intracluster distances remain below .4106.

Double-tie root and inheritance checks extend directly:
f(l)>1.25, the outer x exceeds .5, inner y exceeds
.204, and far inheritance follows from 1-2*.204>R^2.
Opposite orientations give an even cycle. To rule out
adjacent fifth orientations, split the same Jensen
horizontal separation estimate. If j>=.4481, use
|x|<.10024; it exceeds R. Otherwise m_y>.49748-.4481,
b^2>.00243, and both |x| and |v_x| are less than .09538:
each is bounded by 2(delta-b^2), since |m_x|<=delta-b^2
by the cross averages. Now v_y>.99543 and j>.44758
by subtracting .54784. These lower j and upper |x|
bounds also give Jensen separation >R. In either case
a second fifth pin would create a diameter triangle.

The correlated chord formula of 90c3e6d applies in
.399<a<.601, .4471<j<.54784. It gives |F-W|<.542
for the two near fixed pins. The exact replay gives
every adjacent witness e>.606, so no fixed near
fifth chord is at e. For the special one-witness case
with extra P, if t0>0 the near chord decreases from W.
Otherwise the swapped cross identity gives m_y<0 and
j>.49748, strengthening the same chord bound to .476.
Then |F-P|<.476+.2053<r. Thus the one-witness count
still excludes the fifth runner-up edge.

In the centered frame the norm inequality gives
central norm <.346 using projection coefficient .6707
and shift term .075*t+D/2. Angular fixed-pin error
<.02527 and total error <.063 in the bisected frame.
For F the signed normal argument of 90c3e6d gives
|F|<.638 (adjacent center displacement error <.126,
|n-n0|<.193 from the squared normalized-vector identity,
h<.953 and |h-a0|<.600). Cardinal norm <.560.
Hence central points are diameter isolates, the full
core lens has center in its interior, and central pairs
cannot be at r. Section 1 excludes witnesses among
central points. The active-disk/forward-cap arguments
and the counts of 577c5e6 apply unchanged, yielding a
subdiameter distance of multiplicity <=35.

Run: node signed_midpoint_cutoff_7417.mjs
https://github.com/1337isnot1337/solved-conjectures/commit/90c3e6d2774652fcb4f76f58f2559ec184bbbaed
https://github.com/1337isnot1337/solved-conjectures/commit/577c5e64a238316a7d20fe63b1be61dcde6bc769
https://github.com/1337isnot1337/solved-conjectures/commit/6e83d59969b1cd9d9cb0e50043b146782de2b428
*/
import assert from "node:assert/strict";
const M=1000000000n,S=M*M,R=741700000n,D=50119000n,q=x=>x*x;
const sqrt=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}};
const ceil=(n,d)=>(n+d-1n)/d;


let scalarChecks=0;const ok=b=>{assert(b);scalarChecks++;};
ok(q(R)-S/2n<D*M && q(994960000n)<S-4n*q(D));
ok(D*(M+2n*D)<55430000n*994960000n && q(D)+q(55430000n)<q(75000000n));
ok(q(547840000n)>q(R)-S/4n && 994960000n-547840000n>447100000n);
ok(2n*D<100240000n && 547840000n+D<598000000n && 547840000n+55430000n<604000000n);
ok(q(98000000n)+q(604000000n)<S);
ok(q(204000000n)+2n*(994960000n-110860000n)*204000000n>8n*D*M);
ok(q(978000000n)+q(204000000n)<S && q(22000000n)+q(204000000n)<q(205300000n));
ok(956000000n>R && q(R)+22000000n*(M+101000000n)+2n*204000000n*547840000n<S);
ok(q(978800000n)+q(204000000n)<S && M/2n+D<551000000n);
ok(447100000n-205300000n===241800000n && 241800000n*978800000n>551000000n*204000000n);
ok((4n*q(1250000000n)+S)*q(R)<4n*S*S);
ok(399760000n*M+2n*447100000n*1250000000n>S);
ok(399760000n*1250000000n-547840000n*M/2n>204000000n*M);
ok(q(R)+2n*204000000n*M<S);
ok(q(497480000n-448100000n)>2430000n*M && 2n*(D-2430000n)<95380000n);
ok(q(995430000n)<S-q(95380000n) && 995430000n-547840000n>447580000n);
for(const [j,x] of [[448100000n,100240000n],[447580000n,95380000n]]){
 const J=q(j),F=S/4n+q(x),T=J+F;
 ok(J*(4n*S-T)>q(R+M/2n)*T && 4n*F*S>q(q(547840000n)+F));
}
ok(q(547840000n)<3n*q(399000000n));
ok(4n*q(447100000n)*S>q(q(601000000n)+q(547840000n)));
for(const [j,aS,si,L] of [[447100000n,927210000n,596870000n,542000000n],
                         [497480000n,920770000n,637640000n,476000000n]]){
 const ell=q(601000000n)+q(j);
 ok(4n*q(aS)+ell<4n*S && q(si)*ell<q(j)*S);
 ok(601000000n*M/2n+aS*si>S-q(L)/2n);
}
ok(476000000n+205300000n<740950000n);
ok(2n*q(670700000n)<(M-2n*D)*M);
ok(2n*(q(346000000n)+(670700000n-75000000n)*346000000n-q(R)+S/4n)>D*M);
ok(M*M<1008000000n*994960000n && 504000000n*D<25270000n*M && 25270000n+37500000n<63000000n);
ok(8n*q(353500000n)<S && 8n*q(354000000n)>S && 2n*q(707100000n)<S);
ok(4n*q(953000000n)+q(606000000n)>4n*S && 953000000n-353500000n<600000000n);
ok(q(126000000n)*S<q(193000000n)*606000000n*707100000n);
ok(q(600000000n)*S+354000000n*953000000n*q(193000000n)<q(638000000n-25270000n)*S);
ok(S/4n+22000000n*M<q(560000000n-37500000n));
ok(346000000n+638000000n<M && 692000000n<740950000n && 542000000n<606000000n);
ok(q(1340000000n)<2n*S-4n*D*M && q(1414000000n)<2n*S && q(1415000000n)>2n*S);
const B=q(R)-S/4n;
let min=null,passed=0,dual=0;
for(let lo=0n;lo<75000000n;lo+=10000n){
 const hi=lo+10000n,A2=S/2n-D*M+q(lo), A=sqrt(A2);
 const pHi=sqrt(S/2n-D*M+q(hi))+1n;
 const E1=S/2n-3n*D*M+4n*q(lo), E2=S/2n-D*M+2n*q(lo)-2n*hi*pHi;
 const E=E1>E2?E1:E2;
 if(!(E>q(606000000n)))assert(false, "cross "+lo);
 const t=sqrt(E)/2n, K=ceil(B-q(t),t);
 passed++;
 if(q(K)<A2) continue;
 if(2n*A2<q(K))throw Error("wide "+lo);
 const H=sqrt(2n*A2-q(K));
 let gap=4n*q(t)+2n*t*(K+H)+q(lo)-4n*B;
 if(gap>0n)continue;
 dual++;
 assert(t<350000000n);
 const eHi=sqrt(A2+4n*B)+1n-A;
 if(q(eHi)>=S/2n-1415000000n*75000000n)throw Error("cross sign "+lo);
 if(2n*q(K)*q(1340000000n)+q(K-H)*S>=S*q(1340000000n))throw Error("axis sign "+lo);
 const eta=ceil((K-H)*M,1414000000n), gamma=sqrt(S-q(eta));
 const G=S/2n-D*M+2n*q(lo)-q(eHi);
 if(G<=0n)throw Error("skew "+lo);
 const Q=G/(2n*K);
 const C=((4n*t*gamma+2n*A*M)*Q-4n*t*eta*hi)/(2n*S);
 if(C<=0n)throw Error("penalty "+lo);
 const L2=2n*S+4n*D*M-4n*q(lo);
 gap+=4n*q(C)*S/L2;
 if(gap<=0n)throw Error("gap "+lo+" "+gap);
 if(min===null||gap<min)min=gap;
}
assert(passed===7500&&dual===1191);
console.log({scalarChecks,passed,dual,min:String(min)});
