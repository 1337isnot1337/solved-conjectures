import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach (#132), PARTIAL.
Source: Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4,
https://www.erdosproblems.com/132.

Threshold theorem for one exceptional site. Normalize runner-up to 1
and diameter to D>1. Given p, suppose all but one other point are
on rings A,B of radii 1,D centered at p, and q is inside A.
Let delta<1 be the minimum on the core, with chord angles alpha,beta
and cross angle gamma, and assume 0<=2gamma<beta<=1/8.
If the global minimum is shorter than delta, it is incident only
to q and is rare. Otherwise the conjecture is proved under these
hypotheses with no resonance exclusion, including cases where the minimum
becomes overfull only after q is added. Unlike 8b7fcdc, the core need
not be overfull.

Put x=beta/2, s=sin x<=1/16, c=cos x, and u=Ds=delta/2.
As D-1<=delta=2Ds, D<=8/7, u<=1/14. As in 8b7fcdc,
the four companion labels f(beta +/- gamma), f(alpha +/- gamma)
are less than 2/7, and delta<1/7. Bearings for all core sites
unwrap into an interval shorter than pi as in 69ea837.

For the minimum label, q has at most one B neighbor. Indeed
f(x)>delta gives
 (D(c-sqrt(3)s)-1)(D(c+sqrt(3)s)-1)>0.
The latter factor is positive, so D>1/(c-sqrt(3)s).
Now D^2-delta^2>1, using c>sqrt(3)s to compare
1-4s^2>(c-sqrt(3)s)^2. For q's radius r<1, the B angular
cosine (D^2+r^2-delta^2)/(2Dr) is strictly decreasing in r,
so the angular offset at r is less than the offset gamma
at r=1. Two B neighbors would therefore be too close.
Together with the two possible A neighbors, q adds at most three
minimum edges (if q-p has length delta, r=delta<1/7 and neither
ring can meet q at delta).

Let c_A,c_B count the shortest-chord paths in the two rings
including isolates, and M the cross matching size at delta.
If the global minimum is overfull, m_core(delta)=a+b-c_A-c_B+M
and the three-incidence bound imply M>=c_A+c_B.
Hence each ring has a non-isolated matched vertex. If either has
an internally matched vertex, it gives both companion signs for
that ring; the other ring supplies at least one sign. Use the two
distinct common-sign labels (alpha>beta). Their core total is
<=2(a+b)-2 by the two-label slot argument of 69ea837. Their q
incidences are <=4 by the cosine-slot lemma of 8b7fcdc, whose
incidence proof uses beta<=1/8 but does NOT require overfullness
of the core. Thus their sum is <=2(a+b)+2<2n, and one is rare.
This works also when gamma=0; the two signs then identify the
same label on a given ring, but the two rings give different ones.

Suppose neither ring has an internally matched vertex. Then
M<=2c_A and M<=2c_B. All inequalities must be tight:
c_A=c_B=M/2 and every chain has two matched endpoints.
The cross matching preserves angular order since the same-ring
spacing exceeds 2gamma, so chains are paired in order, endpoints
to endpoints. Also m_core(delta)=a+b; overfullness in the full
set forces exactly THREE minimum contacts at q, necessarily two
on A and one on B. We now rule this out.

Write t_A,t_B for the minimum contact's absolute angular offsets
from ray pq on A,B. The A contacts have bearings +/-t_A, while
the B contact has bearing t_B or -t_B. We have r>=D-delta and
t_B<gamma by the preceding monotonicity; gamma=0 is impossible
if a B contact exists. In fact t_A>alpha/2: the equivalent
condition is |r-cos(alpha/2)|<sqrt(3)u, obtained by comparing
the A contact cosine with cos(alpha/2). Its upper inequality
follows from r<1<sqrt(1-u^2)+sqrt(3)u. For the lower inequality,
D>1/(c-sqrt(3)s) gives D-1>sqrt(3)Ds=sqrt(3)u. Hence
r>=D-delta>1-(2-sqrt(3))u>sqrt(1-u^2)-sqrt(3)u.

Also t_A-t_B>=alpha-gamma>gamma, with the first inequality
from the following monotonicity. Vary r from its given value
to 1, keeping both target radii and delta fixed (both circles
continue to intersect for every such r). The angle t_R(r) has
derivative [R^2-delta^2-r^2]/[2Rr^2 sin(t_R)]. Here
0<t_D<t_1<pi/2 whenever r>D-delta: the contact cosine
increases with R>=1. Its numerator divided by R is increasing
in R, and the B numerator is positive; so t_D'(r)>t_1'(r)
(whether the A numerator is nonpositive or positive).
Thus t_1-t_D is decreasing in r, with its value at 1 equal
to alpha-gamma; use continuity at radial tangency. Therefore the
B minimum-contact vertex does not match any A at delta: every A
has absolute bearing >=t_A by the global minimum condition.

Choose the unwrapped angular interval so that ray pq has angle 0.
This is consistent because the two A contacts at +/-t_A must
appear with their shorter angular separation (<pi), so the
interval includes their midpoint ray. Every A is on one of two
sides and no A chain crosses the ray (the gap is 2t_A>alpha).
Cross minimum edges preserve sides, as |bearing(A)|>=t_A>gamma.
Consequently each B chain has matched endpoints on the same
side, since both endpoints match one A chain. The B contact at
q is the first B site on its side when read outwards from the
ray: any B strictly between it and the ray would be closer to
q than delta. Thus it must be an endpoint of its B chain,
contrary to its being unmatched. A B contact of bearing zero
also contradicts the same-side endpoint statement directly.
This eliminates endpoint saturation and proves the threshold
theorem. The general #132 conjecture remains open.

Numerical replay supplements the contact-angle argument.
*/
let samples=0,contact=0;
for(let j=1;j<=240;j++){
 const beta=j/1920,x=beta/2,s=Math.sin(x),c=Math.cos(x);
 const D0=1/(c-Math.sqrt(3)*s),D1=1/(1-2*s);
 for(let i=1;i<50;i++){
  const D=D0+(D1-D0)*i/50,delta=2*D*s,alpha=2*Math.asin(delta/2);
  const angle=(R,r)=>Math.acos(Math.min(1,(R*R+r*r-delta*delta)/(2*R*r)));
  const gamma=angle(D,1);
  assert(D*D-delta*delta>1 && 2*gamma<beta);
  for(let k=0;k<20;k++){
   const r=(D-delta)+(1-D+delta)*k/20;
   let A=angle(1,r),B=angle(D,r);
   assert(A>alpha/2 && B<gamma && A-B>=alpha-gamma-1e-8 && A-B>gamma);
   if(B>0)contact++;
   samples++;
  }
 }
}
assert(samples===235200&&contact>0);
console.log({samples,contact});
