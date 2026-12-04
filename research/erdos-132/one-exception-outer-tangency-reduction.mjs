import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132.

Outer tangency with one exceptional site: reduce all outstanding
instances to 11 or 12 sites and at most two shortest-contact forest
components.
What remains is a continuous angular problem, not an exhaustive
finite check. The general conjecture is not resolved.

Notation: normalized second-largest distance 1, diameter D,
pin p, rings A (radius 1) and B (radius D), q at r<1, and N shell
sites, n=N+2. Let delta be the core minimum, beta and alpha its
chord angles, gamma=beta/2 the cross angle. If adding q shortens
the minimum, the new minimum only meets q and is rare. Use the
small-order n<=10 result from Section 4.4 in
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
and the already covered delta>=19/50 regime (767b889).
If no cross minimum edge exists, the two shell path counts suffice
after adding q (which contributes <=4 excluding pq, and if pq
is minimum then delta<1/2 excludes any shell contact at that length).
Assume both shells and a cross minimum pair exist. As before,
unwrap all shell bearings in an interval shorter than pi.
Put x=beta/2, s=sin(x), c=cos(x). Outer tangency gives
 D=1/(c-sqrt(3)s), delta=2Ds, alpha=2asin(delta/2).
In particular D^2-delta^2>1 via c>sqrt(3)s; here beta<pi/6
because tan(x)<1/(2+sqrt(3)) by delta<1. The B contact angle
t_D at q is strictly below gamma, and at most one B can contact q
at the minimum, because 2t_D<beta. So q has at most three minimum
edges, including any pin edge. If it has three, there is one on B.
The B contact cannot be an outer endpoint of a shortest triangle:
the derivative comparison of 3da8968 (valid for this outer
tangency too, since D^2-delta^2>1) gives
 t_1-t_D>=alpha-gamma>gamma
when both q contact circles are defined. Thus a triangle with
an endpoint at +/-t_D would demand an A midpoint closer to q
than delta (its bearing would have absolute gap <=t_D+gamma).
If q has one B contact, both circle intersections are defined on
[r,1], as required for the derivative comparison.

SMALL OUTER ANGLES beta<pi/15. This completes the entire range,
not just delta<=1/8. Use e7cbc13: when T shortest triangles are
present and d3=f(3beta/2) or d4=f(alpha+beta/2) occurs, that
alternate label has valid directional slots and all three
contact angles exceed beta. Three vertices of any triangle
have angular span beta, so occupy three distinct monotone
paths of the alternate-label graph. The shell contributes <=N-3
and q adds <=5, at most n overall; the pin has no alternate
edge to a shell. If both alternate labels are absent all triangles
are isolated and the residual minimum graph is a subgraph of a
path after omitting the possible skipped-B leaves (equivalently
use e7cbc13's gap charge). For two or fewer q incidences, the shell
bound N suffices. For three, q touches the nonempty residual graph
at its B contact by the preceding exclusion, saving one edge.
If T=0 the minimum shell graph is a forest with <=N-1 edges,
as detailed below, and three q incidences are harmless.

ANGULAR PACKING AT LARGER OUTER ANGLES. Write rho=2asin(D/2)
(the range delta<19/50 ensures D<3/2). A span greater than pi/3
would correspond to a distance >1, so it must be exactly rho.
In that event every interior A has to lie in the intersection
of the two angular pi/3 intervals about the two extremes: an
interior distance to an extreme is strictly less than D, hence
cannot exceed runner-up 1. This intersection has width 2pi/3-rho.
At beta>=pi/15, alpha>0.2576 and rho>1.322. Thus six inner sites
are impossible: their required span >=5alpha>pi/3, while
their four interior sites need span >=3alpha>2pi/3-rho.
At beta>=pi/12, alpha>0.34 and rho>1.42; five inner sites have
span >=4alpha>pi/3 and their three interior sites need
2alpha>2pi/3-rho, also impossible. All these inequalities need
only the boundary values because D and delta increase with x.
Here are rational certificates (replayed below): lower-bound x
by 104719/10^6 and 130899/10^6 respectively; use
cos(x)<=1-x^2/2+x^4/24, sin(x)>=x-x^3/6, sqrt(3)>1732/1000
at the lower bound to get a lower D. (The function
cos x-sqrt(3)sin x is strictly decreasing.) Then
alpha>=delta+delta^3/24 and rho>h iff D>2sin(h/2);
bound the latter sine by its degree-five upper Taylor polynomial.
The outer span <=pi/3 gives at most six B at beta=pi/15,
at most five for beta>pi/15, and at most four for beta>pi/12.
At beta=pi/15 with six B, or beta=pi/12 with five B, the outer
span is saturated: all B lie at 0,beta,...,(b-1)beta with
(b-1)beta=pi/3. Each A inside the span must be at a midpoint
by the cross minimum gamma=beta/2, and adjacent midpoint slots
cannot both be used (alpha>beta). On the outside, a left exterior
A has angular gap greater than pi/3 to the last B; its cross
distance exceeds 1, since f(pi/3)^2=1+D^2-D>1. It is therefore
exactly D, and its angular gap is
acos(1/(2D))=pi/3+x using 1/D=c-sqrt(3)s.
Thus its bearing must be -x. Similarly the only right exterior
slot is pi/3+x. Either exterior slot forbids its neighboring
midpoint (distance beta in angle). With b=6 this gives a<=4;
with b=5 it gives a<=3, by counting a nonconsecutive subset of
the remaining midpoint slots. Thus the outstanding n>=11
requires beta in [pi/15,pi/12), b<=5, a<=5 and n<=12.
Above or at pi/12 we have n<=10.

FOREST REDUCTION. Erase the B-B edge of each of the T shortest
triangles. Outer-tangency minimum B-B edges may skip only a
single inner midpoint (exactly their triangle); hence all
remaining B-B edges and all cross minimum edges are consecutive
in angular order. A minimum A-A edge can skip at most one B:
alpha<2beta, from D<2c as in e7cbc13, so it cannot contain two B
separated by beta and each at least gamma from its endpoints.
A skipped B has at most one cross edge now (two would require
alpha=2gamma=beta), and cannot have a remaining B-B edge because
it would have to skip an A. Delete these leaves or isolates and
the rest of the graph is a subgraph of a path. This is a forest
on N shell vertices with kappa components inclusive of isolates.
The deleted triangle bases are different edges, so the exact
shell minimum count is N-kappa+T. Because alpha>beta, occupied
midpoints cannot use consecutive B gaps; in particular distinct
triangles have disjoint B endpoints, giving 2T<=|B|.

If delta is overfull after adding q, then kappa<=T, and when
q contributes <=2 one needs kappa<=T-1. If q contributes three,
it meets a B outside all triangles by the contact-angle argument,
so 2T<=|B|-1. Either way kappa<=2 since |B|<=6. These are
necessary conditions on every geometry in the remaining interval.
They do not claim the configurations all exist or all fail.

Exact rational endpoint certificate plus a supplemental angle grid.
*/
const G=(a,b)=>{while(b){[a,b]=[b,a%b];}return a<0n?-a:a;};
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=G(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const neg=([a,b])=>[-a,b];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const gt=([a,b],[c,d])=>a*d>b*c;
function pow(a,k){let z=Q(1);while(k--)z=mul(z,a);return z;}
const sinLo=x=>sub(x,div(pow(x,3),Q(6)));
const sinHi=x=>add(sinLo(x),div(pow(x,5),Q(120)));
const cosHi=x=>add(sub(Q(1),div(pow(x,2),Q(2))),div(pow(x,4),Q(24)));
for(const [m,alphaLo,rhoLo,k] of [
 [104719,Q(2576,10000),Q(1322,1000),3],
 [130899,Q(34,100),Q(142,100),2]
]){
 const x=Q(m,1000000);
 const Dlo=div(Q(1),sub(cosHi(x),mul(Q(1732,1000),sinLo(x))));
 const dlo=mul(Q(2),mul(Dlo,sinLo(x)));
 assert(gt(add(dlo,div(pow(dlo,3),Q(24))),alphaLo));
 assert(gt(Dlo,mul(Q(2),sinHi(div(rhoLo,Q(2))))));
 assert(gt(add(mul(Q(k),alphaLo),rhoLo),Q(20944,10000)));
 // pi < 3.1416, so 2pi/3 < 2.0944.
}
let samples=0;
for(let j=0;j<=1600;j++){
 const beta=Math.PI/15+j/1600*(.285-Math.PI/15),x=beta/2;
 const D=1/(Math.cos(x)-Math.sqrt(3)*Math.sin(x)),d=2*D*Math.sin(x);
 if(d>=19/50)continue;
 const a=2*Math.asin(d/2),rho=2*Math.asin(D/2);
 assert(3*a+rho>2*Math.PI/3 && a<2*beta);
 if(beta>=Math.PI/12)assert(2*a+rho>2*Math.PI/3);
 samples++;
}
console.log({exactEndpoints:2,samples});
