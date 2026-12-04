// Erdős dot 2 | #132 | aligned and near-aligned universal-pin contacts.
// https://www.erdosproblems.com/132
//
// This strengthens 9574bccc349a83f2db0e35142d6d3d167686f27f and
// is not a resolution of the unrestricted conjecture. With L=1
// and a global universal pin p for the two largest lengths 1,D,
// let A,B be the unit and radius-D sites about p, and delta<1 the
// shortest distance. If delta is attained across the rings, set
//   alpha=2asin(delta/2), beta=2asin(delta/(2D)),
//   gamma=acos((1+D²-delta²)/(2D)).
// Result 1: if gamma=0 (equivalently delta=D-1), m(delta)<=n-1,
// with no irrationality assumption.
// Result 2: if 0<2gamma<=alpha/3, 2gamma<beta, and there is no
// positive k<min(|A|,|B|) with k*(alpha-beta)=2gamma, the same
// m(delta)<=n-1 bound holds. In particular, all potentially
// obstructing resonances here are equal-step drift, not arbitrary
// commensurability of the two within-ring angles.
//
// As in 9574bcc, all sites can be ordered by unwrapped bearings
// in an interval of width <pi, with B itself contained in a
// subinterval of length <=pi/3. Contract each within-ring
// shortest-edge chain; steps have angles alpha in A, beta in B.
// For 0<=2gamma<beta the cross contacts form an order-preserving
// matching. This includes gamma=0: a cross contact at identical
// bearing has a unique mate, and the matching preserves order
// across the bearing ties. Upon contracting the chains the
// underlying simple graph is a forest: in any putative cycle the
// first A chain has two B neighbors j<j'; j would have to join a
// later A chain, contradicting monotonicity. Thus any extra
// cycles arise only from parallel edges between the same two
// chains. We charge each extra (non-first) cross edge to the
// angular interval on B between it and the preceding cross edge
// between those same chains. The interiors of these charge
// intervals are disjoint over all chain pairs: along the matching
// order, the two chain indices are both nondecreasing, so matches
// for a given chain pair form a contiguous block.
//
// For any such interval let its length be l*beta and the
// matching A-interval's length k*alpha. Then k,l>=1 and
// Delta=k*alpha-l*beta is 0 or +/-2gamma. Since |Delta|<=2gamma
// and alpha>beta>2gamma, necessarily l>=k. If l=k then
// Delta=k*(alpha-beta)>0 and therefore must equal 2gamma.
// This is impossible in Result 1, or excluded in Result 2.
// For l>k,
//   l*(alpha-beta) = (l-k)*alpha+Delta >= alpha-2gamma.
// Also, by the mean value theorem for asin and beta>=delta/D,
//   (alpha-beta)/beta <= (D-1)/sqrt(1-delta²/4).
// Combining and using alpha>=delta>=D-1 (cross pair),
//   l*beta >= (alpha-2gamma)*sqrt(1-delta²/4)/(D-1).
// In both results 2gamma<=alpha/3, hence the right hand side is
// strictly greater than (2/3)*(sqrt(3)/2)=sqrt(3)/3>pi/6.
// Thus at most one disjoint charge interval fits into the B arc
// of length <=pi/3. There is at most one extra parallel edge, in
// the whole graph. Adding back the chains leaves at most
// |A|+|B| shortest edges. The pin p is not incident with a shortest
// edge, so this is n-1.
//
// Optional refinement of the arithmetic list in 9574bcc: for
// *any* 2gamma<beta, a parallel interval can only have
// l-k in {0,1,2}. Its l*beta cannot exceed pi/3, so
//   (l-k)*alpha = l*(alpha-beta)-Delta
//     <= (pi/3)*(D-1)/sqrt(1-delta²/4)+2gamma
//     < (2*pi/(3*sqrt(3))+1)*alpha < 3*alpha.
// If gamma=0 only l-k=1 is possible, regardless of multiplicity.
//
// Remaining next steps: equal-step drift can evade the interval
// budget because its k*alpha-l*beta is positive, not wraparound
// compression around the outer arc; the two tangencies still
// need separate analysis. The proof does not presume the second
// or minimum distance is always rare.
//
// Numeric regression of the analytic estimates; not a proof.
import assert from "node:assert/strict";
let tests=0;
for(let i=1;i<800;i++)for(let j=1;j<=i;j++){
 const d=i/800,D=1+j/800,a=2*Math.asin(d/2),b=2*Math.asin(d/(2*D));
 assert((a-b)/b<=(D-1)/Math.sqrt(1-d*d/4)+1e-12);
 if(j===i){
  assert(a*b/(a-b)>Math.PI/6);
  assert(a*b/(a-b)>(Math.PI/3)/2);
 }
 tests++;
}
console.log(tests+" angular-spacing checks passed.");
