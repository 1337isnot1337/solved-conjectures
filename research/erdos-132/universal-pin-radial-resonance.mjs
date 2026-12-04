// Erdős dot 2 | #132 | unrestricted universal-pin case, partial.
// https://www.erdosproblems.com/132
//
// Let the long graph join the two largest distances L<D and have
// a universal vertex p; no cograph or P4-sparse hypothesis. Set
// L=1, let delta be the global shortest distance, A the sites at
// radius 1 about p, and B those at radius D. For n>=6, delta<1:
// otherwise there would be at most two distances and <=5 sites.
// (n=5 is already known.) If delta is not attained across A,B,
// m(delta)<=|A|+|B| since a chord has degree at most two on a circle.
// This covers the empty-ring case and delta<D-1.
//
// If a cross pair attains delta, D<=1+delta<2. Define the contact
// angles (in radians):
//   alpha=2asin(delta/2), beta=2asin(delta/(2D)),
//   gamma=acos((1+D²-delta²)/(2D)).
// Thus alpha>beta>0, gamma>=0. We prove existence of a rare distance
// in the following cases, in fact m(delta)<=n-2:
// (i) gamma>beta/2, except gamma=alpha/2;
// (ii) 0<gamma<beta/2 and no positive integers k<|A|, l<|B|
//      satisfy k*alpha-l*beta in {0, 2*gamma, -2*gamma}.
// The reduced open cases of this particular route are gamma=0,
// the two tangencies 2*gamma=alpha,beta, and near-gap resonances.
// No claim about absence of counterexamples in those cases.
//
// Work with bearings on a common real interval of width <pi. To
// see it exists, all B bearings lie in an arc of length <=pi/3:
// unwrap relative to one B site and use their mutual diameter at
// most D on a radius-D circle. Choose the first B bearing as 0;
// all A bearings are within eta=acos(1/(2D))<pi/2 of that first B,
// by the global diameter and cosine rule. All B are in [0,pi/3]
// which itself is in [-eta,eta]. Thus ordinary real differences
// are the correct smaller angles. In the regimes with gamma>0
// there are no bearing ties (the minimum separation across rings
// is gamma). All angular separations at the shortest distance
// are alpha within A, beta within B, or gamma across; these are
// also lower bounds on the respective separations.
//
// (i) Edge charging in the merged angular order. Cross contacts
// cannot skip an intermediate site, because it would lie in one
// of the two rings, nearer in angle than gamma to the opposite
// endpoint. B-B contacts cannot skip an A site because 2gamma>beta.
// Any A-A contact can skip at most one B. For this last assertion,
// gamma>=beta/2 implies alpha<2beta when delta<1. To verify it,
// put x=delta² and y=D². Cosine comparison implies
// (y+1-x)²<=4y-x. At y0=2+sqrt(4-x) the left-minus-right equals
// (1-x)(2y0+1-x)>0; the difference is increasing for y>=y0,
// so y<y0. Equivalently alpha<2beta, by applying sine to
// alpha/2=asin(delta/2) and beta=2asin(delta/(2D)), both acute
// here. Two skipped B sites would require alpha>=2gamma+beta,
// a contradiction. With one skipped B, the two consecutive
// mixed pairs cannot both be contacts, or alpha=2gamma. Charge
// the skipping edge to one of those missing consecutive contacts.
// The open intervals between consecutive A sites are disjoint,
// so these charges are distinct. The total is at most the number
// |A|+|B|-1 of adjacent slots, as claimed.
//
// (ii) Contract each within-ring shortest-edge chain to one vertex.
// These chains are paths in each ring's own bearing order (a
// contact inside one ring always joins successive sites there).
// Cross contacts are a matching since two cross-mates of the
// same endpoint would be 2gamma apart, below even beta. The
// matching preserves bearing order: if a<a' in A, with respective
// mates b,b', then b'-b >= a'-a-2gamma >0. Thus in the contracted
// bipartite multigraph, smaller-index A chains cannot link to
// strictly larger B chains than any larger-index A chain does.
// The underlying simple graph is acyclic: choose the smallest
// A-chain of a cycle and its two neighbors indexed j<j'; the
// B-chain j would also link to a later A chain, an inversion.
// Parallel edges require two matches between the same two chains.
// Differences of the matched bearings within their chains are
// k*alpha and l*beta respectively, and the two cross offsets
// are each +/-gamma, giving the excluded resonance equation.
// Therefore the quotient is a forest, and restoring the within-
// ring paths leaves a forest too, with at most |A|+|B|-1 edges.
//
// Supplement: floating-point sampling of the trigonometric
// implication; the counting and inequalities above are the proof.
import assert from "node:assert/strict";
let checked=0;
for(let i=1;i<600;i++)for(let j=1;j<i;j++){
 const delta=i/600,D=1+j/600;
 const a=2*Math.asin(delta/2),b=2*Math.asin(delta/(2*D));
 const g=Math.acos((1+D*D-delta*delta)/(2*D));
 if(g>=b/2){assert(a<2*b);checked++;}
}
console.log(checked+" angular-implication checks passed.");
