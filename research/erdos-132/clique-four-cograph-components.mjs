// Erdős dot 2 | #132 | partial theorem: clique-four cograph components.
// https://www.erdosproblems.com/132
//
// Let H contain the edges of the largest and second-largest distances,
// D>L. If every connected component of H is complete multipartite,
// a balanced join as in 26528897925019c78b6e2c5a329b78eb1ffb4aed,
// or a cograph of clique number four, #132 holds. There is no ratio
// restriction. A cograph is a graph with no induced four-vertex path.
// We use its standard decomposition: every nontrivial connected
// cograph is a complete join of the induced graphs on the components
// of its complement; those factors are again cographs.
//
// 1. A triangle's common short neighborhood is itself a short clique.
// Normalize L=1. If two sites at distance s>=1 were both short to
// all three triangle vertices, their unit lens would contain three
// mutually long sites. Put the sites at (±s/2,0). The open lens is
// inside the open lens for s=1, since its inequality is
// y²+(|x|+s/2)²<1. Split this larger lens along y=0. Each half has
// strict diameter <1 pairwise: for two points in the upper half,
// let u have larger ordinate; vertical difference is <=u_y and
// horizontal difference is <|u_x|+1/2. The lower half is analogous.
// Hence each half contains at most one of the three triangle vertices,
// a contradiction.
//
// 2. Reduce the unbalanced join to a balanced core with pendant sites.
// In a connected clique-four cograph, the sum of join-factor clique
// numbers is four. If all factors have clique number <=2, regroup
// into two sides of clique number 2, already settled. Otherwise we
// have factors of clique numbers 3 and 1. The latter contains just
// one site p: pick a clique of three in the former and a representative
// of the latter. A second in the latter would be short to exactly
// one K4 anchor and long to the other three, excluded by the exact
// three-pin certificate in 941f581af968562aad75c36892d09576468f75b4.
//
// In H-p, take the component B containing a triangle. Everything
// else is short to those triangle vertices, so step 1 implies those
// remaining sites have no long edges amongst themselves. Each
// becomes a pendant site at p. Decompose the connected cograph B
// as a join. Its factor clique numbers are either 1+1+1 or 2+1.
// Every clique-one factor is a singleton by the same K4 obstruction,
// choosing p and three representatives of a maximum clique in B.
// Hence {p}+B is balanced: in the 2+1 case put p with the singleton;
// in the 1+1+1 case use a 2+2 split of the four-clique.
//
// 3. Apply the balanced certificate. The core has m(L)<=core size
// unless it is a unit square with one extra point and six L-pairs,
// or the four-point double equilateral triangle with five L-pairs.
// Each pendant adds at most one L-pair. If an exceptional component
// has any vertex outside it in the full set, there are NO L-pairs
// off that component: such vertices are short to all its anchors,
// hence near the square center or the double triangle's diameter
// midpoint, within the open radius-1/2 disk (balanced certificate).
// Thus the excess of one is absorbed by the ambient vertex count.
// This applies also to an exceptional balanced or multipartite
// component without any pendants. Only a single connected exceptional
// component with no outside points needs a separate short distance.
//
// 4. Unit-square exception with pendant sites. The four anchors form
// a unit square; the extra core point has unit distances to both
// opposite-side anchors. Those two anchors are adjacent on the
// square: if diagonal, their two unit circle intersections already
// are the other two square corners. Since p must be universal in
// the core, it is one of the two anchors with a unit edge to the
// extra point. Put p=(0,0), q=(1,0), a=(0,1), b=(1,1). The extra
// point e=(1/2,sqrt(3)/2) is the unit intersection about p,q short to
// a,b (the reflected candidate is not short).
//
// A pendant site is short to q,a. If its p-distance is sqrt(2),
// the two short inequalities force x>1,y>1, impossible. Thus it has
// unit radius and bearing theta strictly between 30 and 60 degrees.
// Set delta0=2sin(15 degrees)=sqrt(2-sqrt(3)), the two short lengths
// e-a and e-b. Pendant distances to q,a are strictly >delta0;
// pendant-p is 1. Two distinct pendants differ by a bearing <30
// degrees and hence their mutual distance is <delta0. If there are
// m>=2 pendants, choose delta to be any distance between two of
// them. Among pendants a fixed chord length at most delta0 occurs
// at most m-1 times (each bearing has at most one later bearing at
// that fixed difference). There are at most 2 contacts per pin b,e
// at delta, by two-circle intersection, and no other copies. Thus
// m(delta)<=m+3<n. With zero or one pendant use delta0; it appears
// twice in the core, plus at most two copies with the pendant.
//
// 5. Double-triangle exception. D=sqrt(3). If p is a short-diagonal
// endpoint (the shared unit edge), pendants would be short to
// both diameter endpoints, hence inside the radius-1/2 disk about
// their midpoint. Then they would also be short to p, impossible
// since p is on its boundary. Otherwise put p=(-sqrt(3)/2,0),
// q=(sqrt(3)/2,0), a=(0,1/2), b=(0,-1/2). From p the directions
// to a,b are +/-30 degrees and their radii are both 1. A pendant
// short to both a,b cannot have radius sqrt(3): its angle to each
// direction would be strictly less than 30 degrees by the cosine
// rule. Thus its radius is 1 and its bearing lies strictly between
// -30 and +30 degrees. Pick any pendant and take its distance delta
// to the closer of a,b, so 0<delta<=delta0<sqrt(3)-1. No copies
// occur in the core, to q, or to p. The distances from a and b to
// pendants are individually strictly monotone in bearing, giving
// at most two such copies total; pendant-pendant copies are at most
// m-1 as before. Thus m(delta)<=m+1. If there are no pendants, a
// four-point component cannot be the entire ambient n>=5 set;
// the outside-vertex argument handles it.
//
// This result does NOT cover clique-three cographs with a
// 2+1 top join, or arbitrary non-cograph configurations.
//
// Supplementary checks of the exceptional formulas (proof above).
import assert from "node:assert/strict";
const rad=d=>d*Math.PI/180;
const chord=d=>2*Math.sin(rad(d)/2);
const delta0=Math.sqrt(2-Math.sqrt(3));
assert(Math.abs(chord(30)-delta0)<1e-14);
assert(delta0<Math.sqrt(3)-1);
let checks=2;
for(let i=1;i<1200;i++){
 const a=30+30*i/1200, b=-30+60*i/1200;
 assert(chord(a)>delta0&&chord(90-a)>delta0);
 assert(Math.min(chord(30+b),chord(30-b))<=delta0+1e-14);
 assert(Math.hypot(Math.cos(rad(b))-Math.sqrt(3),Math.sin(rad(b)))>=Math.sqrt(3)-1-1e-14);
 checks+=4;
}
console.log(checks+" exceptional-geometry checks passed.");
