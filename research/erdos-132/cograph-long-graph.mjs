// Erdős dot 2 | Erdős–Pach distance conjecture #132 | cograph case.
// https://www.erdosproblems.com/132 ; original Conjecture 4:
// https://doi.org/10.1016/0166-218X(94)00046-G .
//
// For n>=5 planar points let H join distances D and L, its largest
// and second-largest distances. If H is a cograph (equivalently it
// has no induced four-vertex path), the set has a subdiameter
// distance with multiplicity at most n. No ratio restriction.
// Thus any counterexample must have an induced P4 in H, and also
// in its complement (the short graph), since P4 is self-complementary.
// This is a partial theorem, not a resolution of #132.
//
// By the cograph join decomposition, a triangle-free connected
// component is complete bipartite or a singleton, covered by
// 941f581af968562aad75c36892d09576468f75b4. If H has a triangle,
// every point outside its component is short to all three vertices,
// hence the outside sites are mutually short (two-half lens lemma in
// 506d7543c525b0da35e2b51ac711d3b0998abd47). Thus all other components
// are isolated. No clique of size six occurs, by the planar two-
// distance set bound (Erdős–Fishburn, Maximum planar sets that
// determine k distances, Theorem 1). Components of clique number
// four and five are covered by 506d754 and dc8a7c96332ef95f6c124024c9a4c2c889c6e09e.
//
// It remains to handle a connected component of clique number three.
// In the join decomposition either three independent factors give
// a complete tripartite component, already covered, or two factors
// have clique numbers one and two. Write them P and B, respectively.
// P is a short clique and H[B] is a union of bicliques and isolates.
// If B is connected then this is again complete tripartite.
//
// 1. When P={p}, consider each component C of H[B] together with p.
// The previous tripartite theorem 935fbab25612b0326395fdb51e8c076701026f7a
// gives an L-forest unless the induced L-graph contains a triangle,
// or is the four-vertex rhombus. Forests contribute at most |C|
// edges apiece; the others contribute at most |C|+1. A triangle
// necessarily contains p. If it uses two neighbors of bearings
// 0 and 60 degrees on the unit circle about p (normalize L=1),
// each L-neighbor of p from a different C must be short to both
// and hence has bearing in (0,60). No two such neighbors can have
// distance 1, so a second component cannot contribute a triangle.
//
// A rhombus contains p, whose opposite vertex q lies in B in a
// different class from p. Its other opposite pair u,v lies in one
// class of C; their separation s is short. The long diagonal is
// D=2cos(alpha) where alpha=asin(s/2)<30 degrees, and from p
// the directions of q,u,v are respectively 0,+alpha,-alpha.
// Any B vertex from another component must be short to q,u,v. If
// its radius about p is D, the cosine rule requires its bearing to
// be strictly within alpha of both +alpha and -alpha, impossible.
// With radius 1, being short to q puts its bearing in (-alpha,alpha).
// Hence all B vertices from other components are mutually short,
// so no other component contributes a cycle. There is at most
// one excess edge, and the shared vertex p pays for it.
//
// 2. If |P|>=2 and B is disconnected, both sides have <=4 points.
// The key metric lemma: in a set of diameter D, the common long
// neighbors of any pair at separation 0<s<L number at most four.
// Normalize L=1 and place the pins at (±s/2,0). Equal-radius slots
// lie at (0,±a),(0,±b) with a=sqrt(1-s²/4) and b=sqrt(D²-s²/4).
// At most two survive, since 2b>D and a+b>D (a>sqrt(3)/2,
// D-b=s²/(4(D+b))<1/4). Mixed-radius slots have (x,y)=(±m,±h)
// for some m>0,h>=0, with m²+h²=(1+D²)/2-s²/4 by averaging
// the squared distances to the pins. Opposite slots are farther
// apart than D, so at most two survive there too (including tangency).
// Apply this first to two P pins for B, then to two B vertices in
// distinct H[B] components for P.
//
// 3. Bound the total runner-up count by ten in this finite core,
// without having to classify its actual short distances. Write k=|P|,
// b=|B|. There are at most two long edges internal to B, since a
// disconnected union of bicliques on at most four vertices has
// at most two edges. If k=2, at most two B vertices see both P
// pins by L (two circle intersections). The cross count is <=b+2.
//
// If k>=3 the bipartite L-graph is K2,2-free. Two B sites both
// at L from the same two P pins would be the opposite equal-radius
// slots and have mutual distance >sqrt(3)*L, thus must be long.
// Then P and those two B sites form a tripartite core containing
// the L-rhombus. The four-cycle isolation lemma (8bae3c2d12d31a0cede3454753148015d64b0075)
// prohibits this core from containing the third P site.
//
// Number the B degrees into P as d_i. The K2,2-free condition
// gives sum binomial(d_i,2) <= binomial(k,2). This forbids nine
// cross L-edges except when k=b=4 with B degrees (3,2,2,2).
// In that exceptional matrix, the degree-three B site uses three
// P sites; each degree-two B site must use the fourth P site plus
// a different one of those three (any repeated pair gives K2,2).
// The six remaining cross edges running between those three P
// sites and the three degree-two B sites all have length D, forming
// a D-hexagon. This is impossible: planar diameter graphs have no
// even cycle (Hopf–Pannwitz; see Pach, Two and a Half Billion Years
// of Distance Research, https://math.nyu.edu/~pach/publications/erdosgeombinatorics031313.pdf).
// Consequently there are at most eight cross L-edges and two
// internal; all vertices outside this triangle component are isolates.
//
// For ambient n>=10, the runner-up itself therefore suffices. At
// n<10 use the existing small-order theorem, independently
// documented in Section 4.4 of the following proof (based on exact
// planar 2-, 3-, 4-distance extremal classifications):
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
// This external small-order lemma is a dependency, not new work.
//
// Exact check of the cross degree-count reduction. A bit-mask counts
// the L-edges in the at most 4x4 cross matrix.
import assert from "node:assert/strict";
let mats=0, eligible=0, heavy=0, max=0;
const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
for(let k=3;k<=4;k++)for(let b=3;b<=4;b++){
 for(let m=0;m<1<<(k*b);m++){
  mats++;
  const rows=Array.from({length:b},(_,i)=>(m>>(i*k))&((1<<k)-1));
  if(rows.some((r,i)=>rows.slice(0,i).some(s=>pop(r&s)>1)))continue;
  eligible++;
  if(pop(m)>8){
   heavy++;
   assert(k===4&&b===4&&pop(m)===9);
   assert(rows.map(pop).sort().join(",")==="2,2,2,3");
   const long=rows.find(r=>pop(r)===3), sub=rows.filter(r=>r!==long);
   const D=sub.map(r=>(~r)&long);
   assert(D.every(r=>pop(r)===2));
   assert(new Set(D).size===3); // D submatrix is a six-cycle.
  }else max=Math.max(max,pop(m));
 }
}
assert(max===8&&heavy===96);
console.log(JSON.stringify({mats,eligible,heavy,max}));
