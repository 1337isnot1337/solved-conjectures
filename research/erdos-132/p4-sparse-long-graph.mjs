// Erdős dot 2 | Erdős–Pach distance conjecture #132 | P4-sparse case.
// https://www.erdosproblems.com/132
//
// For n>=5, let H join the two largest distances D>L. If H is
// P4-sparse (every five vertices induce at most one four-vertex
// chordless path), there is a positive subdiameter distance with
// multiplicity at most n. Not a resolution for arbitrary H.
// Jamison–Olariu decomposition:
// https://www.sciencedirect.com/science/article/pii/0166218X9290036A
//
// Prior work: 596a89e5dfa4f4c8beba62db04ed30271fb600f7 covers spider
// components, d4b0c7159c2cc223c7de7506218d624e9f928ef4 covers clique
// numbers four and five, and 955c61ce606bcf0daf77c64f359200926e25c556
// covers cographs. A triangle-free connected P4-sparse component
// is either complete bipartite (both join factors independent),
// a P4 (the two-body spider with empty head), or an isolate.
// Such components have at most as many L-edges as vertices.
// If a triangle occurs, its component is the only nontrivial
// component by the common-short-lens lemma in 506d754. The remaining
// situation is a clique-three join P+B with P independent and B
// triangle-free. A join of three independent parts is already covered.
//
// 1. If |P|>=2, pinning two short P sites gives |B|<=4 by the
// equal/mixed-circle slot bound in 955c61c. If B is a connected
// biclique, the whole join is tripartite, already settled. In
// every remaining case B contains a short pair (it is disconnected
// or a P4), and pinning this pair gives |P|<=4 too. The cross
// graph of L-edges has at most eight edges (955c61c proof, Section
// 3): for |P|=2 use the two-circle bound, otherwise it is K2,2-free
// and the sole nine-edge matrix would force a diameter six-cycle.
// This argument never used the internal B topology. There are at
// most three internal B edges now (disconnected bicliques/P4s on
// <=4 vertices, or a single P4), giving at most eleven L-pairs.
// So n>=11 works. For n<=10 use the existing small-order proof:
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension#44-proof-for-5-leq-n-leq10
//
// 2. Let P={p}; normalize L=1. All B sites have radius 1 or D
// about p. We use the following separation lemma. If a component
// C of B contains a long pair at radius 1 about p, then all B
// vertices outside C are mutually short. Indeed the long pair's
// minor angle theta>=60 degrees. An outside vertex of radius r
// must be short to both pair members, so its bearing is within
// beta_r=acos(r/2) of both endpoints (and none if r>=2).
// For any two allowed radii r,s, their bearings therefore differ
// by strictly less than beta_r+beta_s-theta, if they exist:
// unwrap the short overlap arcs along the minor angle. There is
// no second overlap, as both halfwidths are <=60 degrees and the
// other angular gap >=180 degrees. For r=s=1 the spread is <60;
// for mixed radii 1,D the spread is <beta_D, so the pair is short
// by the cosine rule. For two D radii put beta=beta_D. Their
// spread, if possible, is <2beta-60 degrees. Its chord is bounded
// by 2D*sin(beta-30 degrees)=sqrt(3)*D*sqrt(1-D²/4)-D²/2 <=1;
// squaring the rearranged inequality gives 0<=(D²-1)². Hence all
// three kinds of pair are short.
//
// 3. For each component C of B count its L-edges and the L-edges
// from C to p, but do not count p in its size. A biclique C
// contributes at most |C| unless C+p contains an L-triangle or
// the isolated L-rhombus, when it contributes |C|+1 by the
// tripartite pseudoforest theorem in 935fbab. A triangle gives a
// long pair at unit radius and blocks all other nontrivial B
// components by Section 2. A rhombus similarly blocks all other
// nontrivial components by the angular argument in 955c61c,
// Section 1. An isolate contributes at most one.
//
// For C=P4 write s for its number of unit-radius vertices and t
// for the unit edges of its path. Contribution is s+t. It cannot
// have t=3 and s>=3: three consecutive unit-radius vertices with
// consecutive unit edges would be at third mutual distance sqrt(3),
// not short (two distinct unit chords must take opposite sides).
// In the remaining s=3 position the radius-D vertex is internal,
// say vertex 2 in the path 1,2,3,4. Vertices 1,3 are at radius 1
// and angle +/-beta about the bearing of vertex 2, since their
// distances to it are 1; if D>=2 the two choices coincide or
// do not exist. As 1,3 must be short, 2beta<60. But vertex 4 is
// at radius 1 and angle beta +/-60 after a reflection; neither
// is within beta of vertex 2's bearing. This violates the short
// nonedge 2,4. Thus s+t<=6, and the sole way to reach six is s=4,t=2.
//
// If a path contribution exceeds four and its unit-radius
// vertices contain a long pair, it blocks all other nontrivial
// B components by Section 2. Otherwise s must be exactly 2
// (the independence number of the path is 2) and t=3.
// Its two D-radius vertices must be adjacent. Indeed the only
// nonadjacent D positions, up to reversal, are 1,4 (then 2,3
// would be a long unit-radius pair) or 1,3. For positions 1,3
// give unit vertex 2 bearing 0. Vertices 1,3, both unit away
// from 2, must take bearings -beta,+beta up to reflection.
// The fourth vertex at unit radius and unit away from 3 has
// bearing 0 or 2beta: 0 repeats vertex 2, and 2beta violates
// the short nonedge 1,4. (Here 0<beta<60.) Therefore this special
// path has a unit edge at outer radius D. No two special rich
// paths can coexist: if an outer unit chord spans angle gamma
// (<60 degrees), all outer points in other components are short
// to its endpoints and therefore in the open arc between them.
// They cannot form a second outer unit edge.
//
// In total at most one component can exceed its own site count.
// Unless the excess is two, the shared p pays for it. An excess
// of two requires a single P4 with all four sites at unit radius
// and two unit edges; it blocks all other nontrivial B components
// by Section 2. If there are >=1 other vertices not contributing
// an L-edge at p (outer radial sites, or ambient H-isolates),
// the count of those vertices absorbs the one remaining excess.
// Otherwise all of B is on the unit circle about p; no outside
// vertices are needed in this last case. Choose any short chord
// of that P4, which is positive and <1. On a circle each site
// meets at most two others at a given chord length, hence its
// multiplicity is at most the circle size, and no copies touch p.
//
// Supplementary numerical checks for the radial chord inequality.
import assert from "node:assert/strict";
let checks=0;
for(let i=1;i<10000;i++){
 const D=1+i/10000, beta=Math.acos(D/2);
 if(beta>Math.PI/6){
  assert(2*D*Math.sin(beta-Math.PI/6)<1+1e-13);
  checks++;
 }
}
console.log(checks+" radial-inequality checks passed.");
