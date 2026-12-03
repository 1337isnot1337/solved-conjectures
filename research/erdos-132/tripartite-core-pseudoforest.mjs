// Erdős dot 2 | Erdős Problem #132 | partial theorem, not full conjecture.
// https://www.erdosproblems.com/132
//
// Suppose the entire runner-up-distance graph is supported on a core
// whose vertices partition into at most three classes, with
// within-class distances <L and cross-class distances in {L,D},
// where L<D are the global second-largest and largest distances.
// Then m(L)<=size of core, hence #132 holds under this hypothesis.
// There is no ratio restriction. Outside points may be arbitrary
// provided they participate in no runner-up edges. More generally, it
// suffices that each L-component separately admits such a partition:
// apply the same argument per component with the global labels L,D
// and sum the edge bounds. Components may have different partitions.
//
// Prior lemmas: in c5a412f7c8856276e013dbd317cfed4784566e29 (§§1,2,4)
// the L-graph is straight-line plane, its triangles are vertex-disjoint,
// and if a 4-cycle cannot extend to a fifth core site then there is no
// 5-cycle. The requisite 4-cycle isolation without any distance-gap
// condition is proved in 8bae3c2d12d31a0cede3454753148015d64b0075.
// If a 4-cycle exists, the four-point core has exactly four L-edges.
// Assume henceforth that there are no 4- or 5-cycles.
//
// Diameter crossing rule. Each D-edge endpoint is extreme, since the
// tangent to the closed D-disk about its mate uniquely supports that
// point. Four distinct endpoints are in convex position. If two
// disjoint D-edges do not cross, they are opposite sides of their
// convex quadrilateral; the sum of the diagonal lengths is strictly
// larger (use the intersection and two strict triangle inequalities).
// This contradicts the global diameter D.
//
// For a simple polygon, the subsequence of its vertices that are
// extreme in its convex hull appears in boundary order (up to reversal).
// One proof: if the two cyclic orders differ up to reversal, there
// exist four extreme vertices with two disjoint subpaths of the
// polygon joining alternating pairs on the hull boundary. Such paths
// cannot be disjoint in the hull disk by the Jordan curve theorem.
// Boundary contacts can be pushed slightly inward while preserving
// disjointness and endpoints before applying the disk-crossing rule.
// Consequently, on any simple L-cycle, two disjoint D-chords must
// alternate in the CYCLE order. All endpoints of such chords are
// extreme even in the convex hull of the cycle, by the same tangent.
//
// Assume there is a nontriangular cycle, and choose a shortest one.
// It has length >=6 and is induced: a chord would split it into two
// shorter cycles, each necessarily a triangle, giving length 4.
// In its proper three-color word, every nonconsecutive cross-color
// pair is therefore D. The exact six-letter enumeration below shows:
// (i) On six consecutive vertices with nonadjacent ends, there is NO
// color word for which all disjoint D-chords alternate. Thus no cycle
// of length >=7 has these properties.
// (ii) If the six vertices form the full cycle, the only survivors,
// up to color names, rotation and reversal, are ABABAB and CABABA.
// Fixing the initial two symbols to 0 and 1 leaves just 16 path
// words, of which 11 also satisfy the cycle closing inequality.
// The survivors in (ii), with that normalization, are 010101,
// 010102, 010121, 010201, 010202, 012101, and 012121.
//
// ABABAB is impossible: its three opposite diagonals are D and its
// other six chords are short, so its bipartite L-graph would contain
// a cycle. Here is a proof of bipartite acyclicity. For any
// two short classes A,B with all cross lengths >=L, their convex
// hulls are disjoint: otherwise choose convex weights in both with
// the same barycenter, and sample X,Y independently with those weights.
// E|X-Y|² = Var(X)+Var(Y)<L², since each variance is half the
// expected squared distance of two IID points in one class.
// But every cross squared distance is >=L², contradiction.
// Strictly separate classes by a line, making A left of B.
// In an alternating L-cycle let u in A have the smallest ordinate
// among A of that cycle (use generic rotation preserving separation).
// Write its two cycle neighbors as b_low,b_high in increasing
// ordinate. Let u' be the other cycle neighbor of b_low. For an
// A-point p, the right boundary of its L-disk is
// F_p(y)=p_x+sqrt(L²-(y-p_y)²). B must lie on or right of any defined
// F_p(y), since all cross distances are >=L and all B are right of p.
// Both arcs are defined between the two b ordinates: F_u touches
// both, and F_u' touches b_low and has higher upper domain endpoint.
// At b_low the arcs tie. Since u'_y>u_y, F_u' has strictly larger
// derivative on the open interval, placing it to the right at b_high.
// This contradicts the contact with u at b_high.
//
// For CABABA with indices 0..5, the three chords 02,03,04 are D.
// Hence 2,3,4 lie on a radius-D circle about 0, and the chords 23
// and 34 have length L. Put alpha=2asin(L/(2D))<pi/3. The two points
// 2,4 are distinct, so they are the two opposite angular choices
// from 3; their mutual chord is 2D*sin(alpha)=2L*cos(alpha/2)>L.
// They share class B, contradiction.
//
// Finally there cannot be two L-triangles, even in different
// components. Label them ABC and A'B'C' with colors matched. For each
// vertex of either triangle, at least one distance to the two other
// colors in the opposite triangle must be D: the two unit circle
// intersections are the vertex of its own color in that opposite
// triangle, already used, and its equilateral reflection at distance
// sqrt(3)*L, which violates the short same-color distance. Thus all
// six vertices are endpoints of D-edges and are extreme. In their
// cyclic hull order the triangles form two consecutive blocks:
// otherwise two vertices from each alternate and their triangle
// edges cross, contradicting planarity. Relabel so that the first
// block is B,A,C. The chord BC separates A from A'.
// Scale L=1 and put B,C=(±1/2,0), A=(0,sqrt(3)/2). If p=A' is on
// the opposite side (y<=0) and |p-A|<1, expansion gives
// |p|²<1/4+sqrt(3)*y<=1/4. Hence |p-B|, |p-C|<1 by triangle
// inequality, impossible for distinct colors.
//
// The core L-graph is therefore a forest plus at most one cycle,
// an equilateral triangle (apart from the isolated four-point
// exception). It has at most c edges as claimed.
//
// Exact finite certificate for the six-letter word enumeration:
import assert from "node:assert/strict";
function possible(w, closed){
 const E=[];
 for(let i=0;i<6;i++)for(let j=i+2;j<6;j++){
  if(!(closed&&i===0&&j===5)&&w[i]!==w[j]) E.push([i,j]);
 }
 for(const [a,b] of E)for(const [c,d] of E){
  if(new Set([a,b,c,d]).size===4){
   if((a<c&&c<b)===(a<d&&d<b)) return false;
  }
 }
 return true;
}
const words=[];
function extend(w){
 if(w.length===6){words.push(w);return;}
 for(let i=0;i<3;i++)if(i!==w.at(-1))extend([...w,i]);
}
extend([0,1]);
assert(words.length===16);
assert(words.filter(w=>!w.slice(-1).includes(0)).length===11);
assert(words.filter(w=>possible(w,false)).length===0);
const allowed=words.filter(w=>w.at(-1)!==0&&possible(w,true)).map(w=>w.join(""));
assert(allowed.join(",")==="010101,010102,010121,010201,010202,012101,012121");
function orbit(seed) {
 const O=new Set();
 for(const p of ["012","021","102","120","201","210"]){
  for(const S of [seed,[...seed].reverse().join("")]){
   for(let i=0;i<6;i++)O.add([...S.slice(i)+S.slice(0,i)].map(x=>p[Number(x)]).join(""));
  }
 }
 return O;
}
const o1=orbit("010101"),o2=orbit("201010");
assert(allowed.every(w=>o1.has(w)||o2.has(w)));
console.log("16 path words, 11 cycle words, and 7 survivor identifications verified.");
