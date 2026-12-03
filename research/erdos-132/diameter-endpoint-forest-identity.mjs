// Erdős #132 | Erdős dot 2 | Partial: arbitrary diameter graphs.
// Divide by the diameter endpoints, rather than a vertex cover.
// Exact conjecture: https://www.erdosproblems.com/132
// Erdős–Fishburn 1995 Conjecture 4: https://doi.org/10.1016/0166-218X(94)00046-G
// Vesztergombi convex runner-up bound, quoted in the primary proof:
// https://arxiv.org/html/2505.04283v5#S2.SS2
// Builds on the arc and crossing lemmas in commits 418041d and
// 74d53a1. This is not a resolution of #132.
//
// Let F be the f endpoints of all diametral pairs, Y=X minus F,
// D the diameter, L the runner-up distance. For each p in F list
// its L-neighbors in Y on their radius-L arc, counting at most
// two as extremes (one when there is only one). Let M be the
// union of the middle neighbors, and Y0=Y minus M. Let e be the
// total number of extreme reports over F, c the number of
// components of the L-graph on Y0 including isolates, and
// eF the number of L-pairs entirely inside F. Then
//
//                   m(L)=n-f-c+e+eF.
//
// In particular m(L)<=n-c+f+eF<=n-c+floor(7f/3).
// Here c includes every nonendpoint global L-isolate, and the
// stronger exact identity is useful when arcs or endpoint pairs
// are absent. This gives a linear upper bound in f without any
// restrictions on the diameter graph or one of its vertex covers.
//
// Arc proof. All points of Y are at distance <=L from every
// point of X. Two L-neighbors of p in Y are therefore at angular
// separation <=pi/3, and the whole set fits in an arc that short
// by unwrapping relative to one of them. An interior neighbor
// b with extremes a,c has NO further L-neighbor anywhere in X:
// the arc lemma (418041d) applies to every prospective neighbor
// x distinct from p since x-to-a and x-to-c are <=L. Thus the
// sets of middles for distinct p are disjoint, and each member
// contributes exactly one L-edge, to its own center.
//
// Forest proof. Fix a diameter segment uv. For each L-edge xy
// entirely in Y, all four distances from {x,y} to {u,v} are <=L.
// The four tangent disks imply each endpoint is a strict hull
// vertex of the quadrilateral; if uv and xy do not cross, their
// sum D+L is strictly below the sum of the mixed diagonals <=2L.
// Thus all such L-edges cross uv. The L-graph on Y0 is bipartite
// by the two open half planes of the line uv, with vertices on
// the line isolated. Where it has an edge it is a subgraph of
// a planar diameter graph: all distances in Y are <=L. Such
// graphs have no even cycles (planar straight-line diameter
// thrackle theorem). Thus on Y0 there are |Y0|-c L-edges.
// Adding the |M| leaf edges, e extreme reports and eF yields the
// identity. F is strictly convex (diameter tangents expose its
// vertices), so eF<=4f/3 by Vesztergombi if eF>0, since D and L
// are then its two largest distances; eF=0 also satisfies it.
//
// Simultaneous crossing further confines each nontrivial component
// to ONE antipodal pair of open arrangement cells of ALL diameter
// lines: encode its vertices by vectors of half-plane signs, and
// each edge sends a vector to its signwise negative. No vertex
// on any diameter line can have an L-edge within Y0. Every pair
// of antipodal cells containing a nontrivial component therefore
// costs at least one of the c component slots. Thus a putative
// counterexample satisfies c<=e+eF-f-1, and has a strictly
// convex L-incident nonendpoint core of at least n-f-c points
// (all L-incidents are disk-tangent exposed in Y). This gives a
// finite reduction but does not force cocircularity or rank rigidity.
//
// Exact bookkeeping checks with dimensionless graph counts, not
// a search for geometric configurations.
import assert from "node:assert/strict";
let checks=0;
for(let f=2;f<=20;++f)for(let y=0;y<=30;++y)
for(let mid=0;mid<=y;++mid)for(let c=(mid===y?0:1);c<=y-mid;++c)
for(let e=0;e<=2*f;++e){
  const eF=Math.floor(4*f/3);
  const m=y-mid-c+mid+e+eF;
  assert(m===f+y-f-c+e+eF);
  assert(m<=f+y-c+Math.floor(7*f/3));++checks;
}
console.log({checks});
