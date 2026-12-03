// Erdős dot 2 | #132 | partial theorem for spider components.
// https://www.erdosproblems.com/132
//
// Let H join the pairs at its two largest distances L<D. The #132
// cograph result (955c61ce606bcf0daf77c64f359200926e25c556) remains
// true if any of its components instead is a thin or thick spider.
// This includes the connected and co-connected branch of the
// P4-sparse graph decomposition, not all P4-sparse graphs. Reference
// for that branch: Jamison–Olariu, A tree representation for P4-sparse
// graphs, https://www.sciencedirect.com/science/article/pii/0166218X9290036A .
//
// Definition: a spider is a partition into body K (clique), feet S
// (independent), and head R, with |K|=|S|=k>=2, each head vertex long
// to all K and short to all S. In a thin spider S–K is a matching;
// in a thick spider it is the complement of a matching. A k=2
// thick spider is thin after reindexing. No restriction on H[R]
// assumed. k<=5 by the planar two-distance bound.
//
// A component containing a triangle is the only nontrivial component
// of H: all outside sites are in the common short neighborhood of
// that triangle, a short clique (506d754). All triangle-free spider
// components are k=2 with empty heads, so are P4s with at most 3
// L-edges on 4 vertices. Together with bipartite cograph components
// these cause no excess. It therefore suffices below to bound m(L)
// of a spider with a triangle by 11: if n>=11 that distance works,
// and n<=10 is the existing small-order theorem (Section 4.4):
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension .
//
// For k>=3, all head sites are mutually long: if two were short,
// three K pins and the two head sites would violate the three-pin
// short-extension obstruction (941f581af968562aad75c36892d09576468f75b4).
// Thus K+R is a clique of size between k and five. Its L-count is
// at most five (the pentagon case has exactly five). In a thin
// spider the feet add at most k<=5, giving m(L)<=10. Thick spiders
// with k>=4 are impossible: a foot and its short K mate, with
// three other K pins, violate the same short-extension obstruction.
// In the remaining k=3 thick case, feet add <=6, giving m(L)<=11.
//
// For k=2 treat the feet as thin; they add at most two L-edges.
// If H[R] is independent, K+R is complete tripartite, and the sharp
// bound there (935fbab25612b0326395fdb51e8c076701026f7a) pays for
// one more edge per foot. For the other cases, H[R] has no induced
// P3, since an edge of the P3 and the two K pins form a K4 and
// the third P3 site would be short to just one of those anchors.
// A graph without induced P3 is a disjoint union of cliques (any
// shortest path from a vertex to a nonneighbor would begin with
// a P3). These cliques have size at most three.
//
// If a clique of R has size three, it and K form a regular
// pentagon. All other head sites are long only to the K pins and
// short to the other three pentagon anchors. The pentagon slot
// lemma (dc8a7c96332ef95f6c124024c9a4c2c889c6e09e) gives at most
// one such site; it adds at most two L-edges. Thus m(L)<=5+2+2=9.
// Otherwise H[R] is a matching and isolates with at least one
// edge. The K+R core is a balanced join and has <=6 points and
// m(L)<=size+1 by 26528897925019c78b6e2c5a329b78eb1ffb4aed (see
// the max and heavy counts in that pinned certificate). The two
// feet raise the L-count to at most 6+1+2=9. This proves the case.
//
// Additional reduction for future P4-sparse joins: if a component
// of clique number five splits as the join of a clique-three
// graph and a clique-two graph, neither factor need be a cograph
// for the preceding pentagon case. Choose a K5 across the join.
// In the clique-two factor, any further vertex sees three K5 pins,
// forbidden unless it sees all five, which would give a K6.
// In the clique-three factor, an additional vertex sees two K5
// pins on the other side, hence can see none of its own triangle
// pins by K5 rigidity (dc8a7c9). The pentagon slot lemma then
// gives at most one extra point. Thus the component is the same
// pentagon-plus-optional-point instance without a cograph hypothesis.
//
// Recheck the combinatorial bounds used after the metric reductions.
import assert from "node:assert/strict";
const rows=[];
for(let k=3;k<=5;k++)for(let c=k;c<=5;c++){
 const inner=Math.min(5,c*(c-1)/2);
 const thin=inner+k, thick=k===3?inner+k*(k-1):null;
 assert(thin<=10);
 assert(thick===null||thick<=11);
 rows.push([k,c,thin,thick]);
}
assert(5+2+2===9&&6+1+2===9);
console.log(JSON.stringify(rows));
