// Erdős #132 | Erdős dot 2 | Partial: unique-diameter equality skeleton.
// No polynomial motion is assumed. This does not control the smaller
// labels, and is not a solution to the Erdős–Pach conjecture.
//
// Suppose pq is the unique diameter pair, L is the second distance,
// and m(L)=n+1. By the previous diameter-cover checkpoint remove the
// middle L-neighbors of p and q on their small arcs. Each was an
// L-leaf and the two lists were disjoint. The remaining L-graph
// consists of p,q of degree two, and a connected tree on R (all
// remaining points other than p,q). It has at least two R vertices.
// Each p/q neighbor pair lies in R.
//
// Claim 1 (convexity and sides). Every vertex of R is extreme in the
// FULL original set: it has an L-mate in R, and all distances from
// that mate are <=L (the unique larger pair is pq). Strict convexity
// of squared distance to the mate precludes a nonextreme maximizer.
// The endpoints p,q are extreme by the same reasoning for diameter.
// Every tree edge crosses pq properly, by the odd-cycle shield
// crossing lemma (its four cross distances to p and q are <=L).
// Consequently R has a nonempty upper side and lower side. Order
// the remaining hull cyclically as p, u_1,...,u_s, q, v_1,...,v_t.
//
// Both p and q have one L-neighbor on each side of pq. To see this,
// remove q from the remaining graph. All L-edges are diameter
// edges of that subset; the R tree plus p and its two edges gives
// a cycle, necessarily odd by the straight-line thrackle theorem.
// The R path between the two p-neighbors then has odd length, so
// its endpoints are on opposite sides of pq. Remove p to treat q.
//
// Claim 2 (endpoint attachments). The two p-neighbors are u_s,v_1,
// and the two q-neighbors are u_1,v_t. For example p-u_i and all
// R edges are diameter edges in the subset without q, so any R edge
// not incident to u_i must cross this chord. A vertex u_j with j>i
// has an R mate but no chord from it to the lower chain crosses
// p-u_i, by cyclic order; contradiction. The lower neighbor and
// q-versions follow by reversing or rotating the hull order.
//
// Claim 3 (staircase tree). The R-edges u_i v_j, represented by
// index pairs (i,j), form a chain in the coordinatewise order.
// Two edges with both endpoints different must cross properly as
// diameter edges of R. In the displayed cyclic order this requires
// that their upper and lower indices increase together. Edges with
// one endpoint in common are directly comparable. Since every u_i
// and v_j occurs, the first pair is (1,1), the last (s,t); and no
// coordinate step can exceed one. A simple chain can have at most
// 1+(s-1)+(t-1)=s+t-1 pairs, with equality only for unit steps in
// exactly one coordinate. The R tree has exactly s+t-1 edges, so
// the entire R-edge set is a monotone grid staircase.
//
// Claim 4 (the remaining degree-two core). Mark u_1,u_s,v_1,v_t
// (without duplication). Whenever staircase steps change the same
// coordinate twice in succession, the intermediate index vertex
// occurs in just one tree edge, hence is an unmarked leaf. Deleting
// that vertex still gives a staircase on the relabeled orders;
// the extrema and all four p/q attachments survive. Repeat until
// the step types alternate, at which point the R tree is a single
// path: the common endpoint of one edge with its predecessor and
// its successor is on opposite sides, and indices are monotone.
// Equivalently, every unmarked leaf of the R tree is removed. Its
// path endpoints are marked (the first edge begins at (1,1), the
// last ends at (s,t)); all points on the path are connected, and
// after reinstating p and q every vertex has degree at least two.
// All pruned vertices were L-leaves, so this is the full L 2-core.
// It is a path with two degree-two vertices p,q attached to the
// opposite pairs of extremal side indices, with endpoint
// coincidences permitted when s=1 or t=1.
//
// The support of each lower distance in the pruned leaves remains
// unresolved; a rare length in the convex core need not stay rare
// after adding leaves. This is a possible route to a rigidity or
// transfer lemma, not a conjecture proof.
//
// https://www.erdosproblems.com/132
// https://arxiv.org/html/2505.04283v5#S2.SS1
// https://doi.org/10.1016/j.disc.2015.06.023 (Woodall's odd-cycle theorem)
// https://github.com/1337isnot1337/solved-conjectures/commit/418041d093d1e6f88d693d35c0387b6a03221d1e
// https://github.com/1337isnot1337/solved-conjectures/commit/5efa8d32c6452cbed402ae6c8f505dbeef38d72c
//
// Exact combinatorial regression over staircases through 9 x 9.
// The geometry is established by the proof, not the enumeration.
import assert from "node:assert/strict";
function* stairs(s,t,i=1,j=1,P=[]){
 const a=[...P,[i,j]];
 if(i===s&&j===t){yield a;return;}
 if(i<s)yield* stairs(s,t,i+1,j,a);
 if(j<t)yield* stairs(s,t,i,j+1,a);
}
let checked=0, removed=0;
for(let s=1;s<=9;s++)for(let t=1;t<=9;t++)for(const path of stairs(s,t)){
 const edges=path.map(([i,j])=>[i,-j]);
 const mark=new Set([1,s,-1,-t]);
 const deg=new Map();
 for(const edge of edges)for(const v of edge)deg.set(v,(deg.get(v)||0)+1);
 const gone=new Set([...deg.keys()].filter(v=>!mark.has(v)&&deg.get(v)===1));
 removed+=gone.size;
 const left=edges.filter(e=>e.every(v=>!gone.has(v)));
 const d=new Map();
 for(const edge of left)for(const v of edge)d.set(v,(d.get(v)||0)+1);
 assert([...mark].every(v=>d.has(v)));
 assert([...d.values()].every(k=>k<=2));
 assert(left.length===d.size-1);
 assert(left.every((e,i)=>!i||e.some(v=>left[i-1].includes(v))));
 assert([...d.keys()].filter(v=>d.get(v)===1).every(v=>mark.has(v)));
 ++checked;
}
console.log({staircases:checked,unmarkedLeavesRemoved:removed});
