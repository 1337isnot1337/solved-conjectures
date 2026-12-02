// Erdős #132 | Erdős dot 2 | Partial: the eight-cycle obstruction.
// Shared-profile cubic setting of cubic-shared-profile-mixed-cycles.mjs:
// in the component, each edge of the second-largest length L changes
// one complex factor coordinate, and all pairs whose differences
// use two or more coordinates are strictly shorter than L. This is
// known for a nongeodesic squarefree profile shared by L and diameter D.
//
// Midpoint lemma. Consider two identical oriented L-edges of color i,
// with increment u, in different transverse states (the tuple of
// coordinates other than i). Evaluation on the one factor line is
// injective, so equal oriented evaluated vectors imply equal increments.
// If the starting i-coordinates differ by neither +u_i nor -u_i,
// both crossed displacements are mixed. Their average evaluates to u,
// but their lengths are both strictly less than L, a contradiction.
// For a backtrack in the i-projection
// the oppositely traversed edges, after reorientation, have identical
// starting i-coordinate. Thus any simple mixed cycle's projection
// onto one color, after deleting all other steps, has no backtrack.
// If the two transverse states differed the midpoint lemma would
// contradict; if equal the cycle would repeat the vertex preceding
// the first step upon finishing the second.
//
// More generally, for any color i the complementary projection drops
// only steps of color i. This projected cycle has no backtrack: a
// consecutive opposite pair in the reduced word must involve the
// same retained color j (the coordinate axes are independent), and
// the intervening full-cycle steps have color i. The oppositely
// traversed steps have identical starting j-coordinate after
// reorientation, so the same midpoint argument prohibits distinct
// transverse states, and equal states repeat a vertex.
//
// Theorem. If a color occurs four times on a mixed simple cycle,
// the complementary projection (with its steps omitted) cannot be a
// simple cycle. In particular there must be at least six other steps,
// since a nonbacktracking closed walk of length <=5 with nonzero
// steps and without repeated endpoint except closure is simple:
// if it has a repeated vertex, the two shorter closed pieces have
// lengths >=2, one <=2, and that piece has a backtrack.
//
// Proof. The four equal-length i-increments sum to zero and pair into
// opposites: given a nonzero sum of two unit vectors, the unordered
// pair is unique by intersection of circles; if their sum is zero
// the pairs are already opposite. No adjacent opposites in the
// cyclical i-subsequence by the backtrack observation. Hence the
// subsequence is u,v,-u,-v with u and v noncollinear (collinearity of
// equal-length increments would force a cyclic adjacent opposite).
// In each opposite pair after reorientation, the i-coordinate offset
// between starting points is +/-v_i for u and +/-u_i for v, neither
// equal to either sign of the respective increment. Thus by the
// qualified midpoint lemma, the two occurrences of each opposite
// pair must have equal transverse state.
//
// If the complementary projection were a simple cycle, each of its
// state labels would occupy a single consecutive block in the
// circular sequence of visits, where omitted i-steps are allowed
// within the block. The u occurrences alternate with the v
// occurrences in their subsequence. Two different state blocks
// cannot each contain one such interlaced pair. Thus all four
// i-steps occur at one transverse state, and form a consecutive
// closed run in the full cycle (cyclically), repeating a vertex in
// a proper portion of a mixed simple cycle. Contradiction.
//
// Combining with the previous checkpoint (no color twice; a color
// occurring three times needs at least two intervening edges in
// each of its three gaps), ALL mixed cycles of length <=8 are
// excluded. Of length 9 only (3,6) and (3,3,3) color-count patterns
// remain, and their three gaps about each thrice-used color must
// all contain exactly two other edges. This is not an exclusion of
// all cycles or a resolution of #132.
//
// Source: https://www.erdosproblems.com/132
// Previous checkpoint: https://github.com/1337isnot1337/solved-conjectures/commit/38f05bcfcc63a181ddb2929eea42b0fc26033714
//
// Exact independent word certificate for the (4,4) case:
// use binary bit pairs to track both projected parallelograms.
// Each word either repeats a vertex or exhibits two mixed
// displacements summing to twice one of the four formal unit steps.
import assert from "node:assert/strict";
let words=0, repeat=0, midpoint=0;
for(let mask=0;mask<256;mask++){
  if(!(mask&1)||mask.toString(2).replaceAll("0","").length!==4)continue;
  ++words;
  const seen=[0,0],P=[[0,0,0,0]];
  for(let k=0;k<7;k++){
    const color=(mask>>k)&1, j=seen[color]++, v=P[k].slice();
    v[2*color+j%2]+=j<2?1:-1; P.push(v);
  }
  if(new Set(P.map(String)).size<8){++repeat;continue;}
  const ds=[];
  for(const p of P) for(const q of P){
    const d=p.map((x,i)=>x-q[i]);
    if(d.slice(0,2).some(Boolean)&&d.slice(2).some(Boolean))ds.push(d);
  }
  assert(ds.some(d=>ds.some(e=>{
    const v=d.map((x,i)=>x+e[i]).filter(Boolean);
    return v.length===1&&Math.abs(v[0])===2;
  })));
  ++midpoint;
}
assert(words===35 && repeat+midpoint===words);
console.log({words,repeatedVertex:repeat,exactMidpointWitness:midpoint});
