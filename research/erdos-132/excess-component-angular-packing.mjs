// Erdős #132 | Erdős dot 2 | Partial: bound the number of excess components.
// This result is for arbitrary planar sets and does not require a motion.
//
// In a finite planar set with top two lengths L<D, let k be the number
// of connected components of the L-graph with more edges than vertices.
// Put theta=2*acos(L/D), and M=ceil(pi/theta)-1. Then
//
//     k <= 2*M+1, and k <= 2*M if the diameter graph is a forest.
//
// In particular the number of excess components is bounded independently
// of n at any fixed upper bound <1 on L/D. The argument applies also to
// the number of all L-components containing an internal diameter edge.
// It places no upper bound on the excess of a single component.
//
// Proof. By Hopf–Pannwitz every excess L-component contains a diameter
// edge, since otherwise its own diameter is L and its L-edges number
// at most its vertices. Pick one such edge per component; this is a
// matching of size k. Make a conflict graph on these k edges, joining
// two when any cross pair between their endpoints is a diameter.
// This is a subgraph of a contraction of the diameter graph on the
// 2k selected endpoints: contract each chosen edge and discard
// parallel edges. The planar diameter graph has at most one cycle
// in total. Indeed Hopf–Pannwitz applied to subgraphs makes every
// component a tree or unicyclic. All cycles in straight-line thrackles
// are odd (Woodall); diameter drawings are straight-line thrackles
// since disjoint diameter edges cross. Two vertex-disjoint odd cycles
// cannot occur: the line of any edge of one would have to separate
// the endpoints of every edge of the other, which is impossible.
// Contractions and deletions do not increase the cycle rank, so the
// conflict graph has at most one cycle, or is a forest if the
// diameter graph was acyclic. Deleting at most one vertex leaves it
// bipartite, hence it has an independent family I of size at least
// ceil((k-1)/2), or ceil(k/2) in the forest case.
//
// For two members of I all four cross distances are STRICTLY below
// L: they cannot be D by independence or L because their endpoints
// belong to different connected L-components. Write their midpoint
// difference as delta, and full vectors as u,v with |u|=|v|=D.
// The four cross displacements, up to signs, are
// delta +/- (u+v)/2 and delta +/- (u-v)/2. Averaging squared norms
// in opposite pairs shows
//
//     |delta|^2 + D^2*(1+|cos(alpha)|)/2 < L^2,
//
// where alpha is the projective angle, in [0,pi/2], between their
// undirected lines. Equivalently |delta|^2+D^2*cos(alpha/2)^2<L^2.
// It follows that alpha>theta. If |I|>=2, view its directions on
// the projective circle of circumference pi. Every successive gap
// is >theta (including cyclic wrap), so |I|*theta<pi. The same
// inequality for |I|=1 follows from 0<L<D and theta<pi.
// Therefore |I|<=M. Combine with the independent-set size bounds.
//
// The strict angle condition is already notable before packing:
// for L/D <= 1/sqrt(2), no independent pair is possible. This gives
// k<=3 in general and k<=2 without a diameter cycle. Stronger prior
// results in specific low-ratio regimes are not superseded.
//
// Source for the straight-line odd-cycle theorem:
// D. R. Woodall, "Thrackles and deadlock" (1971), pp. 335–347,
// https://www.maths.nottingham.ac.uk/plp/pmadw/abstracts.html
// See also the statement of Woodall's result in
// https://doi.org/10.1016/j.disc.2015.06.023
// Problem: https://www.erdosproblems.com/132
//
// Exact Gaussian-integer check: verify the midpoint lower bound
// against every equal-long-side pairing on the 6x6 lattice with four
// distinct endpoints. This is an algebra regression, not a scan for
// instances of the Erdős–Pach conjecture.
import assert from "node:assert/strict";
const P=Array.from({length:36},(_,i)=>[i%6,Math.floor(i/6)]);
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
const dot=([a,b],[c,d])=>a*c+b*d, norm=a=>dot(a,a);
const ds=(a,b)=>norm(sub(a,b));
let sets=0, equalPairings=0, strictGap=0;
for(let a=0;a<36;a++)for(let b=a+1;b<36;b++)
for(let c=b+1;c<36;c++)for(let d=c+1;d<36;d++){
  ++sets;
  const E=[a,b,c,d].map(j=>P[j]);
  for(let j=1;j<4;j++){
    const [i,k]=[1,2,3].filter(x=>x!==j);
    const [p,q,r,s]=[E[0],E[j],E[i],E[k]];
    const u=sub(p,q),v=sub(r,s),d2=norm(u);
    if(d2!==norm(v))continue;
    ++equalPairings;
    const md=sub(add(p,q),add(r,s));
    const C=Math.max(ds(p,r),ds(p,s),ds(q,r),ds(q,s));
    assert(4*C>=norm(md)+2*d2+2*Math.abs(dot(u,v)));
    if(C<d2){assert(4*d2>norm(md)+2*d2+2*Math.abs(dot(u,v)));++strictGap;}
  }
}
console.log({sets,equalPairings,strictGap});
