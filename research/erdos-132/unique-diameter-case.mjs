// Erdős #132 | Erdős dot 2 | Partial theorem: UNIQUE DIAMETER.
// Every planar set X of n>=5 distinct points whose diameter is
// achieved by exactly one pair satisfies the Erdős–Pach conjecture.
// More generally the argument below proves the convexity-after-
// deleting-both-poles criterion directly. This does not settle #132
// for multiple diametral pairs. The rare label need not be third.
//
// Original conjecture: Erdős–Fishburn (1995), Conjecture 4, p.146,
// https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Convex distance classification: Altman and Fishburn, as stated
// in Clemen–Dumitrescu–Liu, Theorem 1.2 proof, Section 2.1:
// https://arxiv.org/html/2505.04283v5#S2.SS1
// Small orders <=10: Erdős Problems specialist research, §4.4:
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
// That note also treats an interior point and a cocircular hull,
// and treats two interior points of a cocircular hull in §5.3.
// Here the two added points are the OUTSIDE poles of a unique
// diameter. The convexity conclusion follows from the repository's
// earlier unique-diameter structure:
// https://github.com/1337isnot1337/solved-conjectures/commit/418041d093d1e6f88d693d35c0387b6a03221d1e
//
// Proof. Let pq be the unique diameter D, and L the runner-up.
// By the cited earlier checkpoint m(L)<=n+1. If m(L)<=n we are
// done, so consider equality. The earlier equality skeleton says
// that after removing the middle L-neighbors of p and of q, the
// nonpoles form a connected L-tree R and each pole has exactly two
// L-mates. If R has a single vertex, the poles cannot each have two
// mates (pq has length D), so R has at least two vertices. Hence
// every vertex of X other than p,q has an L-mate: tree vertices
// have tree mates, and removed arc vertices have their poles.
// For any such vertex x and L-mate y, all of Y=X\{p,q} lies in the
// closed L-disk centered at y, since pq is the only longer pair.
// At x the tangent exposes x uniquely, even when y is a deleted
// pole. Thus Y is strictly convex. The rest of the proof only
// requires this convexity and uniqueness of pq.
//
// If X were a counterexample, it could have at most floor(n/2)-1
// subdiameter labels: 1+(n+1)*floor(n/2)>n*(n-1)/2. Every distance
// in Y and every pole-to-Y distance is subdiameter. Neither pole
// belongs to conv(Y), since any convex combination of vertices
// of Y is at distance strictly below D from the opposite pole.
//
// Odd n=2k+1. Then |Y|=2k-1. Altman's lower bound and equality
// classification force Y to be a regular (2k-1)-gon, since at most
// k-1 distances are allowed. A pole is not the center, which is
// interior to conv(Y). Its circles meet the circumcircle in at
// most two points, so it sees at least k subdiameter labels.
// Contradiction.
//
// Even n=2k. Small n=6,8 are covered by the cited §4.4. For n>=10
// write m=k-1>=4. Now |Y|=2m and it must have exactly m distances
// by the same lower bound. Fishburn gives Y either regular 2m,
// or regular 2m+1 minus one vertex. Normalize the radius to one.
// The center belongs to conv(Y) in both cases (every gap between
// consecutive vertices is less than pi), so neither pole is the
// center. Each pole has 2m contacts with Y, at most two at each
// of the m available labels. Hence every label appears exactly
// twice from EACH pole, and the equal-distance pairs are exchanged
// by reflection across the line through the center and that pole.
// No vertex of Y is fixed by this reflection.
//
// If Y is regular 2m, a vertex-free reflection axis bisects two
// opposite edges. Put c=cos(pi/(2m)). The largest and smallest
// projections onto the pole direction are c and -c. When the pole
// has radius a>0, its squared distances to Y have range 4ac.
// The squared chord labels of Y range from 4 sin^2(pi/(2m)) to 4,
// with difference 4c^2. Equality gives a=c<1 for each pole;
// thus |pq|<2, although Y has antipodal pairs. Contradiction.
//
// If Y is regular 2m+1 minus one point, any reflection permuting Y
// permutes the original regular polygon: a reflection taking even
// one regular vertex to another takes the whole regularly spaced
// angular set to itself. It fixes the missing vertex, so the pole
// lies on the line through that vertex and the center. Rotate the
// missing vertex to (1,0). For a signed pole coordinate a, put
// c_j=cos(2pi*j/(2m+1)), j=1,...,m. The squared labels from the
// pole to Y are {1+a^2-2a*c_j}; the chord labels of Y are
// {2-2*c_j} (each chord label survives the one-vertex deletion).
// Comparing the ranges gives |a|=1 since m>=2. A pole is now on
// the circumcircle. Any coincidence of a pole-to-vertex chord
// with a polygon chord means their angular differences agree up
// to sign, making that pole a vertex of the original polygon.
// Since the pole is not in Y, it must be the missing vertex.
// Both poles would be that same point, a contradiction.
//
// This proves the unique-diameter case using the established
// equality skeleton; it supersedes the need for a third-distance
// argument in this case. Remaining #132 cases have >=2 diameters;
// the above cannot delete a large cover at the same label budget.
//
// Numerical regression for the two chord/projection range identities.
// The proof uses exact trigonometric identities, not tolerance tests.
import assert from "node:assert/strict";
const span=a=>Math.max(...a)-Math.min(...a);
let tests=0;
for(let m=2;m<=150;++m){
  const even=Array.from({length:2*m},(_,i)=>Math.cos((i+.5)*Math.PI/m));
  const chordE=Array.from({length:m},(_,i)=>2-2*Math.cos((i+1)*Math.PI/m));
  const odd=Array.from({length:m},(_,i)=>Math.cos(2*(i+1)*Math.PI/(2*m+1)));
  const chordO=odd.map(c=>2-2*c);
  for(const a of [.125,.5,1,2,3]){
    assert(Math.abs(span(even.map(c=>1+a*a-2*a*c))/span(chordE)-a/Math.cos(Math.PI/(2*m)))<1e-12);
    assert(Math.abs(span(odd.map(c=>1+a*a-2*a*c))/span(chordO)-a)<1e-12);
    tests+=2;
  }
}
console.log({tests});
