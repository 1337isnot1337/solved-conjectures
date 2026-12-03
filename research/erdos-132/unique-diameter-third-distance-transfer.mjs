// Erdős #132 | Erdős dot 2 | Partial: third-distance transfer.
// Assume unique diameter pq, runner-up L of multiplicity n+1.
// Use the convex staircase K={p,q} union R from the previous note
// BEFORE pruning any additional leaves of the R tree. The only
// deleted points are middle arc neighbors at p or q; write K-size h.
// Let r be the third-largest length, assumed to exist.
//
// Arc charging lemma. Fix p and its two extremal L-neighbors a,c
// in K. For any fixed point x other than p, the number of middle
// p-arc points b with |x-b|=r is at most the number of endpoints
// a,c at distance L from x. Indeed neither endpoint can make the
// unique D-pair, so |x-a|,|x-c|<=L. Normalize p=0,L=1. For the
// arc direction z(theta), both endpoint dot products x dot z are
// >= |x|^2/2 > 0. Every intermediate radial vector is a positive
// linear combination of the endpoints (arc width at most pi/3),
// so the squared distance has second derivative 2*x dot z>0.
// Hence it is strictly convex as a function of angle. An interior
// hit of r^2 forces at least one endpoint above r^2. Two hits
// force both endpoints above r^2, by monotonicity of secant slope;
// at most two hits are possible. Any such endpoint must be at L
// since r,L,D are the top three and the endpoints cannot make D.
// The same holds on the q arc. A deleted point is a leaf with its
// only L-edge to its own center. Neither arc extreme is a center,
// hence two deleted points cannot realize r (the charge would be
// to a nonexistent L-edge). Every r-edge off K thus joins a
// deleted point to K and is accounted for by one of the arcs.
//
// If both open sides of the pq line contain >=2 vertices of R,
// the p and q extremal neighbor pairs are disjoint. The opposite
// center cannot be charged, because it has no L-edge to the
// first center's extremal pair. Every charge is to one incidence
// on the R staircase at one of its four marked indices:
// u_1,u_s,v_1,v_t in the previous note. Put
//   B=sum_(marked x) degree_R(x).
// Then m_A(r) <= m_K(r)+B. Writing h=|K|, B<=h: the tree has h-3
// edges, those touching one marked vertex cost one, and those
// touching two cost one extra. The latter can occur only at the
// four grid corners, of which at most three are on a monotone
// chain (opposite incomparable corners cannot coexist).
// In particular, if the third length does not occur in K, it is
// rare in the full set. In general m_K(r)<=n-B also suffices.
// There is no assertion that every K has that inequality.
//
// Glued-triangles subcase. If R consists of just two vertices,
// K is the two glued equilateral triangles: in units of L,
// p=(0,sqrt(3)/2), q=(0,-sqrt(3)/2), a,c=(+/-1/2,0).
// For each p-arc middle b, its distance to q is strictly greater
// than either distance to a,c. Write u in [0,pi/6) for the
// absolute angle from the downward p-to-q direction. The square
// of the distance to q is 4-2*sqrt(3)*cos(u); the larger square
// to an extremal is 2-sqrt(3)*cos(u)+sin(u). Their difference is
// 2-2*cos(u-pi/6)>0. Symmetry interchanges p and q. Since K
// has only L,D and r cannot join two deleted points, every r-edge
// must join a middle point to the OPPOSITE center. There are at
// most two such edges per arc by the circle intersection bound.
// Thus m_A(r)<=4, proving rarity in this subcase for n>=5.
//
// Remaining gap: r already in a larger K with too many core
// witnesses, and one-side-singleton staircases larger than the
// glued triangles. This is not a conjecture resolution.
//
// https://www.erdosproblems.com/132
// https://github.com/1337isnot1337/solved-conjectures/commit/5193bd669e00c8c152fb9de361ba796bcdda57fd
//
// Exact combinatorial capacity regression for all staircases
// with 2<=s,t<=9, plus floating-point checks of the displayed
// glued-triangle comparison (the trigonometric identity proves it).
import assert from "node:assert/strict";
function* stair(s,t,i=1,j=1,b=0){
 const c=b+Number(i===1||i===s)+Number(j===1||j===t);
 if(i===s&&j===t){yield c;return;}
 if(i<s)yield* stair(s,t,i+1,j,c);
 if(j<t)yield* stair(s,t,i,j+1,c);
}
let capacities=0,samples=0;
for(let x=2;x<=9;x++)for(let y=2;y<=9;y++)for(const b of stair(x,y)){
 assert(b<=x+y+2);++capacities;
}
for(let i=0;i<10000;i++){
 const u=i*Math.PI/60000;
 const sq=4-2*Math.sqrt(3)*Math.cos(u);
 const extremal=2-Math.sqrt(3)*Math.cos(u)+Math.sin(u);
 assert(sq>extremal);
 ++samples;
}
console.log({capacities,samples});
