// Erdős dot 2 | #132 | partial theorem: clique-five cograph components.
// https://www.erdosproblems.com/132
//
// Let H join pairs at the largest distance D or the runner-up L.
// The earlier #132 component theorem (506d7543c525b0da35e2b51ac711d3b0998abd47)
// remains true allowing arbitrary clique-five cograph components as
// well. No distance-ratio hypothesis. This is not the full conjecture.
// We use the classical classification of the maximum planar two-
// distance set: five vertices of a regular pentagon, cf. Erdős–Fishburn,
// Maximum planar sets that determine k distances, Theorem 1 (1996),
// https://www.sciencedirect.com/science/article/pii/0012365X9500153N .
// Normalize pentagon side L=1, so its diagonal D=phi.
//
// K5 rigidity. Any point outside a selected K5 in H sees at most
// two of its vertices. It cannot see all five since six planar sites
// cannot have just two distances. If it sees three or four, take three
// such neighbors and one nonneighbor: this is the prohibited K4 with
// a fifth site short to exactly one anchor (941f581af968562aad75c36892d09576468f75b4).
//
// Cograph decomposition. In a connected clique-five cograph, use
// the complete join of its complement components. Their clique
// numbers sum to five. Any factor of clique number at most two
// contains only its own clique representatives: any other vertex in
// it would see >=3 of the other representatives of the selected K5.
// Thus if every factor is small, the whole component is the K5.
// Otherwise the only potentially large factor has clique number 3
// or 4. If it is 3, the other factors together are one long pair.
// In the clique-three factor, choose its component T with a triangle.
// T is a connected cograph whose own join factors have clique numbers
// <=2. Each again contains just its clique representatives, now by
// including the external long pair to complete a K5; hence T is
// just the long triangle. All other sites of this factor are short
// to those three sites and long to the external pair.
//
// The exact slot check below proves: for any two vertices p,q of
// the regular pentagon, the sites long to p,q and short to the
// other three form the empty set when p,q are diagonal mates;
// otherwise they form exactly one site, with BOTH distances 1.
// Thus the preceding component is a pentagon or a pentagon plus one
// extra site e, on the inward equilateral intersection about p,q.
//
// If the sole large factor has clique number 4, the other factor
// is one universal site p. In H-p, choose the component B with a
// K4. All other sites are short to its triangle, hence mutually
// short by the two-half lens lemma of 506d754; they become pendants
// at p. Decompose B into join factors. If all have clique number
// <=2, the K5 rigidity gives B=K4. Otherwise the split is 3+1: put
// that singleton q with p to get the preceding external-long-pair
// case for the core B+p. In all cases we have a pentagon, maybe e,
// and maybe pendants attached to a pentagon vertex p which, if e
// is present, is one of its two long neighbors.
//
// Counting. One gets m(L)<=component size unless e exists, in
// which case m(L) is at most size plus one. If there are any sites
// in other H-components then they are short to all five pentagon
// corners and are within radius 1/2 of its center. Indeed, let R
// be the pentagon circumradius (>1/sqrt(2)), let r be the norm
// of one such site relative to the center, and use the corner
// whose direction is within 36 degrees of directly opposite.
// For r>=1/2 the squared distance to that corner is at least
// r²+R²+2rR*cos(36 degrees)>1, contradiction. Thus such outside
// sites yield no L-edges, and absorb the excess of one.
//
// Only an isolated overloaded component (the entire set) remains.
// If there are no pendants, there are six sites, seven L-pairs,
// and five D-pairs; every shorter positive distance has <=3 copies,
// and one exists since e is short to three corners.
//
// If there are pendants, use polar angles about p, measured from
// its inward bisector. The two unit-distance pentagon neighbors
// make angles +/-54 degrees, and the two D-neighbors make angles
// +/-18 degrees (by the inscribed-angle theorem). A pendant is
// short to both unit neighbors. If its radius is D, the cosine
// rule requires its angle to both directions +/-54 to be <36
// degrees, impossible. If its radius is 1, both angles must be
// <60 degrees, hence its bearing is in (-6,6) degrees. The extra
// point e at radius 1 is 60 degrees from p's direction to q, and
// short to p's other unit neighbor, so its bearing is +6 or -6.
// Choose delta to be the distance from e to any pendant. This is
// <2sin(6 degrees), strictly smaller than D-1 or 2sin(24 degrees).
// It cannot occur in the pentagon or from the radial arc's sites
// to the other pentagon corners: the D-neighbors are at least D-1
// away, and the unit neighbors differ in bearing by at least 48
// degrees. Only within the arc (e plus pendants) can delta occur,
// and each angular position has at most one later position at
// that chord length. The multiplicity is at most #pendants.
//
// Exact slot check. Normalize two chosen pentagon pins to
// (0,0),(sqrt(a),0), a in {1,t} with t=D²=(3+sqrt(5))/2.
// A candidate intersection with squared radii b,c is represented
// by (a+b-c, +/-sqrt(4*a*b-(a+b-c)^2))/(2*sqrt(a)).
// Enumerate every triple of pairwise-long candidates as the
// remaining three pentagon vertices. Then check all possible
// further candidates for three strict short comparisons. Operations
// are exact in Z[t], with one radical comparison by squaring.
import assert from "node:assert/strict";
function check(){
 const B=3, t=[0,1], one=[1,0], vals=[one,t];
 const plus=([a,b],[c,d])=>[a+c,b+d], minus=([a,b],[c,d])=>[a-c,b-d];
 const k=(n,[a,b])=>[n*a,n*b], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c+B*b*d];
 function sign([a,b]){
  if(!b)return Math.sign(a);
  const x=2*a+B*b, y=b;
  return !x||Math.sign(x)===Math.sign(y)?Math.sign(y):Math.sign(x)*Math.sign(x*x-(B*B-4)*y*y);
 }
 function mixsign(c,j,p){
  if(!j||!sign(p))return sign(c);
  const s=sign(c);
  if(s===0||s===Math.sign(j))return Math.sign(j);
  return s*sign(minus(mul(c,c),k(j*j,p)));
 }
 function slots(a){
  const out=[];
  for(const b of vals)for(const c of vals){
   const x=minus(plus(a,b),c), y=minus(k(4,mul(a,b)),mul(x,x));
   if(sign(y)<0)continue;
   for(const s of sign(y)?[-1,1]:[0])out.push({x,y,s,b,c});
  }
  return out;
 }
 function rel(a,p,q,z){
  const x=minus(p.x,q.x);
  const c=minus(plus(mul(x,x),plus(p.y,q.y)),k(4,mul(a,z)));
  return mixsign(c,-2*p.s*q.s,mul(p.y,q.y));
 }

 const eq=(a,b)=>sign(minus(a,b))===0;
 let total=0, extensions=0;
 for(const a of vals){
  const S=slots(a);
  let triples=0, found=0;
  const isLong=(p,q)=>rel(a,p,q,one)===0||rel(a,p,q,t)===0;
  for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let h=j+1;h<S.length;h++){
   const [p,q,r]=[S[i],S[j],S[h]];
   if(!isLong(p,q)||!isLong(p,r)||!isLong(q,r))continue;
   triples++;
   const extra=S.filter(x=>[p,q,r].every(y=>rel(a,x,y,one)<0));
   assert(extra.length===Number(eq(a,one)));
   assert(extra.every(x=>eq(x.b,one)&&eq(x.c,one)));
   found+=extra.length;
  }
  assert(triples===2);
  total+=triples;extensions+=found;
 }
 assert(total===4&&extensions===2);
 console.log("Exact pentagon slot counts: "+total+" oriented anchor sets, "+extensions+" extensions.");
}
check();
