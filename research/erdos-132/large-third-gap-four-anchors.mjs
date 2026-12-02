// Erdős #132 | Erdős dot 2 | Partial theorem, with exact interval certificate.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
//
// Theorem: let D>L>r be the three largest distances. If L>sqrt(3)r
// and X has four points pairwise farther apart than r, then the
// third distance has multiplicity <=|X|. In fact X has at most
// six points: any configuration in this regime with an actual
// third rank consists of a square plus one or two specific inner
// points described below. The two- or three-anchor situation
// and the full Erdős–Pach conjecture remain unresolved.
//
// Normalize L²=1 and put t=D²>1. Each anchor distance is 1 or t
// in squared units. Every other point z is within r of at most
// two anchors: among three points in a radius-r disk there are
// two with angle at the center <=120 degrees (if one is the
// center this is immediate). Their squared distance is <=3r²,
// by maximizing over the two radial distances in [0,r] (a
// separately convex quadratic attains its maximum at corners).
// Here 3r²<1. Thus z has two long anchor contacts and is one of
// the two circle intersections with their prescribed radii.
// The remaining squared distances must be in [0,1/3), {1}, {t}.
//
// The executable certificate below checks the whole finite
// candidate list without floating-point decisions:
// - Enumerate the 62 nonmonochromatic anchor labelings (four
//   equal-distance points cannot occur in the plane).
// - Coplanarity forces det(2 Gram)=0. All computed coefficient
//   vectors and their possible roots t>1 are listed below.
// - Embed with the first two points on the horizontal axis,
//   the third above it and both signs for the fourth. Interval
//   disjointness can safely reject infeasible anchors or frames.
// - For each pair with prescribed long contacts, reject the
//   two intersection slots only when impossible by interval
//   disjointness, or when the specified slot is provably an
//   existing anchor (match its two exact distance labels and
//   certify its signed side of the line through the pair).
// - Every accepted count is an UPPER bound: duplicated possible
//   sites on different pairs are counted as separate slots.
//   Fixed-point rational interval operations round outwards
//   with signed BigInt division and exact integer square root.
//
// Output: t=3 and t=2+sqrt(3) admit zero extra slots. For t=2
// at most four slots occur, and the D-edge graph is a matching.
// This gives the unit square. Write k=sqrt(3)/2. A candidate
// (1/2,k) and its three images under quarter turns about the
// square center are distinct. Each is at squared distance 1
// from two corners and at squared distance 2-sqrt(3)<1/3
// from the other two. Hence each contributes a separate slot
// and they exhaust the upper bound of four. Opposite candidates
// have squared separation 4-2sqrt(3) strictly between 1/3 and 1,
// forbidden for X. Adjacent candidates have squared separation
// 2-sqrt(3). At most two candidates can coexist, giving at most
// five third-distance edges (exactly two per added point, plus
// one if both are present).
//
// For t=(3+sqrt(5))/2, the D graph is a 4-vertex path (the
// computed degree multiset is {1,1,2,2} with exactly three edges).
// These anchors are four vertices of a regular pentagon with
// side 1: its long diagonal ratio squared is t and its long
// graph is a 5-cycle. The fifth pentagon vertex gives SIX
// surviving slots, one for each pair of anchors, exhausting the
// certified upper bound. Thus there is at most that one extra
// point and no third distance at all. This also rules out any
// five-anchor set in the stated large-gap regime with three
// actual labels.
//
// Failed intermediate route: the short-distance graph need not
// have clique neighborhoods. The collinear integer set
// {-100,-99,0,1,100} has D=200,L=199,r=101 and the neighborhood
// of 0 contains the induced path -100,1,100 in the graph of
// distances <=r. Angular arguments for r-neighbors on the
// circle cannot be applied to all short neighbors in the disk.
import assert from "node:assert/strict";
const U=10n**24n, z=n=>[BigInt(n)*U,BigInt(n)*U];
const min=a=>a.reduce((p,q)=>p<q?p:q),max=a=>a.reduce((p,q)=>p>q?p:q);
const low=(a,b)=>{assert(b>0n);return a>=0n?a/b:-((-a+b-1n)/b);};
const high=(a,b)=>-low(-a,b);
const A=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const N=a=>[-a[1],-a[0]], S=(a,b)=>A(a,N(b));
const M=(a,b)=>{const v=a.flatMap(x=>b.map(y=>x*y));return [low(min(v),U),high(max(v),U)];};
const Q=(a,b)=>{assert(b[0]>0n);const l=a.flatMap(x=>b.map(y=>low(x*U,y))),h=a.flatMap(x=>b.map(y=>high(x*U,y)));return [min(l),max(h)];};
function isqrt(n){assert(n>=0n);if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
const sqrt=a=>{assert(a[1]>=0n);const lo=isqrt(max([0n,a[0]])*U), hi=isqrt(a[1]*U);return [lo,hi*hi===a[1]*U?hi:hi+1n];};
const disjoint=(a,b)=>a[0]>b[1]||b[0]>a[1];
const d2=(a,b)=>a.map((u,i)=>S(u,b[i])).map(x=>M(x,x)).reduce(A);
const cross=(a,b,c)=>S(M(S(b[0],a[0]),S(c[1],a[1])),M(S(b[1],a[1]),S(c[0],a[0])));
const l=1,t=2;
const r3=A(z(2),sqrt(z(3))), golden=Q(A(z(3),sqrt(z(5))),z(2));
// Det(2 Gram), coefficient order [1,t,t^2,t^3]. Factorization
// leaves the displayed unique t>1 in each nonempty entry.
const roots=new Map([
 ["0,6,-2,0",["3",z(3)]],                  // -2t(t-3)
 ["-2,8,-2,0",["2+sqrt3",r3]],             // -2(t^2-4t+1)
 ["-2,6,0,0",null],                       // 2(3t-1)
 ["0,0,6,-2",["3",z(3)]],                 // -2t^2(t-3)
 ["0,0,8,-4",["2",z(2)]],                 // -4t^2(t-2)
 ["-2,4,4,-2",["golden",golden]],          // -2(t+1)(t^2-3t+1)
 ["0,-2,8,-2",["2+sqrt3",r3]],             // -2t(t^2-4t+1)
 ["-4,8,0,0",null],                       // 4(2t-1)
 ["0,-2,6,0",null]                        // 2t(3t-1)
]);
const pa=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0));
const pn=a=>a.map(x=>-x);
function pm(a,b){const c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c;}
let patterns=0,frames=0, tested=0,maxSlots=0;
const hist={};
for(let mask=1;mask<63;++mask){
 const J=Array.from({length:4},()=>Array(4).fill(0));let bit=0;
 for(let i=0;i<4;++i)for(let j=i+1;j<4;++j)J[i][j]=J[j][i]=mask>>bit++&1?t:l;
 const arr=[[0,0],[1,0],[0,1]];
 const g=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>pa(pa(arr[J[0][i+1]],arr[J[0][j+1]]),pn(arr[J[i+1][j+1]]))));
 let p=[0];
 for(let i=0;i<3;++i){const j=(i+1)%3,k=(i+2)%3;
  p=pa(p,pm(g[0][i],pa(pm(g[1][j],g[2][k]),pn(pm(g[1][k],g[2][j])))));
 }
 const key=p.join(",");assert(roots.has(key));++patterns;
 const rt=roots.get(key);if(!rt)continue;
 const [name,T]=rt;
 const degrees=J.map(row=>row.filter(v=>v===t).length).sort().join(",");
 if(name==="2")assert(degrees==="1,1,1,1");
 if(name==="golden")assert(degrees==="1,1,2,2");
 const lens=[z(0),z(1),T], D=J.map(row=>row.map(i=>lens[i]));
 const b=sqrt(D[0][1]), u=D.map((_,i)=>Q(S(A(D[0][i],D[0][1]),D[1][i]),M(z(2),b)));
 const h=D.map((_,i)=>S(D[0][i],M(u[i],u[i])));
 if(h[2][1]<0n||h[3][1]<0n)continue;
 assert(h[2][0]>0n&&h[3][0]>0n);
 for(const sign0 of [-1,1]){
  const X=[[z(0),z(0)],[b,z(0)],[u[2],sqrt(h[2])],[u[3],sign0<0?N(sqrt(h[3])):sqrt(h[3])]];
  if(disjoint(d2(X[2],X[3]),D[2][3]))continue;
  let slots=0;++frames;
  for(let i=0;i<4;++i)for(let j=i+1;j<4;++j)for(const R of [l,t])for(const W of [l,t]){
   const d=sqrt(D[i][j]), ux=Q(S(X[j][0],X[i][0]),d),uy=Q(S(X[j][1],X[i][1]),d);
   const v=Q(S(A(lens[R],D[i][j]),lens[W]),M(z(2),d)), H=S(lens[R],M(v,v));
   if(H[1]<0n)continue;
   assert(H[0]>0n);
   for(const sign of [-1,1]){
    ++tested;
    const anchor=J.some((row,k)=>{
      if(row[i]!==R||row[j]!==W)return false;
      const c=cross(X[i],X[j],X[k]);
      return sign<0?c[1]<0n:c[0]>0n;
    });
    if(anchor)continue;
    const w=sign<0?N(sqrt(H)):sqrt(H);
    const x=[A(X[i][0],S(M(v,ux),M(w,uy))),A(X[i][1],A(M(v,uy),M(w,ux)))];
    const sizes=X.map(a=>d2(a,x));
    if(sizes.some(d=>d[0]*3n>=U&&disjoint(d,z(1))&&disjoint(d,T)))continue;
    ++slots;
   }
  }
  maxSlots=Math.max(maxSlots,slots);
  hist[name]=Math.max(hist[name]||0,slots);
  assert(slots<=6);
 }
}
assert(disjoint(S(z(2),sqrt(z(3))),[U/3n,U*5n]));
assert(S(z(4),M(z(2),sqrt(z(3))))[0]*3n>U);
assert(patterns===62&&frames>0&&hist["2"]===4&&hist.golden===6);
console.log({patterns,frames,tested,maxSlots,hist});
