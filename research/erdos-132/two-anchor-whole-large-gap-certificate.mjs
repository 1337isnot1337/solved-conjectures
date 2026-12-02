// Erdős #132 | Erdős dot 2 | Partial theorem, two separated anchors.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
//
// Theorem: if D>L>r are the top distances, D>2r, L>sqrt(3)r,
// and no three points are pairwise farther than r, then #132
// holds. More explicitly, the third distance has <=n pairs
// if no r-edge crosses the diameter endpoint clusters, and
// at most ten pairs otherwise. The conclusion for n<10 uses
// the published-online small-order investigation, Section 4.4:
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
//
// This completes the narrow gap left by c09f704, which treated
// D²>L²+2r² and established the two short cliques U,V and their
// layers U_L,U_D,V_L,V_D. It proved that any cross r-contact is
// from U_L to V_L, and that if C=U_L union V_L has diameter <=r
// then its r-edges involve at most four arc extremes, hence
// number at most four. Remaining same-cluster edges outside C
// number at most three per side, for ten in total. We now prove
// that C does have diameter <=r whenever a cross r-pair exists.
//
// Normalize r=1, put t=L², d=D, p=(0,0), q=(d,0). Only the
// case t>3, d>2 and d²<=t+2 is left. For a in U_L and b in V_L
// write a=(x,u), b=(d-y,v), with |a-p|,|b-q|<=1. The layer
// condition yields x=(d²+|a-p|²-t)/(2d), and symmetrically for
// y. Thus d-x-y >= (t-1)/d. If a,b is a cross r-pair this
// implies d>=t-1. Consequently 3<t<3.31 and 2<d<2.31
// (use (t-1)²<=t+2).
//
// For any actual cross r-pair a0,b0, each squared distance to
// its own pole is >=w=max{(sqrt(t)-1)², 2t-2d-1}. The first
// bound is the reverse triangle inequality using the OTHER
// endpoint's distance sqrt(t) to that pole. For the second,
// d-x-y<=1 while y<=(d²+1-t)/(2d), and symmetrically.
// Define f(s)=s-((d²+s-t)/(2d))², h=sqrt(f(w)), H=sqrt(f(1)).
// The function f is increasing on 0<=s<=1 since d>2,t>3.
// The vertical magnitudes of the actual contact are >=h,
// and all points in either L-layer have magnitude <=H.
// The certificate below proves 4h²+((t-1)/d)²>1, so the
// actual contact pair's vertical coordinates have the same
// sign. Reflect to make them positive. The short-clique
// property forces every u,v in the two layers into [h-1,H].
//
// In these coordinates every cross squared distance is
//   (sqrt(t-u²)+sqrt(t-v²)-d)²+(u-v)².
// Its maximum on the rectangle [h-1,H]^2 occurs at a corner.
// For fixed a the candidate b lies on the radius-sqrt(t) circle
// centered at p, in the right half-plane, as does a. Their
// angular difference is less than pi in magnitude, and the
// distance is increasing in the absolute difference. Thus
// a maximum occurs at a b-endpoint. For fixed b, use the
// analogous circle about q and the left half-plane.
// The certificate bounds all three distinct corner values
// strictly below t. Because there is no label strictly
// between 1 and sqrt(t), every cross distance is therefore
// at most 1. This closes the missing step in c09f704.
//
// Reproducible exact interval certificate. All values enclosed
// by outward-rounded fixed-point rational intervals with signed
// BigInt division and integer square roots. The branched boxes
// cover the entire compact parameter rectangle; exclusions use
// d>=t-1, d²<=t+2, w<=1. No floating-point acceptance decision.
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

const rat=(p,q)=>[low(BigInt(p)*U,BigInt(q)),high(BigInt(p)*U,BigInt(q))];
const sq=x=>M(x,x), one=z(1),two=z(2),four=z(4);
function maxInt(a,b){return [max([a[0],b[0]]),max([a[1],b[1]])];}
let boxes=0,discarded=0,accepted=0,maxDepth=0;
let gap=U*10n;
function certify(t,d,depth){
 ++boxes;maxDepth=Math.max(maxDepth,depth);
 if(d[1]<t[0]-U||sq(d)[0]>t[1]+2n*U){++discarded;return;}
 const w=maxInt(sq(S(sqrt(t),one)),S(S(M(two,t),M(two,d)),one));
 if(w[0]>U){++discarded;return;}
 w[1]=min([w[1],U]);
 const d2=sq(d), denom=M(two,d);
 function y2(s){return S(s,sq(Q(S(A(d2,s),t),denom)));}
 const h2=y2(w), H2=y2(one);
 if(h2[0]>0n&&H2[0]>0n&&A(M(four,h2),sq(Q(S(t,one),d)))[0]>U){
   const lo=S(sqrt(h2),one), hi=sqrt(H2);
   const cLo=S(t,sq(lo)), cHi=S(t,sq(hi));
   if(cLo[0]>=0n&&cHi[0]>=0n){
     const u=sqrt(cLo),v=sqrt(cHi);
     const vals=[sq(S(M(two,u),d)),sq(S(M(two,v),d)),A(sq(S(A(u,v),d)),sq(S(hi,lo)))];
     const diff=t[0]-max(vals.map(e=>e[1]));
     if(diff>0n){++accepted;gap=min([gap,diff]);return;}
   }
 }
 assert(depth<30);
 if(t[1]-t[0]>=d[1]-d[0]){
   const m=(t[0]+t[1])/2n;certify([t[0],m],d,depth+1);certify([m,t[1]],d,depth+1);
 }else{
   const m=(d[0]+d[1])/2n;certify(t,[d[0],m],depth+1);certify(t,[m,d[1]],depth+1);
 }
}
assert(331**2-3*331*100-100**2>0&&231**2>531*100);
certify([3n*U,rat(331,100)[1]],[2n*U,rat(231,100)[1]],0);
assert(gap>0n&&accepted>0&&discarded>0);
console.log({boxes,discarded,accepted,maxDepth,minimumCertifiedGap:String(gap)+"/"+String(U)});

