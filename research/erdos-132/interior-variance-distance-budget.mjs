// Erdős #132 | Erdős dot 2 | Partial: interior-point distance budgets.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Related outer-layer bounds: https://doi.org/10.1007/s10474-025-01562-y
//
// Let D>L>r>0 be the three largest distance values of finite
// planar X. Remove the D endpoints to get Y. Let A⊂Y and let
// z∈X\A have a convex representation z=sum_i λ_i a_i with
// a_i distinct in A, λ_i>0, sum_i λ_i=1. Write
//   V=sum_i λ_i |z-a_i|² > 0 and g=L²-r².
// Then every x∈X has |x-z|² <= L²-V, and if d_r(z) counts
// ALL r-neighbors of z in X, then
//   d_r(z) <= 2 min(number of positive weights, g/V).
// For each such neighbor x its weight of L-contacts to the
// support satisfies sum_{i:|x-a_i|=L} λ_i >= V/g. In particular,
// if V/g > 1-λ_j, all r-mates see a_j at L, so d_r(z) <= 2;
// if three noncollinear anchors are mandatory, d_r(z) <= 1.
// These are bounds for the full X, not just the exposed core.
//
// Proof: the exact variance identity is
//   sum_i λ_i |x-a_i|² = |x-z|²+V.
// All a_i∈Y, so every term on the left is at most L².
// For an r-neighbor x, every term other than L² is <=r²
// (including a zero when x is itself an anchor). This gives
// the contact-weight lower bound and forces a contact. For each
// i, the circles of radii r and L centered at z and a_i meet
// in at most two points, so each anchor contributes at most
// twice its weight over all the r-neighbors. Summing gives
// d_r(z)V <= 2g. Counting contacts without weights gives
// d_r(z) <= 2 times the support size. Three noncollinear
// L-circle centers determine at most one simultaneous point,
// by subtracting their squared distance equations.
//
// To optimize, maximize V over convex representations in A;
// V is linear in the weights, and a maximizing extreme point
// has affinely independent support (otherwise perturb its
// weights along an affine dependence). So at most three
// anchors suffice to get the strongest variance bound, and a
// point strictly between two anchors a,b on a chord gives
// V=|z-a||z-b|. More generally even if chord endpoints are
// only in conv(A), choose convex representations for each
// endpoint and use Jensen's inequality to gain at least that
// product. If the hull contains a disk of radius h about z,
// choosing a diameter chord of that disk gives V>=h². Thus
// an interior point at hull-boundary distance >sqrt(g) is
// r-isolated in all of X. A midpoint of an L-chord in A is
// likewise r-isolated if r>sqrt(3)L/2.
//
// Application to the remaining nonleaves: take A=R, the Y
// vertices with an L-mate in Y. For z∈(Y\R)∩conv(R), every
// r-mate in Y lies in R, since it needs an L-contact to R.
// So no r-edges among Y\R touch these interior points, and
// their total contribution (counted once) is bounded by the
// sum of their individual budgets, including their F contacts.
// This says nothing comparable for z∉conv(R); the full
// Erdős–Pach conjecture is unresolved.
//
// Regression: exact integer squared distances, determinants,
// and barycentric certificate inequalities on a seeded grid
// sample. This checks the r=third-rank case, not every planar X.
import assert from "node:assert/strict";
const sq=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
let sets=0,certs=0,positive=0,zero=0,nontrivial=0;
let seed=239367;
function rng(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;}
for(let iter=0;iter<60000;++iter){
 const X=[];
 for(let x=-2;x<=2;++x)for(let y=-2;y<=2;++y)
   if((rng()>>>26)<(iter<30000?24:39))X.push([x,y]);
 const A=X.map(a=>X.map(b=>sq(a,b)));
 const [D,L,r]=[...new Set(A.flat())].sort((a,b)=>b-a);
 if(!(r>0))continue;
 const Y=X.map((_,i)=>i).filter(i=>!A[i].includes(D));
 const R=Y.filter(i=>Y.some(j=>A[i][j]===L));
 const Z=Y.filter(i=>!R.includes(i));++sets;
 for(const z of Z){
   const N=X.map((_,i)=>i).filter(x=>A[z][x]===r), d=N.length, gap=L-r;
   function verify(I,w,W){
     const V=w.reduce((s,l,j)=>s+l*A[z][I[j]],0);
     assert(V>0);
     assert(d<=2*I.length && d*V<=2*gap*W);
     assert(N.every(x=>!Y.includes(x)||R.includes(x)));
     for(const x of N){
       const H=w.reduce((s,l,j)=>s+l*(A[x][I[j]]===L),0);
       assert(H*gap>=V);
     }
     if(d)++positive;
     if(V>gap*W){assert(d===0);++zero;}
     if(d&&2*gap*W<2*I.length*V)++nontrivial;
     ++certs;
   }
   for(let i=0;i<R.length;++i)for(let j=i+1;j<R.length;++j){
     const a=R[i],b=R[j],u=sub(X[a],X[z]),v=sub(X[b],X[z]);
     if(!det(u,v)&&u[0]*v[0]+u[1]*v[1]<0){
       const k=u[0]?0:1;
       const w=[Math.abs(v[k]),Math.abs(u[k])];
       verify([a,b],w,w[0]+w[1]);
     }
     for(let k=j+1;k<R.length;++k){
       const c=R[k],v2=sub(X[c],X[z]);
       let w=[det(v,v2),det(v2,u),det(u,v)],W=w.reduce((s,l)=>s+l,0);
       if(W<0){W=-W;w=w.map(x=>-x);}
       if(W>0&&w.every(x=>x>0))verify([a,b,c],w,W);
     }
   }
 }
}
assert(positive>0&&zero>0&&nontrivial>0);
console.log({sets,certs,positive,zero,nontrivial});
