import assert from "node:assert/strict";
// Erdős #132: structural check for the circular-flex exclusion.
// The proof is in tracking issue #1138; this script tests its algebra and
// combinatorics, not the existence of a flex for an arbitrary point set.
// All calculations use exact small Gaussian integers.
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([x,y])=>[x,-y];
const scale=(v,s)=>v.map(x=>x*s), norm=([x,y])=>x*x+y*y;
const gcd=(a,b)=>b ? gcd(b,a%b) : Math.abs(a);
let seed=132, sets=0, edgeChecks=0, overlapChecks=0, maxima=0, balancedChecks=0;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
const randp=()=>[rnd(19)-9,rnd(19)-9];
function check(P) {
  const n=P.length, E=[], groups=new Map(), labels=new Map();
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const a=sub(P[i][0],P[j][0]), b=sub(P[i][1],P[j][1]);
    const U=norm(a), V=norm(b), A=U+V, beta=mul(a,conj(b));
    assert(A>0);
    const g=gcd(A,gcd(...beta));
    const k=[A/g,...scale(beta,1/g)].join(","), l=[A,...beta].join(",");
    const e={i,j,a,b,U,V,A,k,l};
    E.push(e);
    if(!groups.has(k)||groups.get(k).A<A)groups.set(k,e);
    if(!labels.has(l))labels.set(l,[]);
    labels.get(l).push(e);
    edgeChecks++;
  }
  sets++;
  if(groups.size===1) {
    // The triangle argument says every edge has the same actual branch.
    assert(new Set(E.map(e=>Math.sign(e.U-e.V))).size===1);
  }
  const balanced=E.some(e=>e.U===e.V);
  for(const e of E)if(e.U===e.V) {
    // t=-a/b. Scale by V to avoid division in evaluating the flex.
    const num=scale(mul(e.a,conj(e.b)),-1);
    const Q=P.map(([u,v])=>add(scale(u,e.V),mul(num,v)));
    assert(norm(sub(Q[e.i],Q[e.j]))===0);
    if(groups.size>1)assert(new Set(Q.map(String)).size>1);
    balancedChecks++;
  }
  for(const L of labels.values()){
    const plus=new Set(), minus=new Set();
    for(const e of L) {
      if(e.U>e.V){plus.add(e.i);plus.add(e.j)}
      if(e.U<e.V){minus.add(e.i);minus.add(e.j)}
    }
    for(const i of plus)if(minus.has(i)) {
      const e=L.find(e=>e.U>e.V&&(e.i===i||e.j===i));
      const f=L.find(e=>e.U<e.V&&(e.i===i||e.j===i));
      const j=e.i===i?e.j:e.i, k=f.i===i?f.j:f.i;
      assert(j!==k);
      assert(norm(sub(P[j][0],P[k][0]))===norm(sub(P[j][1],P[k][1])));
      overlapChecks++;
    }
    if(!balanced && groups.get(L[0].k).A===L[0].A){
      assert(plus.size+minus.size<=n);
      assert(L.length<=plus.size+minus.size);
      maxima++;
    }
  }
}
for(let t=0;t<500;t++){
  const P=[];
  while(P.length<5+t%17){
    const p=[randp(),randp()];
    if(!P.some(q=>String(q)===String(p)))P.push(p);
  }
  check(P);
}
// Shared-endpoint reciprocal branches, including the pure group.
for(let r=2;r<=30;r++)for(let j=1;j<=13;j++){
  const a=[j,j*j%17], b=[-a[1],a[0]];
  check([[[0,0],[0,0]],[scale(a,r),a],[b,scale(b,r)],[[77,28],[31,41]],[[11,38],[-13,21]]]);
  check([[[0,0],[0,0]],[a,[0,0]],[[0,0],b],[[77,28],[31,41]],[[11,38],[-13,21]]]);
  // Same reciprocal labels on disjoint pairs with no forced balanced edge.
  const c=[200,50], d=[50,100];
  check([[[0,0],[0,0]],[scale(a,r),a],[c,d],[add(c,b),add(d,scale(b,r))],[[11,38],[-13,21]]]);
  check(Array.from({length:5},(_,i)=>{const p=[i*i,3*i];return [scale(p,r),p]}));
}
assert(overlapChecks>0 && balancedChecks>0 && maxima>0);
console.log({sets,edgeChecks,overlapChecks,maxima,balancedChecks});
