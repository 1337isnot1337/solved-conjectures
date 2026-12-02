import assert from "node:assert/strict";

// Erdős #132, partial checkpoint only. Run with node.
// Integer fixtures for the middle-blue corner and path-capacity constraints.
const d2 = (a,b) => (a[0]-b[0])**2+(a[1]-b[1])**2;
const det = (a,b,c) => (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
function hull(A) {
  const sorted=[...A].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const chain=(L)=>{const C=[];for(const p of L){while(C.length>1&&det(C.at(-2),C.at(-1),p)<=0)C.pop();C.push(p);}return C.slice(0,-1);};
  return [...chain(sorted),...chain([...sorted].reverse())];
}
const grid=(k)=>Array.from({length:k*k},(_,i)=>[i%k,Math.floor(i/k)]);
const G=grid(4), B=grid(7), counts={sets:0,core:0,arcs:0,digons:0,paths:0,eligible:0,eligibleArcs:0,lensChecks:0};
function check(A, quantum=1){
  if(A.length<5)return;
  const H=hull(A);if(H.length<3)return;
  const dd=(a,b)=>Math.round(d2(a,b)*quantum);
  const dist=A.map(a=>A.map(b=>dd(a,b)));
  const [D,r]=[...new Set(dist.flat())].sort((a,b)=>b-a);
  const alive=new Set(A.keys());
  let changed;do{changed=false;for(const i of alive){if([...alive].filter(j=>dist[i][j]===r).length<2){alive.delete(i);changed=true;}}}while(changed);
  counts.sets++;
  if(!alive.size)return;
  counts.core++;
  const X=H.map(a=>A.indexOf(a)).filter(i=>alive.has(i));
  const S=[...alive].filter(i=>!X.includes(i));
  for(const i of S)assert([...alive].filter(j=>dist[i][j]===r).length===2&&X.filter(j=>dist[i][j]===r).length===2);
  const out=new Map(X.map((i,k)=>[i,[...X.slice(k+1),...X.slice(0,k)].filter(j=>dist[i][j]===r).slice(1,-1)]));
  const inn=new Map(X.map(i=>[i,X.filter(j=>out.get(j).includes(i))]));
  const inK=(a)=>X.every(i=>dd(a,A[i])<=r);
  let g=0,targets=0,m1=0,ell=0,Wlost=0;
  const seen=new Set();
  for(const i of X){
    if(inn.get(i).length){
      counts.arcs+=inn.get(i).length;targets++;
      assert(inK(A[i])&&S.every(j=>dist[i][j]!==r));
    }
    if(seen.has(i))continue;
    const cc=[i];seen.add(i);
    for(const j of cc)for(const k of [...new Set([...out.get(j),...inn.get(j)])])if(!seen.has(k)){cc.push(k);seen.add(k);}
    if(cc.length===1){m1++; continue;}
    if(cc.length===2 && cc.every(j=>out.get(j).length===1&&inn.get(j).length===1)){
      g++; for(const j of cc)assert([...S,...X].filter(k=>inK(A[k])&&dist[j][k]===r).length===1);
      continue;
    }
    const ends=cc.filter(j=>out.get(j).length+inn.get(j).length===1);
    if(ends.length===0){assert(S.length===0);continue;}
    assert(ends.length===2);
    ell++;Wlost+=ends.filter(j=>inn.get(j).length).length;
  }
  counts.digons+=g;counts.paths+=ell;
  assert(2*S.length<=2*m1+2*ell-Wlost);
  if(S.length>=2){counts.eligible++;counts.eligibleArcs+=[...out.values()].flat().length;assert(S.length+targets<=X.length-2*g);}
}
for(let mask=0;mask<(1<<16);mask++)check(G.filter((_,i)=>mask>>i&1));
let seed=123456789;for(let i=0;i<20000;i++){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  const threshold=6+i%20, A=[];
  for(const p of B){seed=(Math.imul(seed,1664525)+1013904223)>>>0;if((seed>>>27)<threshold)A.push(p);}
  check(A);
}
// Positive size lens test, all exact, with three equal-radius integer centers.
// The middle disk is tight at the origin only, even if it is omitted.
const C=[[4,3],[3,4],[0,5]];
for(const P of grid(17).map(p=>p.map(j=>j-8)))if(d2(P,C[0])<=25&&d2(P,C[2])<=25){
  assert(d2(P,C[1])<=25);
  assert((d2(P,C[1])===25)===(P[0]===0&&P[1]===0));
  counts.lensChecks++;
}
// Constructed corner-budget equality case (analytic algebra in #1138).
// This one fixture uses numerical labels, quantized to 1e-9 in squared distance.
const x=Math.sqrt(3)-1, y=Math.sqrt(2*Math.sqrt(3))-1;
check([[-1,0],[1,0],[-x,1],[x,1],[-x,-1],[x,-1],[0,y],[0,-y]], 1e9);
assert(counts.eligibleArcs===2 && counts.digons===1);
console.log(counts);
