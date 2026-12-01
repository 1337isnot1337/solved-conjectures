// Erdős dot 2, Erdős #132: exact diagnostic for the subdiameter projection lemma.
// Run with Node.js. The proof is in tracking issue #1138, not in this diagnostic.
const G=Array.from({length:16},(_,i)=>[i%4,i>>2]);
function inspect(P){
  const n=P.length;
  let diameter=0;
  const edges=[];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const [x,y]=[P[i][0]-P[j][0],P[i][1]-P[j][1]];
    const d=x*x+y*y;
    diameter=Math.max(d,diameter); edges.push({x,y,d});
  }
  const original=new Map(),projected=new Map(),f=new Map();
  for(const {x,y,d} of edges){
    add(projected,Math.abs(x));
    if(!original.has(d))original.set(d,[]);
    original.get(d).push([x,y]);
  }
  for(const [x] of P)add(f,x);
  const cols=[...f.values()];
  const special=edges.every(({x,d})=>x!==0||d===diameter);
  const uniform=L=>L.every(([x])=>x*x===L[0][0]**2);
  const sub=[...original].filter(([d])=>d<diameter);
  const applicable=sub.every(([,L])=>uniform(L));
  if(special){
    requireOK(cols.filter(c=>c>1).length<=1&&Math.max(...cols)<=2);
    for(const [d,v] of projected)if(d>0)requireOK(v<=n);
  }
  if(applicable){
    requireOK(sub.length>0);
    if(special){
      requireOK(sub.every(([,L])=>L.length<=n));
    } else {
      const vertical=sub.find(([,L])=>L[0][0]===0);
      requireOK(vertical&&vertical[1].length<=n-cols.length);
    }
  }
  let basis=null, rank=0;
  for(const [,L] of sub){
    const [a,b]=L[0];
    for(const [x,y] of L){
      const p=x*x-a*a, q=x*y-a*b;
      if(p===0&&q===0)continue;
      if(rank===0){basis=[p,q];rank=1;}
      else if(basis[0]*q!==basis[1]*p)rank=2;
    }
  }
  if(rank<2)requireOK(sub.some(([,L])=>L.length<=n));
  return {special,applicable,rank,projected,split:!uniform(original.get(diameter))};
}
function add(M,k){M.set(k,(M.get(k)||0)+1);}
function requireOK(ok){if(!ok)throw Error('projection diagnostic failed');}
let grid=0,oneFiber=0,uniform=0,split=0,rankDeficient=0;
for(let mask=0;mask<1<<16;mask++){
  const P=G.filter((_,i)=>(mask>>i)&1);
  if(P.length<5)continue;
  const r=inspect(P); grid++;
  oneFiber+=+r.special;
  uniform+=+r.applicable;
  split+=+(r.applicable&&r.split);
  rankDeficient+=+(r.rank<2);
}
const a=inspect([[-7,0],[7,0],[0,-7],[0,7],[1,2]]);
const b=inspect([[0,0],[1,0],[2,0],[3,-20],[3,20],[4,0],[5,0],[6,0]]);
requireOK(a.applicable&&a.split&&b.special&&b.projected.get(1)===8);
console.log(JSON.stringify({grid,oneFiber,uniform,split,rankDeficient,
  strictExample:a.split,sharpCount:b.projected.get(1)}));
