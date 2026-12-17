
const ensure=(c,x)=>{if(!c)throw Error(JSON.stringify(x));};
const connected=(n,E,D)=>{const S=new Set([0]);for(let k=0;k<n;k++)for(let i=0;i<E.length;i++)if(!D.has(i)){let [a,b]=E[i];if(S.has(a)||S.has(b)){S.add(a);S.add(b)}}return S.size===n};
const usable=(n,E,u,e,term=null)=>{
 const D=new Set(e===null?[]:[e]), aims=term===null?new Set(E[e]):new Set([term]);
 const W=new Set([u]);
 function dfs(v){if(aims.has(v)&&connected(n,E,D))return true;for(let i=0;i<E.length;i++){if(D.has(i))continue;let [a,b]=E[i];let w=v===a?b:v===b?a:-1;if(w<0||W.has(w))continue;D.add(i);W.add(w);if(dfs(w))return true;W.delete(w);D.delete(i)}return false}
 return dfs(u)
};
let tested=0, qcount=0, special=0;
const quotientCase=(k,Q)=>{
 qcount++;
 for(let mode=0;mode<3;mode++){
 const E=Q.map(([a,b],i)=>[2*a+((i+mode+a)%2),2*b+((Math.floor(i/2)+mode+b)%2)]);
 for(let b=0;b<k;b++){const odd=E.flat().filter(v=>v===2*b).length%2;for(let j=0;j<2+odd;j++)E.push([2*b,2*b+1]);E.push([2*b+mode%2,2*b+mode%2]);}
 for(let e=0;e<E.length;e++)for(let u=0;u<2*k;u++){
  const a=usable(2*k,E,u,e);
  const b=e<Q.length?usable(k,Q,u>>1,e):usable(k,Q,u>>1,null,E[e][0]>>1);
  ensure(a===b,{k,Q,mode,E,e,u,a,b});tested++;
 }
 }
};
for(let n=1;n<=5;n++){const all=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)all.push([a,b]);for(let s=0;s<1<<all.length;s++){const qe=all.filter((_,i)=>s>>i&1),deg=Array(n).fill(0);for(const [a,b] of qe){deg[a]++;deg[b]++}if(deg.every(x=>!(x%2))&&connected(n,qe,new Set))quotientCase(n,qe)}}
const bip=Array.from({length:4},(_,j)=>[[0,j+2],[1,j+2]]).flat();quotientCase(6,bip);
for(let n of [4,6,8,10]) {
 const q=Array.from({length:n},(_,j)=>[[0,j+2],[1,j+2]]).flat();
 const e=q.length;const g=[...q,[0,0],[2,2]];
 for(let u=0;u<n+2;u++){
  ensure(usable(n+2,g,u,e)===(u!==1),{n,u,type:'branch'});
  ensure(usable(n+2,g,u,e+1),{n,u,type:'midpoint'});
  ensure(usable(n+2,g,u,0)===(u!==1),{n,u,type:'cross'});
  special+=3
 }
}
console.log(JSON.stringify({qcount,tested,special}));
let rotations=0;
for(let n=3;n<=8;n++)for(let m=3;m<=8;m++)for(let mode=0;mode<12;mode++){
 const k=n+m, E=[], owner=Array.from({length:2*k},(_,v)=>v>>1);
 const incoming=Array.from({length:k},(_,a)=>2*a+((a+mode)%2));
 const local=[];
 for(let a=0;a<k;a++){local[a]=E.length;E.push([2*a,2*a+1],[2*a,2*a+1],[2*a,2*a]);}
 const nextOld=a=>a===n-1?0:a===k-1?n:a+1;
 const cross=[];
 for(let a=0;a<k;a++){cross[a]=E.length;E.push([2*a,2*nextOld(a)]);}
 const addMark=new Set([n-1,k-1]);
 const edited=new Map;
 for(let a=0;a<k;a++){
  const incomingVertex=incoming[a], tail=2*a;
  if(incomingVertex!==tail) edited.set(local[a],[tail,tail]);
  const departure=addMark.has(a)?cross[a]:local[a]+2;
  edited.set(departure,[incoming[(a+1)%k],E[departure][1]]);
 }
 const result=E.map((e,i)=>edited.get(i)||e);
 const degrees=H=>{const v=Array(2*k).fill(0);for(const [x,y] of H){v[x]++;v[y]++;}return v};
 ensure(degrees(E).every((d,i)=>d===degrees(result)[i]&&!(d%2)),{n,m,mode,type:'degree'});
 const de=new Set(edited.keys());
 ensure(connected(2*k,result,new Set),{n,m,mode,type:'global connect'});
 for(let [lo,hi] of [[0,n],[n,k]]) {
  const stable=E.filter(([a,b],i)=>!de.has(i)&&owner[a]>=lo&&owner[a]<hi&&owner[b]>=lo&&owner[b]<hi).map(([a,b])=>[a-2*lo,b-2*lo]);
  ensure(connected(2*(hi-lo),stable,new Set),{n,m,mode,type:'old connect'});
 }
 rotations++;
}
console.log(JSON.stringify({rotations}));