'use strict';
const assert=require('node:assert/strict');
let seed=905792;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%n;}
const C=[[[0,1],[0,1],[0,1]],[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]];
for(let h=4;h<=8;h++) C.push(Array.from({length:h},(_,a)=>Array.from({length:h-a-1},(_,i)=>[a,a+i+1])).flat());
for(let n=3;n<=8;n++){
 const prism=[];for(let a=0;a<n;a++){prism.push([a,(a+1)%n]);prism.push([n+a,n+(a+1)%n]);prism.push([a,n+a]);}
 C.push(prism);
}
let profiles=0,pairs=0,masks=0,covered=0,arithmetic=0,exactCases=0,arithSatisfying=0;
for(const core of C) for(let rep=0;rep<36;rep++){
 const h=1+Math.max(...core.flat()),m=core.length; let n=h;
 const ch=core.map(([a,b])=>{let p=[a];for(let k=rnd(5);k>0;k--)p.push(n++);p.push(b);return p;});
 const R=ch.flatMap((p,i)=>p.slice(1).map((v,j)=>[p[j],v,i]));
 if(new Set(R.map(([a,b])=>[a,b].sort((x,y)=>x-y).join(','))).size!==R.length)continue;
 const d=ch.filter(p=>p.length===2).length,J=n-h,s=J-m+d, e=2*m-3*h;
 const deg=Array(n).fill(0);
 for(const [a,b] of R){deg[a]++;deg[b]++;}
 ++profiles;
 for(let sample=0;sample<40;sample++){
  const a=rnd(R.length), b=rnd(R.length); if(R[a][2]===R[b][2])continue;
  const adj=Array.from({length:n},()=>[]);
  R.forEach(([x,y],i)=>{if(i!==a&&i!==b){adj[x].push(y);adj[y].push(x);}});
  const seen=new Set([0]),queue=[0];
  for(let i=0;i<queue.length;i++) for(const v of adj[queue[i]])if(!seen.has(v)){seen.add(v);queue.push(v);}
  assert.equal(seen.size,n);++pairs;
 }
 for(let sample=0;sample<130;sample++){
  const p=10+rnd(75),K=deg.map(()=>rnd(100)<p),Z=K.slice(0,h);
  for(const path of ch)if(path.length>=3){if(K[path[1]])Z[path[0]]=true;if(K[path.at(-2)])Z[path.at(-1)]=true;}
  let kappa=0;for(const [a,b] of core)if(Z[a]!==Z[b])kappa++;
  const M=R.filter(([a,b])=>!K[a]&&!K[b]&&(a>=h||!Z[a])&&(b>=h||!Z[b])&&rnd(100)<86);
  const y=K.slice(h).filter(Boolean).length,x=M.filter(([a,b])=>a>=h&&b>=h).length;
  const internalCore=core.filter(([a,b])=>Z[a]&&Z[b]).length;
  assert(y+x<=internalCore+s); masks++;
  if(!Z.some(Boolean)||Z.every(Boolean))continue;
  assert(kappa>=3); covered++;
  const assigned=Array(h).fill(0);
  for(const [a,b] of M)if(a<h||b<h)assigned[a<h?a:b]++;
  const t=Math.floor(deg.reduce((sum,d,v)=>sum+(K[v]?d:0),0)/2),u=rnd(6),beta=rnd(u+1);
  const P=R.length+u,sigma=2*t-n-u;
  if(sigma<0||s>=t-u+beta||M.length<t-u+beta)continue;
  let eZ=0,eB=0,bDeg=0;
  for(let v=0;v<h;v++){
   if(Z[v]) eZ+=deg[v]-3;
   if(assigned[v]>=2){assert(!Z[v]);eB+=deg[v]-3;bDeg+=deg[v];}
  }
  const F=R.filter(([a,b])=>K[a]||K[b]).length,eta=F-t;
  assert(eta>=1);
  if(K.slice(0,h).some(Boolean)||s<=t-2)assert(eta>=2);
  if(2*t+bDeg+2*F<=2*P){
   assert(2*(2*d-s+2*x+e+eZ+eB)>=2*(4*eta+3*beta-u+6*sigma)+kappa);
   assert(2*d+s+2*e>=4*eta+2+3*beta-u+6*sigma); exactCases++;
  }
 }
}
for(let i=0;i<180000;i++){
 const h=2+rnd(80),X=rnd(17),E=(h+X)%2+X,m=(3*h+E)/2,d=rnd(m+1),s=rnd(22),J=m-d+s,u=rnd(25),sigma=(h+J+u)%2+2*rnd(4);
 const t=(h+J+u+sigma)/2,b=Math.ceil(u/3);
 if(s>=t-u+b||u>=t)continue;
 const E_Z=rnd(E+1),E_B=rnd(E-E_Z+1),x=rnd(s+1),k=3+rnd(5),eta=1+rnd(9);
 // Ceiling used only for the last step; earlier values are exact in eighths.
 const rich8=8*t-6*h-6*(u-b)+k-2*s-4*x-2*(E_Z+E_B);
 if(8*(2*t+eta)+rich8<=8*(m+J+u)){
  ++arithSatisfying;
  assert(2*(2*d-s+2*x+E+E_Z+E_B)>=2*(4*eta+3*b-u+6*sigma)+k);
  assert(2*d+s+2*E>=4*eta+2+3*b-u+6*sigma);
 }
 ++arithmetic;
}
assert(arithSatisfying>1000);
console.log(JSON.stringify({profiles,pairs,masks,covered,arithmetic,arithSatisfying,exactCases}));
