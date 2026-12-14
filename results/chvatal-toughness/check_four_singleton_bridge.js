'use strict';
const A=require('node:assert/strict');
function matching(n,profiles,quotas){
 const clones=[];
 quotas.forEach((p,v)=>{for(let k=0;k<2*p;k++)clones.push(v);});
 const owner=clones.map(()=>-1);
 function augment(i,seen){
  for(let j=0;j<clones.length;j++)if((profiles[i]&(1<<clones[j]))&&!seen[j]){
   seen[j]=true;
   if(owner[j]===-1||augment(owner[j],seen)){owner[j]=i;return true;}
  }
  return false;
 }
 for(let i=0;i<profiles.length;i++)if(!augment(i,owner.map(()=>false)))return null;
 const out=profiles.map(()=>-1);
 owner.forEach((i,j)=>out[i]=clones[j]);
 return out;
}

const bit=v=>1<<v;
for(let t=4;t<=7;t++)for(let mir=0;mir<2;mir++){
 const n=2*t+1,U=(1<<n)-1,d=n-1,c=n-2;
 const As=[0,1,2],Bs=Array.from({length:n-5},(_,i)=>i+3);
 const P=[As,Bs,[c]], Z=P.map(L=>L.reduce((s,v)=>s|bit(v),0));
 const I0=P.slice(0,2).reduce((s,L)=>s|L.reduce((z,v,i)=>z|(i%2===mir?bit(v):0),0),0),J0=U^I0;
 const slots=[],pf=[],demand=Array(n).fill(0),F=[],T=[];
 function owner(m){return 31-Math.clz32(m&-m);}
 function add(E,v,p){A(E&bit(v));const j=slots.length;slots.push(E);pf.push(p||[E,E]);demand[v]++;return j;}
 for(const L of P)for(let i=1;i<L.length;i++){
  const a=bit(L[i-1]),b=bit(L[i]);F.push(add(a|b,owner((a|b)&I0),[a,b]));
 }
 for(let j=0;j<3;j++){
  const mask=bit(owner(Z[0]&I0))|bit(owner(Z[1]&J0))|bit(c);
  T.push(add(mask,owner(mask&I0)));
 }
 const red=add(bit(owner(Z[0]&I0))|bit(owner(Z[1]&I0))|bit(d),owner(I0));
 let blue=-1;
 for(let v=0;v<n;v++)for(let j=0;j<t+1;j++){
  const x=add(I0&bit(v)?U:J0,v);
  if(v===d&&j===0)blue=x;
 }
 for(let i=0;i<t;i++)add(U,d);
 const crit=[];
 for(let z=1;z<U;z++){
  const req=demand.reduce((s,p,v)=>s+((z&bit(v))?p:0),0), sur=slots.filter(E=>E&z).length-req;
  A(sur>=t);
  if(sur===t&&F.every(j=>Number(!!(pf[j][0]&z))+Number(!!(pf[j][1]&z))===1))crit.push(z);
 }
 A.deepEqual(crit,[I0]);
 // Red isolates part A, one ABC-only slot isolates B and saves on the
 // complementary color, the other isolates C. Blue is unseen from I0.
 pf[red]=[slots[red]&Z[0],slots[red]&Z[1]];
 pf[T[0]]=[slots[T[0]]&Z[1],slots[T[0]]&(U^Z[1])];
 pf[T[1]]=[slots[T[1]]&Z[2],slots[T[1]]&(U^Z[2])];
 pf[blue]=[bit(d),slots[blue]&~bit(d)];
 for(let z=1;z<U;z++){
  const req=demand.reduce((s,p,v)=>s+((z&bit(v))?p:0),0);
  A(pf.flat().filter(E=>E&z).length>=2*req);
 }
 const M=matching(n,pf.flat(),demand);A(M);
 const parent=Array.from({length:n},(_,v)=>v);
 function root(v){while(parent[v]!==v)v=parent[v];return v;}
 for(let j=0;j<slots.length;j++)parent[root(M[2*j])]=root(M[2*j+1]);
 A(parent.every((_,v)=>root(v)===root(0)));
}
console.log('Singleton fourth part: eight red/blue full-width repairs verified with literal Hall and actual connected seat matching.');
