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
let tests=0;
for(let t=4;t<=7;t++)for(let mirrored=0;mirrored<2;mirrored++){
 const n=2*t+1,U=(1<<n)-1,groups=[[0,1],[2,3],[4,5],Array.from({length:n-6},(_,i)=>i+6)];
 const M=groups.map(P=>P.reduce((s,v)=>s|bit(v),0)), D=M[3];
 const I=groups.reduce((s,P)=>s|P.filter((_,i)=>i%2===mirrored).reduce((z,v)=>z|bit(v),0),0),J=U^I;
 const demand=Array(n).fill(0), G=[], S=[], internal=[], triples=[];
 function owner(mask){return 31-Math.clz32(mask&-mask);}
 function add(E,o,p){A(E&bit(o));const j=G.length;G.push(E);S.push(p||[E,E]);demand[o]++;return j;}
 let across=0;
 for(const P of groups)for(let j=1;j<P.length;j++){
  const u=P[j-1],v=P[j],E=bit(u)|bit(v),side=across++<t?I:J;
  internal.push(add(E,owner(E&side),[bit(u),bit(v)]));
 }
 for(let j=0;j<3;j++){const side=across++<t?I:J;add(U,owner(side));}
 A.equal(across,2*t);
 for(let j=0;j<3;j++)triples.push(add(J&~D,owner(J&~D)));
 for(let u=0;u<n;u++)for(let j=0;j<t+1;j++)add(I&bit(u)?I:J,u);
 const reps=new Map();
 for(let X=1;X<U;X++){
  const req=demand.reduce((a,x,v)=>a+((X&bit(v))?x:0),0);
  const s=G.filter(z=>z&X).length-req-t;
  A(s>=0);
  if(s===0&&internal.every(j=>Number(!!(S[j][0]&X))+Number(!!(S[j][1]&X))===1)){
   const sig=internal.map(j=>Number(!!(S[j][0]&X))).join('');
   reps.set(sig,(reps.get(sig)??U)&X);
  }
 }
 A.deepEqual([...reps.values()].sort((a,b)=>a-b),[I,J].sort((a,b)=>a-b));
 const ds=triples[0],a=[0,1,2].find(k=>G[ds]&J&M[k]);
 const other=[0,1,2].filter(k=>k!==a);
 [a,...other].forEach((k,i)=>{const j=triples[i];S[j]=[G[j]&M[k],G[j]&(U^M[k])];});
 const bridge=G.findIndex(x=>(x&I&D)&&(x&I&(U^D)));A(bridge>=0);
 S[bridge]=[G[bridge]&D,G[bridge]&(U^D)];
 const X=matching(n,S.flat(),demand);A(X);
 const parents=Array.from({length:n},(_,i)=>i);
 function root(v){while(parents[v]!==v)v=parents[v];return v;}
 for(let j=0;j<G.length;j++)parents[root(X[2*j])]=root(X[2*j+1]);
 A(parents.every((_,v)=>root(v)===root(0)));tests++;
}
console.log('Full-width four-part bridges: '+tests+' complementary tight-signature constructions verified through literal Hall and connected seat matching.');
