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
for(const singleton of [false,true]){
 for(let mirror=0;mirror<2;mirror++){
 const parts=singleton?[[0,1],[2,3],[4,5],[6,7],[8]]:[[0,1],[2,3],[4],[5,6],[7,8]];
 const n=9,U=(1<<n)-1,t=4,sideB=parts[4].reduce((m,v)=>m|bit(v),0),sideA=U^sideB;
 const pm=parts.map(P=>P.reduce((m,v)=>m|bit(v),0));
 let I=parts.reduce((m,P)=>m|P.reduce((x,v,j)=>x|((P.length>1&&j===(mirror?1:0))?bit(v):0),0),0);
 const J=U^I,ref=Array(n).fill(0),E=[],S=[],chosen=[];
 const owner=m=>31-Math.clz32(m&-m);
 function add(a,b,owned,fixed){
  const e=a|b,j=E.length;A(e&bit(owned));E.push(e);ref[owned]++;S.push(fixed?[a,b]:[e,e]);if(fixed)chosen.push(j);
 }
 function fixed(a,b){
  const s=singleton?I:chosen.length<t?I:J;
  add(a,b,owner((a|b)&s),true);
 }
 for(const P of parts)if(P.length===2)fixed(bit(P[0]),bit(P[1]));
 for(let k=0;k<3;k++){
   let a=pm[k]&(k===2&&!singleton?J:I),b=0;
   for(let w=0;w<3;w++)if(k!==w)b|=pm[w]&(k===2&&!singleton?I:J);
   fixed(a,b);
 }
 fixed((pm[0]|pm[1])&I,pm[3]&J);
 A.equal(chosen.length,8);
 if(!singleton){
   for(let u=0;u<n;u++)for(let j=0;j<t+1;j++)add(bit(u)&I?I:J,0,u,false);
 }else{
   for(let u=0;u<n;u++)for(let j=0;j<t+1;j++)add(bit(u)&I?U:J,0,u,false);
   for(let j=0;j<t;j++)add(U,0,owner(J),false);
 }
 const cuts=[];
 for(let X=1;X<U;X++){
   const p=ref.reduce((s,x,v)=>s+((X&bit(v))?x:0),0);
   const slack=2*(E.filter(mask=>mask&X).length-p);
   const loss=chosen.filter(j=>Boolean(S[j][0]&X)!==Boolean(S[j][1]&X)).length;
   A(slack>=2*t&&slack>=loss);
   if(slack===loss)cuts.push(X);
 }
 A(cuts.includes(I));
 if(!singleton)A.deepEqual(cuts.sort((a,b)=>a-b),[I,J].sort((a,b)=>a-b));
 else A(cuts.every(X=>!(X&sideB)));
 const g=E.findIndex((e,j)=>!chosen.includes(j)&&(e&sideA)&&(e&sideB)&&
           cuts.every(X=>Boolean(e&sideA&X)===Boolean(e&sideB&X)));
 A(g>=0); S[g]=[E[g]&sideA,E[g]&sideB];
 const M=matching(n,S.flat(),ref); A(M);
 const p=Array.from({length:n},(_,v)=>v);
 function root(v){while(p[v]!==v)v=p[v];return v;}
 for(let j=0;j<E.length;j++)p[root(M[2*j])]=root(M[2*j+1]);
 A(p.every((_,v)=>root(v)===root(0)));
 }
}
console.log('One ternary bridge: four five-part full-width examples; complementary tight families and unseen singleton bridges verified by actual seat matchings.');
