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

let seed=968132;
function pick(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
const bit=v=>1<<v;
let tests=0, criticalCount=0, hierarchyCount=0, twoSig=0, reserves=0;
function one(sizes,plant,deep,forcedT){
 const n=sizes.reduce((a,b)=>a+b,0), U=(1<<n)-1, t=forcedT||Math.ceil((n-1)/2);
 const part=[], G=[], seats=[], internal=[], cross=[], demand=Array(n).fill(0);
 for(let i=0,j=0;i<3;i++){part.push(Array.from({length:sizes[i]},()=>j++));}
 const pm=part.map(L=>L.reduce((m,v)=>m|bit(v),0));
 const I0=part.reduce((m,L)=>m|(L.length===1?0:L.filter((_,i)=>i%2===0).reduce((u,v)=>u|bit(v),0)),0);
 function slot(mask,owner,prof,crossing=false){
  A(mask&bit(owner));const i=G.length;
  G.push(mask);seats.push(prof||[mask,mask]);demand[owner]++;
  if(crossing)cross.push(i);
  return i;
 }
 function inner(L){
  if(L.length<2)return;
  if(!deep||plant){
   for(let j=1;j<L.length;j++){
    const u=L[j-1],v=L[j],a=bit(u),b=bit(v);
    internal.push(slot(a|b,plant?((a&I0)?u:v):(pick(2)?u:v),[a,b]));
   }
   return;
  }
  const j=1+pick(L.length-1),P=L.slice(0,j),Q=L.slice(j);
  inner(P);inner(Q);
  const u=P[pick(P.length)],v=Q[pick(Q.length)];
  let a=bit(u),b=bit(v);
  for(const w of P)if(pick(2))a|=bit(w);
  for(const w of Q)if(pick(2))b|=bit(w);
  hierarchyCount+=Number((a|b)!==(bit(u)|bit(v)));
  internal.push(slot(a|b,pick(2)?u:v,[a,b]));
 }
 part.forEach(inner);
 if(plant){
   A(I0&&pm.every(m=>m&(U^I0)));
   for(let u=0;u<n;u++)for(let j=0;j<t;j++)slot(I0&bit(u)?U:U^I0,u,null,true);
   let v=0;while(I0&bit(v))v++;
   for(let j=0;j<t;j++)slot(U,v,null,true);
 }else{
   for(let u=0;u<n;u++){
     let E=bit(u)|bit((u+1)%n);
     for(const P of part)E|=bit(P[pick(P.length)]);
     for(let v=0;v<n;v++)if(pick(5)===0)E|=bit(v);
     for(let j=0;j<t;j++)slot(E,u,null,true);
   }
 }
 const C=[], r=sizes.filter(x=>x>1).length;
 for(let I=1;I<U;I++){
  const p=demand.reduce((s,x,j)=>s+((I&bit(j))?x:0),0);
  const sur=G.filter(x=>x&I).length-p;
  A(sur>=t);
  if(sur===t)reserves++;
  if(sur===t && internal.every(j=>Number(!!(seats[j][0]&I))+Number(!!(seats[j][1]&I))===1))C.push(I);
 }
 if(plant)A(C.includes(I0));
 criticalCount+=C.length;
 if(r===0){
  for(let j=0;j<3;j++)seats[cross[j]]=[bit(j),bit((j+1)%3)];
 }else if(n<=2*t){
  for(let i=0;i<3;i++)seats[cross[i]]=[G[cross[i]]&pm[i],G[cross[i]]&(U^pm[i])];
 }else if(r===1){
  const a=sizes.findIndex(x=>x>1),others=[0,1,2].filter(i=>i!==a);
  for(let j=0;j<2;j++)seats[cross[j]]=[G[cross[j]]&pm[a],pm[others[j]]];
 }else{
  const reps=new Map();
  for(const I of C){
   const sig=internal.map(j=>Number(!!(seats[j][0]&I))).join('');
   reps.set(sig,(reps.get(sig)??U)&I);
  }
  A(reps.size<=2);
  if(reps.size===2)twoSig++;
  A([...reps.values()].every(I=>C.includes(I)));
  const used=new Map(),uniq=new Set();
  for(const I of reps.values()){
   const elig=cross.filter(j=>pm.filter(m=>m&G[j]&I).length>=2);A(elig.length>=t);
   const j=elig.find(j=>!used.has(j)),a=pm.findIndex((m,i)=>!uniq.has(i)&&(m&G[j]&I));
   A(j!==undefined&&a>=0); used.set(j,a);uniq.add(a);
  }
  for(let a=0;a<3;a++)if(!uniq.has(a))used.set(cross.find(j=>!used.has(j)),a);
  A.equal(used.size,3);
  for(const [j,a] of used)seats[j]=[G[j]&pm[a],G[j]&(U^pm[a])];
 }
 const flat=seats.flat(), result=matching(n,flat,demand);A(result,JSON.stringify({sizes,t,C}));
 const p=Array.from({length:n},(_,j)=>j);
 function root(v){while(p[v]!==v)v=p[v];return v;}
 for(let j=0;j<G.length;j++){
  const [u,v]=result.slice(2*j,2*j+2);A((seats[j][0]&bit(u))&&(seats[j][1]&bit(v)));
  p[root(u)]=root(v);
 }
 A(p.every((_,j)=>root(j)===root(0)));
 tests++;
}
for(let i=0;i<325;i++){
 const n=3+pick(8), sizes=[1,1,1];for(let j=3;j<n;j++)sizes[pick(3)]++;
 one(sizes,false,true);
}
for(const sizes of [[3,1,1],[2,2,1],[2,2,3],[2,3,4],[4,4,3],[5,3,1],[1,5,1]])one(sizes,true,false);
one([3,2,2],false,true,4);
A(criticalCount>0&&hierarchyCount>0);
console.log('Three terminal parts: '+tests+' seat-matching replays; '+criticalCount+' critical cuts, '+twoSig+' two-signature instances, '+hierarchyCount+' nested non-dedicated merges, '+reserves+' tight cuts.');

function twoSignatures(n,part){
 const t=(n-1)/2,U=(1<<n)-1,pm=part.map(P=>P.reduce((m,v)=>m|bit(v),0));
 const I=part.reduce((m,P)=>m|P.filter((_,j)=>j%2===0&&P.length>1).reduce((z,v)=>z|bit(v),0),0);
 const C=part.find(P=>P.length===1)?.[0], J=(U^I)&~(C===undefined?0:bit(C));
 const G=[],P=[],d=Array(n).fill(0),intern=[],cross=[];
 function add(E,u,S){A(E&bit(u));const j=G.length;G.push(E);P.push(S||[E,E]);d[u]++;return j;}
 let i=0;
 for(const L of part)for(let k=1;k<L.length;k++){
  const u=L[k-1],v=L[k],want=i++%2===0?I:J;
  intern.push(add(bit(u)|bit(v),(bit(u)&want)?u:v,[bit(u),bit(v)]));
 }
 if(C===undefined){
  cross.push(add(U,part[0][0]),add(U,part[0][1]));
  for(let v=0;v<n;v++)for(let k=0;k<t;k++)cross.push(add(bit(v)&I?I:J,v));
 }else{
  for(let v=0;v<n;v++)if(v!==C)for(let k=0;k<t;k++)cross.push(add((bit(v)&I?I:J)|bit(C),v));
  cross.push(add(I|bit(C),C),add(J|bit(C),C));
 }
 const crit=[];
 for(let z=1;z<U;z++){
  const s=G.filter(E=>E&z).length-d.reduce((sum,x,v)=>sum+((bit(v)&z)?x:0),0);
  A(s>=t);
  if(s===t&&intern.every(j=>Number(!!(P[j][0]&z))+Number(!!(P[j][1]&z))===1))crit.push(z);
 }
 A(crit.includes(I)&&crit.includes(J));
 const Is=cross.find(j=>pm.filter(m=>m&G[j]&I).length>=2);
 const Js=cross.find(j=>j!==Is&&pm.filter(m=>m&G[j]&J).length>=2);
 const ai=pm.findIndex(m=>m&G[Is]&I), aj=pm.findIndex((m,z)=>z!==ai&&(m&G[Js]&J));
 const Z=cross.find(j=>j!==Is&&j!==Js), zz=3-ai-aj;
 for(const [j,i] of [[Is,ai],[Js,aj],[Z,zz]])P[j]=[G[j]&pm[i],G[j]&(U^pm[i])];
 A(matching(n,P.flat(),d));
}
twoSignatures(7,[[0,1],[2,3],[4,5,6]]);
twoSignatures(5,[[0,1],[2,3],[4]]);
console.log('Two-signature critical-cut cases replayed for complementary and proper-union alternating families.');
