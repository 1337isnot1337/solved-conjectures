'use strict';
const assert=require('node:assert/strict');
let S=513919;
const r=n=>((S=(Math.imul(S,1664525)+1013904223)>>>0)>>>10)%n;
function matches(elig,p,forced){
 const n=elig.length,who=Array(n).fill(-1), cap=p.slice();
 forced.forEach((i,s)=>{if(!elig[s].includes(i))throw Error('bad owner');who[s]=i;cap[i]--;});
 if(cap.some(x=>x<0))return false;
 const tokens=[];cap.forEach((v,i)=>{for(let j=0;j<v;j++)tokens.push(i);});
 if(tokens.length+forced.length!==n)return false;
 const use=Array(n).fill(-1);
 for(let j=0;j<tokens.length;j++){
  const vis=Array(n).fill(false);
  function aug(i){
   for(let s=forced.length;s<n;s++)if(!vis[s]&&elig[s].includes(tokens[i])){
    vis[s]=true;
    if(use[s]<0||aug(use[s])){use[s]=i;return true;}
   }
   return false;
  }
  if(!aug(j))return false;
 }
 return true;
}
let trees=0,cuts=0,certificates=0,exact=0;
for(let trial=0;trial<1250;trial++){
 const q=2+r(10),t=Math.ceil((q-1)/2),par=Array.from({length:q-1},(_,i)=>r(i+1)),orient=[];
 const pending=Array.from({length:q},()=>[]);
 function pair(a,v,b){orient[a-1]=[a,v];orient[b-1]=[v,b];}
 for(let v=q-1;v>=0;v--){
  const C=pending[v];
  while(C.length>=2)pair(C.pop(),v,C.pop());
  if(v===0){if(C.length){const a=C.pop();orient[a-1]=[a,0];}}
  else if(C.length){const a=C.pop();orient[a-1]=[a,v];orient[v-1]=[v,par[v-1]];}
  else pending[par[v-1]].push(v);
 }
 assert(orient.every(Boolean));trees++;
 const clean=orient.map(a=>a.slice()), test=clean.map(a=>a.slice());
 const all=Array.from({length:q},(_,i)=>i),p=all.map(()=>t+r(4));
 p.forEach((x,i)=>{for(let j=t;j<x;j++){clean.push([i]);test.push([i]);}});
 for(let j=1;j<=q*t-(q-1);j++){clean.push(all);test.push(r(4)?all:all.filter(()=>r(3)));}
 if(trial%2===0)for(let j=0;j<q-1;j++)for(const v of all)if(!test[j].includes(v)&&r(5)===0)test[j].push(v);
 let ok=true;
 for(let I=1;I<(1<<q)-1;I++){
  let o=0,i=0,leak=0;
  orient.forEach(([a,b],j)=>{const A=I>>a&1,B=I>>b&1;o+=A&&!B;i+=B&&!A;if(!A&&!B&&test[j].some(v=>I>>v&1))leak++;});
  assert(Math.max(o,i)<=t);
  const supply=test.filter(a=>a.some(v=>I>>v&1)).length;
  const demand=p.reduce((s,w,v)=>s+((I>>v&1)?w:0),0);
  if(leak+Math.max(o,i)>supply-demand)ok=false;
  cuts++;
 }
 const left=orient.map(a=>a[0]),right=orient.map(a=>a[1]);
 assert(matches(clean,p,left)&&matches(clean,p,right));certificates++;
 assert.equal(matches(test,p,left)&&matches(test,p,right),ok);exact++;
}
console.log(JSON.stringify({trees,cuts,certificates,exact}));
