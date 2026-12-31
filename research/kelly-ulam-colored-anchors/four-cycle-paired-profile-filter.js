// Exact four-type unbalanced cycle necessary midpoint profiles.
// Usage: node four-cycle-paired-profile-filter.js
// Previous local certificate provides exact signed-motion, induced-graph,
// degree-order and exterior multiplicity constraint routines.
function run(raw){
 const pre=raw.slice(0,raw.indexOf("let lr=")),post=raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="));
 const f=new Function(pre+post+"return {actionGeneral,feasibleSide};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],
 ac=f.actionGeneral(rows,16,[[4,0],[0,4]]),tab=[];
 for(let n1 of [2,4])for(let n2 of [2,4]){
  if(n1===2&&n2===2)continue;
  let cols=[];
  for(let j of [0,1])for(let s of [-1,1])for(let rep=0;rep<(j===0?n1:n2)/2;rep++){
   let delta=[s,j===0?s:-s],v=rows.reduce((a,r,i)=>a+(1-r[0]*delta[0]-r[1]*delta[1])/2*2**i,0);
   cols.push({j,delta,v})
  }
  for(let qs of [[true,false],[false,true],[true,true]]){
   let mats=[...ac.byMat.keys()].filter(mat=>f.feasibleSide(ac,mat,cols,qs));
   if(mats.length!==(qs.every(Boolean)?n1===4&&n2===4?8:0:24))throw Error("Unexpected paired column table");
   tab.push({n1,n2,qs,mats});
  }
 }
 function spec(){
// Exact finite structural reduction for nonscalar 5c. Not graph-order enumeration.
// All sizes follow from the analytic support bounds. Outside vertices are arbitrary.
const range=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i);
const perms=a=>a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p])):[[]];
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const mv=(A,v)=>A.map(r=>dot(r,v));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
const eye=n=>range(0,n-1).map(i=>range(0,n-1).map(j=>+(i===j)));
function rank(A){
 A=A.map(r=>r.map(BigInt));let k=0;
 for(let j=0;j<A[0].length;j++){
  let p=A.findIndex((r,i)=>i>=k&&r[j]!==0n);if(p<0)continue;
  [A[k],A[p]]=[A[p],A[k]];
  for(let i=k+1;i<A.length;i++){let t=A[i][j],u=A[k][j];if(t)A[i]=A[i].map((x,l)=>u*x-t*A[k][l]);}k++;
 }return k
}

function infos(m,n,p,q,a,b,c,d,e,f,g,h){
 let A=[[a,b,-p/2,-q/2],[c,d,-p/2,q/2],[-m/2,-n/2,e,f],[-m/2,n/2,g,h]];
 // beware matrix columns input: cross A rowL1 colR1=-p/2 and rowL2 colR1=-p/2 yes
 let X=eye(4),P=[];for(let i=0;i<4;i++){P.push(X);X=mul(A,X)}
 let roots=rank(P.map(x=>x.flat())),vis=eye(4).map(v=>rank(P.map(X=>mv(X,v))));
 return {roots,vis,miss:vis.map(v=>roots-v)}
}
function blocks(m,n){let out=[];for(let a of range(-m/2,m/2-1))for(let d of range(-n/2,n/2-1))for(let b of range(-n/2,n/2))for(let c of range(-m/2,m/2))if(m*b===n*c)out.push([a,b,c,d]);return out}
return {infos,blocks};
 }
 const sf=spec(),out=[],counts=[];
 for(let [m,n] of [[2,4],[4,4]])for(let [p,q] of [[2,4],[4,4]]){
  let before=0,afterLow=0,afterHigh=0;
  function pass(L,R,ls,rs,high){
   let ql=ls.map((z,i)=>z===0||z===1&&[n,m][i]===4),qr=rs.map((z,i)=>z===0||z===1&&[q,p][i]===4);
   if(high&&ls.every(z=>z===2))ql=[true,true];
   if(high&&rs.every(z=>z===2))qr=[true,true];
   if(p===4&&q===4&&ql.some(Boolean)&&!tab.find(z=>z.n1===m&&z.n2===n&&z.qs.join()==ql.join()).mats.includes(R.join(",")))return false;
   if(m===4&&n===4&&qr.some(Boolean)&&!tab.find(z=>z.n1===p&&z.n2===q&&z.qs.join()==qr.join()).mats.includes(L.join(",")))return false;
   return true;
  }
  for(let L of sf.blocks(m,n))for(let R of sf.blocks(p,q)){
   let v=sf.infos(m,n,p,q,...L,...R);before++;
   // Invertible cross coupling ensures at most two unseen simple roots.
   if(v.miss.some(x=>x<0||x>2))throw Error("Invalid visibility count");
   let ls=v.miss.slice(0,2),rs=v.miss.slice(2);
   if(!pass(L,R,ls,rs,false))continue;afterLow++;
   if(!pass(L,R,ls,rs,true))continue;afterHigh++;
   out.push({m,n,p,q,L,R,...v})
  }
  counts.push({m,n,p,q,before,afterLow,afterHigh});
 }
 if(counts.map(x=>x.afterHigh).join()!=="576,52,52,64"||counts.map(x=>x.afterLow).join()!=="576,206,206,336")throw Error("Unexpected profile counts");
 return {counts,tab,survivors:out};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,"fivec-paired-column-count-filter.js"),"utf8")),null,2));
}
