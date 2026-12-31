// Final mixed-versus-eight profile exact motion exclusion.
function low6(){
const range=n=>Array.from({length:n},(_,i)=>i),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),mv=(A,v)=>A.map(r=>dot(r,v)),mul=(A,B)=>A.map(r=>B[0].map((_,j)=>dot(r,B.map(v=>v[j]))));
let r=[1,1,-1,-1,0,0,0,0,0,0,0],g=[0,0,0,0,1,1,-1,-1,0,0,0],y=[0,0,0,0,0,0,0,0,1,-1,0],vs=[r,g,y],
Q=range(11).map(i=>range(11).map(j=>2*+(i===j)-r[i]*r[j]-g[i]*g[j]));
function* pair(a){if(!a.length){yield [];return}let [v,...b]=a;for(let w of b)if(vs.every(z=>z[v]+z[w]===0))for(let p of pair(b.filter(i=>i!==w)))yield [[v,w],...p]}
let motions=[],total=0;
for(let a=0;a<10;a++)for(let b=a+1;b<10;b++)if(vs.every(z=>z[a]+z[b]===0)){
 for(let pr of pair(range(10).filter(i=>i!==a&&i!==b))){
  for(let j=1;j<4;j++){let k=range(4).filter(i=>i!==0&&i!==j);for(let e of [0,1])for(let f of [0,1])for(let h of [0,1]){
   let c1=[pr[0][0],pr[j][e],pr[0][1],pr[j][1-e]],c2=[pr[k[0]][0],pr[k[1]][f],pr[k[0]][1],pr[k[1]][1-f]],c3=h?[a,b,10]:[a,10,b],P=range(11);
   for(let c of [c1,c2,c3])c.forEach((v,i)=>P[v]=c[(i+1)%c.length]);
   total++;let B=range(11).map(i=>range(11).map(j=>Q[i][P[j]])),K=B.map((row,i)=>row.map((v,j)=>v-B[j][i]));
   // A real skew matrix has rank at most two iff all four-index Pfaffians vanish.
   let ok=true;for(let i=0;i<11;i++)for(let j=i+1;j<11;j++)for(let k=j+1;k<11;k++)for(let l=k+1;l<11;l++)if(K[i][j]*K[k][l]-K[i][k]*K[j][l]+K[i][l]*K[j][k])ok=false;
   if(ok)motions.push({P,K,cs:[c1,c2,c3]})
  }}
 }
}
function unseen(a){
 let A=[[a.L[0],a.L[1],-2,-2],[a.L[2],a.L[3],-2,2],[-1,-2,a.R[0],a.R[1]],[-1,2,a.R[2],a.R[3]]],P=A,rows=[];
 for(let j=1;j<=3;j++){rows.push([P[1][0],P[1][2],P[1][3]]);P=mul(P,A)}
 let w;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
  let [a,b,c]=rows[i],[d,e,f]=rows[j],z=[b*f-c*e,c*d-a*f,a*e-b*d];if(z.some(Boolean))w=z;
 }
 if(!w||rows.some(z=>dot(z,w)))throw Error("Unseen kernel");
 let v=y.map((u,i)=>w[0]*u+w[1]*r[i]+w[2]*g[i]);
 return {w,v};
}
function passes(K,v){let z=mv(K,mv(K,v)),i=v.findIndex(Boolean);return z[i]!==0&&z.every((x,j)=>x*v[i]===z[i]*v[j])}
return {motions,unseen,passes,total}
}
function run(profiles){
 const f=low6(),mixed=profiles.filter(x=>x.m===2&&x.n===4&&x.p===4&&x.q===4);
 if(mixed.length!==52)throw Error("Unexpected mixed input");
 let high=mixed.filter(x=>x.miss.join("")==="0200");
 if(high.length!==32||high.some(x=>Math.abs(x.L[1])!==2||[-1,0].includes(x.R[0])&&[-1,0].includes(x.R[3])))throw Error("High branch geometry");
 let repeated=mixed.filter(x=>x.roots===3);
 if(repeated.length!==4||repeated.some(x=>x.miss.join("")!=="1100"||x.L[1]!==0||x.L[2]!==0||x.R[0]!==x.R[3]))throw Error("Split repeated branch");
 let simple=mixed.filter(x=>x.miss[1]===1&&x.roots===4);
 if(simple.length!==16||f.total!==480||f.motions.length!==192)throw Error("Simple branch or local motion count");
 let results=simple.map(x=>{let {w,v}=f.unseen(x);if(w[0]===0)throw Error("Missing other-source component");return {L:x.L,R:x.R,unseen:w,remaining:f.motions.filter(m=>f.passes(m.K,v)).length}});
 if(results.some(x=>x.remaining))throw Error("Unexpected unseen square-test survivor");
 return {mixed:mixed.length,high:high.length,repeated:repeated.length,simple:simple.length,localMotions:f.total,skewRankAtMostTwo:f.motions.length,remaining:0,results};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path"),raw=fs.readFileSync(path.join(__dirname,"fivec-paired-column-count-filter.js"),"utf8");
 console.log(JSON.stringify(run(require("./four-cycle-paired-profile-filter.js")(raw).survivors),null,2));
}
