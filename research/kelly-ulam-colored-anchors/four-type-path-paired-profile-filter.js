// Exact necessary midpoint profile filter for four-type path, at least one all-four shore.
function run(raw){
 const pre=raw.slice(0,raw.indexOf("let lr=")),post=raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="));
 const f=new Function(pre+post+"return {actionGeneral,feasibleSide,orderedLeafCols,rank,mul,mv,eye};")();
 const range=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i);
 const rows=(m,n)=>[...range(1,m).map(i=>[i<=m/2?1:-1,0]),...range(1,n).map(i=>[0,i<=n/2?1:-1])];
 const ac=f.actionGeneral(rows(4,4),16,[[4,0],[0,4]]);
 function blocks(m,n){let out=[];for(let a of range(-m/2,m/2-1))for(let d of range(-n/2,n/2-1))for(let b of range(-n/2,n/2))for(let c of range(-m/2,m/2))if(m*b===n*c)out.push([a,b,c,d]);return out}
 function spec(m,n,p,q,L,R){
  const [a,b,c,d]=L,[e,g,h,k]=R;
  const A=[[a,b,-p/2,-q/2],[c,d,-p/2,0],[-m/2,-n/2,e,g],[-m/2,0,h,k]];
  let X=f.eye(4),P=[];for(let i=0;i<4;i++){P.push(X);X=f.mul(A,X)}
  let roots=f.rank(P.map(x=>x.flat())),vis=f.eye(4).map(v=>f.rank(P.map(X=>f.mv(X,v))));
  let full=range(0,3).map(i=>range(i<2?2:0,i<2?3:1).every(j=>P.some(X=>X[j][i]!==0)));
  return {roots,miss:vis.map(v=>roots-v),full};
 }
 function cfg(m,n,p,q){
  const rr=rows(p,q),lr=rows(m,n);
  const internal=range(1,m).map(i=>{let s=i<=m/2?1:-1;return {j:0,delta:[s,s],v:rr.reduce((w,r,k)=>w+(1-s*(r[0]+r[1]))/2*2**k,0)}});
  let seen=new Map();
  for(let e of f.orderedLeafCols(rr,0,n)){
   // orderedLeafCols labels active target axis; the source here is the endpoint (type 1).
   let rc=[...internal,...e.map(c=>({...c,j:1}))];
   let lc=rr.map((r,i)=>({v:rc.reduce((s,c,j)=>s+((c.v>>i&1)*2**j),0),j:i<p?0:1,delta:i<p?[r[0],r[0]]:[r[1],0]}));
   let key=rc.map(c=>c.v).join(",");
   seen.set(key,{rc,lc});
  }
  return [...seen.values()]
 }
 let cache=new Map(),checks=0,counts=[],survivors=[];
 function pass(mat,cols,qs){
  if(!qs.some(Boolean))return true;
  let key=[mat.join(","),qs.map(Number).join(""),...cols.map(c=>[c.v,c.j,c.delta.join(",")].join(":")).sort()].join("|");
  if(!cache.has(key)){cache.set(key,f.feasibleSide(ac,mat.join(","),cols,qs));checks++}
  return cache.get(key);
 }
 for(let [m,n,p,q] of [[4,4,4,4],[2,4,4,4],[4,2,4,4]]){
  let conf=cfg(m,n,p,q),before=0,after=0,patterns={};
  for(let L of blocks(m,n))for(let R of blocks(p,q)){
   let v=spec(m,n,p,q,L,R);before++;
   if(v.miss.some(x=>x<0||x>2))throw Error("visibility");
   const ql=v.miss.slice(0,2).map((b,i)=>v.full[i]&&(b===0||b===1&&[n,m][i]===4));
   const qr=v.miss.slice(2).map((b,i)=>m===4&&n===4&&v.full[i+2]&&(b===0||b===1&&[q,p][i]===4));
   let good=false;
   for(let c of conf)if(pass(R,c.rc,ql)&&pass(L,c.lc,qr)){good=true;break}
   if(good){after++;survivors.push({m,n,p,q,L,R,...v,ql,qr});let key=v.miss.join("")+":"+v.full.map(Number).join("");patterns[key]=(patterns[key]||0)+1}
  }
  counts.push({m,n,p,q,configs:conf.length,before,after,patterns});
 }
 if(counts.map(x=>x.after).join()!=="2,100,96")throw Error("Unexpected path profile counts");
 return {counts,checks,survivors};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,"fivec-paired-column-count-filter.js"),"utf8")),null,2));
}
