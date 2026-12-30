// Exact scalar 6f both-four cross-block closure. No exterior enumeration.
// Lists all sign assignments up to rearrangement, type masks and binary zero blocks.
const perms=a=>!a.length?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p]));
const s=[1,1,-1,-1],sites=[0,1,2,3];
const assert=(x,m)=>{if(!x)throw Error(m)};
const cycles=perms(sites).filter(p=>{
 let n=0,i=0;do{n++;i=p[i]}while(i!==0&&n<=4);
 return n===4&&sites.every(i=>s[p[p[i]]]===-s[i])
});
assert(cycles.length===4,"four-cycle action count");
const count=m=>sites.reduce((a,i)=>a+(m>>i&1),0);
let stats={};
for(let e=1;e<=3;e++){
 let j=4-e,a=j,n=e,total=0,midOK=0,match=0;
 for(let fmask=0;fmask<16;fmask++)if(count(fmask)===e)
 for(let gmask=0;gmask<16;gmask++)if(count(gmask)===a){
  let D=s.map((x,i)=>s.map((y,k)=>
   (fmask>>i&1)&&(gmask>>k&1)?-x*y:
   (!(fmask>>i&1)&&!(gmask>>k&1))?x*y:0));
  let zeros=[];D.forEach((r,i)=>r.forEach((x,k)=>{if(!x)zeros.push([i,k])}));
  for(let mask=0;mask<1<<zeros.length;mask++){
   total++;
   let C=D.map(r=>r.map(x=>x?(1-x)/2:0));zeros.forEach(([i,k],z)=>C[i][k]=mask>>z&1);
   let Cp=C.map((r,i)=>r.map((x,k)=>x+D[i][k])),M=C.map((r,i)=>r.map((x,k)=>2*x+D[i][k]));
   // 2 times the shared midpoint off-diagonal x. Must be nonzero.
   let z=M[0].reduce((a,x,k)=>a+x*s[k],0);
   if(!z)continue;
   if(!M.every((r,i)=>r.reduce((a,x,k)=>a+x*s[k],0)===z*s[i]))continue;
   if(!sites.every(k=>M.reduce((a,r,i)=>a+r[k]*s[i],0)===z*s[k]))continue;
   midOK++;
   for(let p of cycles)for(let q of cycles)if(C.every((r,i)=>r.every((x,k)=>Cp[p[i]][q[k]]===x)))match++
  }
 }
 stats[e]={total,midOK,match}
}
assert(Object.values(stats).every(x=>x.match===0),"scalar both-four cross match");
console.log(JSON.stringify({cycles,stats},null,2));

