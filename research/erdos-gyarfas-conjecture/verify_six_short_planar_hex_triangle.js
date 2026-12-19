
const es=f=>f.map((u,i)=>[u,f[(i+1)%f.length]]);
const ek=(u,v)=>u<v?u+':'+v:v+':'+u;
const copy=JSON.parse;
const bits=(n)=>Array.from({length:1<<n},(_,j)=>Array.from({length:n},(_,i)=>(j>>i)&1));
let result={};
for(const roots of [[0,1,2],[0,1,3]]){
 const co=u=>+(u>=3),labels=roots.join('');
 const stats={};const bump=k=>stats[k]=(stats[k]??0)+1;result[labels]=stats;
 for(const off of bits(3).map(x=>x.map((b,i)=>co(roots[i])===co(roots[(i+2)%3])?2+2*b:3)).filter((x,i,a)=>a.findIndex(y=>y.join()==x.join())===i))
 for(const dir of bits(3)){
   const p=Array.from({length:18},(_,j)=>j);
   function get(i){if(p[i]!==i)p[i]=get(p[i]);return p[i];}
   function set(i,j){p[get(i)]=get(j);}
   const R={},seamCoords=[];
   for(let i=0;i<3;i++){
     const j=(i+1)%3,r=6*i+off[i],s=6*j;
     const d=dir[i]?1:-1,x=6*i+(off[i]+d+6)%6,y=6*j+(-d+6)%6;
     set(r,s);set(x,y);seamCoords.push([r,x,roots[i]]);
   }
   for(const [r,x,u] of seamCoords)R[get(r)]=u;
   const colors={};let next=20;const map={...R};
   function vid(u,face){
     let q=get(u);
     const sign=co(roots[(face+2)%3])^(u%2);
     if(q in colors&&colors[q]!==sign)throw Error('color mismatch');colors[q]=sign;
     if(!(q in map)){map[q]=next+sign;next+=2;}
     return map[q];
   }
   const F=Array.from({length:3},(_,j)=>Array.from({length:6},(_,i)=>vid(6*j+i,j)));
   if(F.some(f=>new Set(f).size!==6))continue;
   if(F.some((f,i)=>F.slice(i+1).some(g=>{const p=f.filter(u=>g.includes(u));return p.length!==2||!es(f).some(([a,b])=>p.includes(a)&&p.includes(b)&&es(g).some(([c,d])=>c===b&&d===a));})))continue;
   const E=[...new Set(F.flatMap(es).map(([u,v])=>ek(u,v)))],D={};
   for(const e of E){const[u,v]=e.split(':').map(Number);(D[u]??=[]).push(v);(D[v]??=[]).push(u);}
   if(Object.keys(D).some(u=>D[u].length>(u<6?3:3)))continue;
   const M=Array.from({length:6},()=>({}));
   for(const [r,x,u] of seamCoords)for(const v of D[u])M[u][v]=+(v!==map[get(x)]);
   console.log(JSON.stringify({F,M,live:roots}));
   bump('records');
 }
}
require('node:assert/strict').deepEqual(result,{'012':{records:28},'013':{records:12}});
console.error(JSON.stringify(result));
