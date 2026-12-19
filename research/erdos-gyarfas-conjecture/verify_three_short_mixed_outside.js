
const cap=[[12,2,1,0,9,8],[12,2,3,4],[12,4,5,6],[12,6,7,8]];
const key=(u,v)=>u<v?u+":"+v:v+":"+u;
const edges=f=>f.map((v,i)=>key(v,f[(i+1)%f.length]));
const capGam=new Set(cap.flatMap(edges));
const degs={0:4,10:3,11:3,12:4};
function proper(f,g){
 const p=f.filter(v=>g.includes(v));if(p.length<=1)return true;
 if(p.length!==2)return false;
 const e=key(...p);return edges(f).includes(e)&&edges(g).includes(e);
}
function simpleN(G){
 const d={};for(let e of G)for(let u of e.split(":").map(Number))d[u]=(d[u]??0)+1;
 return Object.entries(d).every(([u,n])=>n<=(degs[u]??3));
}
function witness(se){
 const a={};for(let s of se){const[u,v]=s.split(":").map(Number);(a[u]??=[]).push(v);(a[v]??=[]).push(u);}
 function dfs(v,p){for(const q of a[v]){if(q===p[0]&&(p.length===4||p.length===8||p.length===16))return true;if(q>p[0]&&!p.includes(q)&&p.length<16&&dfs(q,[...p,q]))return true;}return false;}
 return Object.keys(a).some(u=>dfs(+u,[+u]));
}
function solve(H){
 let tally={};let bump=x=>tally[x]=(tally[x]??0)+1;
 const col=Array.from({length:13},(_,j)=>j<=9?j%2:j===10?0:1);
 let E0=new Set([...capGam,key(10,11)]); if(H>=0)E0.add(key(0,11));
 let sample=[];
 function test(F,S,T,graph){
  bump('compressed');const dirs=new Map();
  const x=F.at(-1),z=S.at(-1);
  dirs.set(1,0);dirs.set(9,1);dirs.set(x,1);dirs.set(z,0);
  if(H>=0&&dirs.get(11)!==H)return;
  if(H<0&&dirs.has(11))return;
  const tag=new Map();
  for(const [v,j] of dirs)tag.set("0/"+v,j);
  for(const v of [10,11])tag.set(v+"/"+(21-v),0);
  function variants(u,ret){
    const ps=[...graph].filter(e=>e.split(":").map(Number).includes(u)).map(e=>e.split(":").map(Number).find(v=>v!==u)).filter(v=>v!==(21-u));
    if(ps.length===2)for(const s of [0,1]){tag.set(u+"/"+ps[0],s); tag.set(u+"/"+ps[1],1-s);ret();}
    if(ps.length===1)for(const s of [0,1]){tag.set(u+"/"+ps[0],s);ret();}
    if(ps.length===0)ret();
  }
  for(const j of [10,11])if([...graph].some(e=>e===key(j,12)))throw Error('unexpected cap radial');
  variants(10,()=>variants(11,()=>{
   for(const [L,g] of [[F,10],[S,6],[T,6]]){
    let len=L.length;
    for(let k=0;k<L.length;k++){
     let u=L[k];if(![0,10,11].includes(u))continue;
     const a=tag.get(u+"/"+L[(k+L.length-1)%L.length]),b=tag.get(u+"/"+L[(k+1)%L.length]);
     if(a===undefined||b===undefined)throw Error('missing tag');
     len+=2*(a!==b);
    }
    if(len!==g)return;
   }
   const E=new Set([key(500,502),key(501,502),key(530,532),key(531,532),key(533,535),key(534,535),key(531,534)]);
   const phys=(u,v)=>u===0?500+tag.get(u+"/"+v):u===10?530+tag.get(u+"/"+v):u===11?533+tag.get(u+"/"+v):u;
   for(const e of graph){const[u,v]=e.split(":").map(Number);if(u===12||v===12)continue;E.add(key(phys(u,v),phys(v,u)));}
   bump('physical');
   if(witness(E)){bump('cycle');return;}
   bump('survives');if(sample.length<6)sample.push([F,S,T,[...tag],[...E]]);
  }));
 }
 function extendSlots(used, co, vertices, fn){
   for(let u=0;u<vertices.length;u++)if(vertices[u]===co&&!used.includes(u))fn(u,vertices);
   fn(vertices.length,[...vertices,co]);
 }
 for(const m of [4,6,8]){
  function long(f,vs){
   if(f.length!==m){
    extendSlots(f,f.length%2,vs,(v,ss)=>{if([2,8,9,12].includes(v))return;long([...f,v],ss);});return;
   }
   if(!cap.every(g=>proper(f,g)))return;
   const graph=new Set([...E0,...edges(f)]);if(!simpleN(graph))return;
   const x=f.at(-1);
   extendSlots([0,x,9],1,vs,(z,s1)=>{
    if([12].includes(z))return;
    extendSlots([0,x,z],0,s1,(w,s2)=>{
     const s=[0,x,w,z];
     if(![...cap,f].every(g=>proper(s,g)))return;
     const G2=new Set([...graph,...edges(s)]);if(!simpleN(G2))return;
     extendSlots([0,z,9],0,s2,(u,s3)=>{
      const t=[0,z,u,9];
      if(![...cap,f,s].every(g=>proper(t,g)))return;
      const G3=new Set([...G2,...edges(t)]);if(!simpleN(G3))return;
      test(f,s,t,G3);
     });
    });
   });
  }
  long([0,1],col);
 }
 return {H,tally,sample};
}
const assert=require('node:assert/strict');
const expected=[
 {compressed:80,physical:19,cycle:19},
 {compressed:28},
 {compressed:28,physical:1,cycle:1},
];
for(const [j,i] of [-1,0,1].entries()){
 const row=solve(i);assert.deepEqual(row.tally,expected[j]);assert.equal(row.sample.length,0);console.log(JSON.stringify(row));
}
