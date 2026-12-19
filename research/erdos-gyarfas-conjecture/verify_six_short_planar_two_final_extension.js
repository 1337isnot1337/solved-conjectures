const fs=require('node:fs');const inp=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').filter(Boolean).map(JSON.parse).filter(x=>x.F);const result={};
function test(record){

const R=[0,1,2,3,4,5], I=new Set(record.I),pairs=record.pairs,cub=new Set(pairs.flat()),deg=u=>cub.has(u)?3:4, GC=[0,0,0,1,1,1];
const P=A=>A.length===0?[[]]:A.flatMap((v,i)=>P(A.filter((w,j)=>j!==i)).map(q=>[v,...q]));
const es=f=>f.map((v,i)=>[v,f[(i+1)%f.length]]);
const ek=(u,v)=>u<v?u+":"+v:v+":"+u;
const F0=record.F, target=record.M;
const nv=Math.max(...F0.flat())+1; const col0=new Array(nv);for(const u of [...R,...F0.flat()])col0[u]=u<6?GC[u]:u%2;
const E0=[...new Set([...F0.flatMap(es).map(([u,v])=>ek(u,v)),...pairs.map(([u,v])=>ek(u,v))])];
function adj(E){const D={};for(const e of E){const[u,v]=e.split(':').map(Number);(D[u]??=[]).push(v);(D[v]??=[]).push(u);}return D;}
const D0=adj(E0);
function pcycle(E,pos){
 const a={};const link=(u,v)=>{(a[u]??=[]).push(v);(a[v]??=[]).push(u)};
 const phys=(u,v)=>{if(u>=6)return u;const k=pos[u].indexOf(v);if(k<0)throw Error('missing branch slot');return 200+3*u+2*bits[u][k];};
 for(let u=0;u<6;u++){link(200+3*u,201+3*u);link(201+3*u,202+3*u);}
 for(const e of E){const[u,v]=e.split(':').map(Number);link(phys(u,v),phys(v,u));}
 for(const [u,v] of pairs)link(202+3*u,202+3*v);
 function go(p){for(const w of a[p.at(-1)]){if(w===p[0]&&[4,8,16].includes(p.length))return true;if(w>p[0]&&!p.includes(w)&&p.length<16&&go([...p,w]))return true;}return false;}
 return Object.keys(a).some(u=>go([+u]));
}
const slots=[],bits=[],O=[];
for(const u of R){
 const turns=[];for(const f of F0){const i=f.indexOf(u);if(i>=0)turns.push([f[(i+f.length-1)%f.length],f[(i+1)%f.length]]);}
 const full=[...D0[u],...Array.from({length:deg(u)-D0[u].length},(_,i)=>-1-i)];
 const opts=new Map();
 for(const rot of P(full.slice(1)).map(p=>[full[0],...p])){
  if(turns.some(([v,w])=>rot[(rot.indexOf(v)+1)%deg(u)]!==w))continue;
  const defs=cub.has(u)?[0,0,1]:I.has(u)?[0,1,0,1]:[0,0,1,1];
  for(let h=0;h<deg(u);h++){
   const b=rot.map((_,i)=>defs[(i+h)%deg(u)]);
   if((!cub.has(u)&&b[0]!==0)||D0[u].some(v=>b[rot.indexOf(v)]!==target[u][v]))continue;
   const p=rot.map(v=>v<0?null:v);opts.set(JSON.stringify([p,b]),[p,b]);
  }
 }
 if(!opts.size)return {failure:'normalization',u};
 O[u]=[...opts.values()];
}

const tally={};const bump=k=>tally[k]=(tally[k]??0)+1;
function proper(f,g){
 const p=f.filter(u=>g.includes(u));
 if(p.length<2)return true;
 if(p.length>2)return false;
 return es(f).some(([u,v])=>p.includes(u)&&p.includes(v)&&es(g).some(([a,b])=>u===b&&v===a));
}
function options(colors,needColor,fixed,excl){
 if(fixed!==null)return !excl.includes(fixed)?[[fixed,colors]]:[];
 const ans=[];for(let k=0;k<colors.length;k++)if(colors[k]===needColor&&!excl.includes(k))ans.push([k,colors]);
 return [...ans,[colors.length,[...colors,needColor]]];
}
let survivor=null;
function walk(F,E,pos,colors,todo){
 if(tally.survives||tally.capped)return;
 if((tally.physical??0)>100000){bump('capped');return;}
 if(todo.length===0){bump('survives');survivor={F,pos};return;}
 const score=([u,j])=>[pos[u][j],pos[u][(j+1)%deg(u)]].filter(x=>x!==null).length;
 const L=todo.slice().sort((a,b)=>score(b)-score(a));const [r,j]=L.shift();
 const old=pos[r],co=colors[r],p=old[j],q=old[(j+1)%deg(r)];
 for(const [u,c1] of options(colors,1-co,q,[r,p])){
 for(const [v,c2] of options(c1,1-co,p,[r,u])){
 for(const [w,c3] of options(c2,co,null,[r,u,v])){
  const f=[r,u,w,v];
  if(!F.every(g=>proper(f,g)))continue;
  const E1=[...new Set([...E,...es(f).map(([x,y])=>ek(x,y))])];
  const D=adj(E1);if(Object.keys(D).some(x=>D[x].length>(x<6?deg(+x):3)))continue;
  // If both endpoints of an edge already have committed faces on that edge,
  // proper() already forbids a third face using it with a compatible orientation.
  const p1=pos.map(x=>x.slice());
  function bind(k){
   if(k===4){
    bump('physical');
    if(pcycle(E1,p1)){bump('cycle');return;}
    bump('admitted');walk([...F,f],E1,p1,c3,L);return;
   }
   const a=f[k];if(a>=6){bind(k+1);return;}
   const pre=f[(k+3)%4],suc=f[(k+1)%4],save=p1[a].slice();
   const ph=bits[a];
   for(let h=0;h<deg(a);h++){
    const l=(h+1)%deg(a);
    if((ph[h]^ph[l])!==+(a===r)|| (a===r&&h!==j))continue;
    if((save[h]!==null&&save[h]!==pre)||(save[l]!==null&&save[l]!==suc))continue;
    if(save.some((v,i)=>v===pre&&i!==h||v===suc&&i!==l))continue;
    p1[a][h]=pre;p1[a][l]=suc;bind(k+1);
    p1[a]=save.slice();
   }
  }bind(0);
 }
 }
 }
}

function seed(u){
 if(u<6){for(const [p,b] of O[u]){slots[u]=p;bits[u]=b;seed(u+1);}return;}
 let sync=0;
 for(const [u,v] of pairs){
  const i=slots[u].indexOf(v),j=slots[v].indexOf(u);
  if((bits[u][(i+2)%3]^bits[u][i])===(bits[v][j]^bits[v][(j+1)%3]))sync++;
 }
 if(6+I.size>3*(pairs.length+I.size-sync))return;
 const req=[];
 for(const u of R)for(let k=0;k<deg(u);k++)if(bits[u][k]!==bits[u][(k+1)%deg(u)]){
  if(F0.some(f=>{const j=f.indexOf(u);return j!==-1&&f[(j+f.length-1)%f.length]===slots[u][k]&&f[(j+1)%f.length]===slots[u][(k+1)%deg(u)];}))continue;
  req.push([u,k]);
 }
 if(tally.survives||tally.capped)return;
 bump('seed');
 walk(F0,E0,slots,col0,req);
}
seed(0);
return {tally,survivor};

}
for(const [i,record] of inp.entries()){
 const x=test(record);const k=x.failure??(x.survivor?'survives':x.tally.capped?'capped':'closed');result[k]=(result[k]??0)+1;
 if(k!=='closed'&&result[k]<=1)console.log(JSON.stringify({i,k,x,record}));
}
const n=+process.argv[3];require('node:assert/strict').equal(inp.length,n);require('node:assert/strict').deepEqual(result,n?{closed:n}:{});
console.log(JSON.stringify({word:process.argv[2],total:inp.length,result}));
