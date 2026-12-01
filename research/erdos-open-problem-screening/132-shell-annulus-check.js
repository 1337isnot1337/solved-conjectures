// Erdős dot 2: regression for the interlayer annular certificate (Erdős #132).
// Run with Node.js. All geometry predicates use exact small integers.
const cross=([x,y],[u,v])=>x*v-y*u;
const sub=([x,y],[u,v])=>[x-u,y-v];
const side=(a,b,c)=>cross(sub(b,a),sub(c,a));
const id=p=>p.join(',');
function hull(P){
  const s=P.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  if(s.length<=2)return s;
  const make=Q=>{
    const h=[];
    for(const p of Q){
      while(h.length>1&&side(h.at(-2),h.at(-1),p)<=0)h.pop();
      h.push(p);
    }
    return h.slice(0,-1);
  };
  return [...make(s),...make(s.reverse())];
}
function check(A,B,f){
  if(A.length<3||B.length<3||
    !B.every(p=>A.every((a,i)=>side(a,A[(i+1)%A.length],p)>0)))return;
  const q=([x,y])=>x*x+y*y+f*x*y;
  const d=(a,b)=>q(sub(a,b));
  const V=A.length+B.length, m=B.length;
  const proper=(p,q,a,b)=>side(p,q,a)*side(p,q,b)<0&&side(a,b,p)*side(a,b,q)<0;
  const sides=[A,B].flatMap(C=>C.map((p,i)=>d(p,C[(i+1)%C.length])));
  const E=[];
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
    const p=A[i],z=B[j];
    const vis=side(B[(j+m-1)%m],z,p)<0||side(z,B[(j+1)%m],p)<0;
    E.push({p,z,i,j,vis,d:d(p,z)});
  }
  const cuts=[...new Set(E.map(e=>e.d))].sort((a,b)=>a-b);
  const r=cuts[0];
  const dd=Math.min(...B.flatMap((p,i)=>B.slice(i+1).map(z=>d(p,z))));
  let penetrations=0,equalities=0;
  for(const e of E.filter(e=>e.d===r&&!e.vis)){
    const entries=B.flatMap((a,i)=>{
      const b=B[(i+1)%m];
      return side(a,b,e.p)<0&&proper(e.p,e.z,a,b)?[[a,b]]:[];
    });
    if(entries.length!==1)throw Error('entry side');
    const [a,b]=entries[0], l=d(a,b);
    if(l*r<(dd<=2*r?4*dd*r-dd*dd:4*r*r))throw Error('penetration threshold');
    if(r===1&&l===3){
      if([d(a,e.p),d(b,e.p),d(a,e.z),d(b,e.z)].some(x=>x!==1))
        throw Error('equality distances');
      equalities++;
    }
    penetrations++;
  }
  let coverChecks=0,eliminated=0,crossings=0;
  for(const t of cuts){
    const vis=E.filter(e=>e.d===t&&e.vis);
    for(let i=0;i<vis.length;i++)for(let j=0;j<i;j++){
      const {p,z}=vis[i],e=vis[j];
      if(proper(p,z,e.p,e.z)){
        if(Math.min(d(p,e.z),d(e.p,z))>=t)throw Error('no shorter alternative');
        crossings++;
      }
    }
    for(const layer of ['i','j']){
      const cov=new Set(E.filter(e=>e.d<t).map(e=>e[layer]));
      const keep=vis.filter(e=>!cov.has(e[layer]));
      if(2*keep.length>V+sides.filter(s=>s<4*t).length)throw Error('face budget');
      if(keep.some((e,i)=>keep.slice(i+1).some(g=>proper(e.p,e.z,g.p,g.z))))
        throw Error('visible crossing after deletion');
      eliminated+=vis.length-keep.length;coverChecks++;
    }
  }
  return [coverChecks,eliminated,penetrations,equalities,crossings];
}
const grid=Array.from({length:16},(_,i)=>[i&3,i>>2]);
const sum=[0,0,0,0,0];let models=0;
function consume(A,B,f){
  const v=check(A,B,f);
  if(v){v.forEach((n,i)=>sum[i]+=n);models++;}
}
for(let mask=1;mask<1<<16;mask++){
  const P=grid.filter((_,i)=>mask>>i&1),A=hull(P);
  const taken=new Set(A.map(id)),B=hull(P.filter(p=>!taken.has(id(p))));
  for(const f of [0,1])consume(A,B,f);
}
const A=hull([[0,0],[-2,6],[6,0],[4,-6]]);
const B=hull([[1,0],[0,1],[1,-1]]);
consume(A,B,1);
const [coverChecks,eliminated,penetrations,equalities,crossings]=sum;
if(!equalities||!crossings)throw Error('missing equality or crossing cases');
console.log({models,coverChecks,eliminated,penetrations,equalities,crossings});
