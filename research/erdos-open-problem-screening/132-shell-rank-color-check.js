// Erdős dot 2: exact regression for the shallow-rank conflict construction.
// Run with Node.js. Squared distances and disk witnesses are exact integers.
const turn=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const key=p=>p.join(',');
function hull(P){
  const s=P.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  if(s.length<=2)return s;
  const chain=Q=>{
    const C=[];
    for(const p of Q){
      while(C.length>1&&turn(C.at(-2),C.at(-1),p)<=0)C.pop();
      C.push(p);
    }
    return C.slice(0,-1);
  };
  return [...chain(s),...chain(s.reverse())];
}
function color(G){
  const R=new Set(G.keys()),v=[],C=[];
  while(R.size){
    let pick=-1,best=Infinity;
    for(const i of R){
      let d=0;for(const j of G[i])d+=Number(R.has(j));
      if(d<best){pick=i;best=d;}
    }
    v.push(pick);R.delete(pick);
  }
  for(const i of v.reverse()){
    const taken=new Set([...G[i]].map(j=>C[j]));
    let c=0;while(taken.has(c))c++;
    C[i]=c;
  }
  return C;
}
let models=0,checks=0,witnesses=0,tied=0,three=0,maxColors=0;
function test(A,B,f){
  if(!B.length||!A.length)return;
  const q=(x,y)=>x*x+y*y+f*x*y;
  const D=A.map(([x,y])=>B.map(([u,v])=>q(x-u,y-v)));
  const LB=D.map(row=>row.map(d=>row.map((_,i)=>i).filter(i=>row[i]<d)));
  models++;
  for(const k of [0,1,2,4]){
    const G=B.map(()=>new Set),F=[];
    for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
      if(LB[i][j].length>k)continue;
      F.push([i,j]);
      const [ax,ay]=A[i],[bx,by]=B[j];
      for(const l of LB[i][j]){
        const [cx,cy]=B[l],delta=D[i][j]-D[i][l],den=delta+q(cx-bx,cy-by);
        const x=(den-delta)*ax+delta*bx,y=(den-delta)*ay+delta*by;
        const scaled=([u,v])=>q(x-den*u,y-den*v);
        const rr=scaled(B[j]);
        if(rr!==scaled(B[l])||B.filter((p,v)=>v!==l&&v!==j&&scaled(p)<=rr).length>k-1)
          throw Error('disk witness');
        tied+=Number(D[i].filter(d=>d===D[i][j]).length>1);
        witnesses++;G[j].add(l);G[l].add(j);
      }
    }
    const C=color(G),r=1+Math.max(...C);
    if(r>(k===0?1:k===1?3:4*k))throw Error('too many colors');
    maxColors=Math.max(r,maxColors);three+=Number(k===1&&r===3);
    let budget=0;
    for(let u=0;u<r;u++){
      const e=F.filter(([,j])=>C[j]===u),s=C.filter(c=>c===u).length;
      const h=new Set(e.map(([i])=>i)).size;
      for(const [i,j] of e)
        if(LB[i][j].some(l=>C[l]===u))throw Error('not nearest');
      if(e.length){
        const bound=Math.min(h+2*s-2,2*h+s-2);
        if(e.length>bound)throw Error('active class bound');
        budget+=bound;
      }
    }
    if(F.length>budget||F.length>r*A.length+2*B.length-2*r)
      throw Error('pooled bound');
    checks++;
  }
}
const grid=Array.from({length:16},(_,i)=>[i&3,i>>2]);
for(let mask=1;mask<1<<16;mask++){
  const P=grid.filter((_,i)=>mask>>i&1);
  const A=hull(P),as=new Set(A.map(key)),B=hull(P.filter(p=>!as.has(key(p))));
  for(const f of [0,1])test(A,B,f);
}
// Larger, sparse first layer and separate target shell with nearly flat sides.
test(hull([[-10,-10],[10,-10],[10,10],[-10,10],[-11,0],[11,0]]),
     hull([[-5,-3],[-3,-5],[3,-5],[5,-3],[5,3],[3,5],[-3,5],[-5,3]]),0);
if(!witnesses||!tied||!three)throw Error('missing nontrivial cases');
console.log({models,checks,witnesses,tied,three,maxColors});
