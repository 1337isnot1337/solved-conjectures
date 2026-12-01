// Exact regression, not a finite-order search for Erdős #132.
// Tests outer-nearest and trimmed fixed-radius bipartite contact graphs.
const sub=([a,b],[c,d])=>[a-c,b-d];
const cross=([a,b],[c,d])=>a*d-b*c;
const turn=(a,b,c)=>cross(sub(b,a),sub(c,a));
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
const between=(a,b,p)=>turn(a,b,p)===0&&
  (p[0]-a[0])*(p[0]-b[0])+(p[1]-a[1])*(p[1]-b[1])<0;
const proper=(a,b,c,d)=>turn(a,b,c)*turn(a,b,d)<0&&turn(c,d,a)*turn(c,d,b)<0;
let models=0,nearest=0,checks=0,edges=0,cycles=0,tightCycles=0,notVisible=0,mixedRadii=0,weightedChecks=0;
function graph(A,B,E){
  const list=Array.from({length:A.length+B.length},()=>[]);
  for(let i=0;i<E.length;i++){
    const [p,q]=E[i],a=A[p],b=B[q],v=A.length+q;
    list[p].push(v);list[v].push(p);
    for(let j=0;j<i;j++){
      const [s,t]=E[j],c=A[s],d=B[t];
      if(proper(a,b,c,d)||between(a,b,c)||between(a,b,d)||between(c,d,a)||between(c,d,b))
        throw Error('intersection other than common endpoint');
    }
  }
  const seen=new Set;
  for(let i=0;i<list.length;i++){
    if(!list[i].length||seen.has(i))continue;
    let h=0,s=0,deg=0;
    const stack=[i];seen.add(i);
    while(stack.length){
      const p=stack.pop();
      if(p<A.length)h++;else s++;
      deg+=list[p].length;
      for(const q of list[p])if(!seen.has(q)){seen.add(q);stack.push(q);}
    }
    const e=deg/2;
    if(e>h+s+Math.min(h,s)-2)throw Error('outer-face bound');
    if(e>=h+s){cycles++;tightCycles+=Number(e===h+s+Math.min(h,s)-2);}
  }
  edges+=E.length;checks++;
}
function test(A,B,f){
  if(!A.length||!B.length)return;
  models++;
  const d=(p,q)=>{const [a,b]=sub(p,q);return a*a+b*b+f*a*b;};
  const D=A.map(a=>B.map(b=>d(a,b))),E=[];
  const radii=D.map(row=>Math.min(...row));
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
    if(D[i][j]!==radii[i])continue;
    E.push([i,j]);
    if(B.length>=3&&turn(B[(j+B.length-1)%B.length],B[j],A[i])>=0&&
      turn(B[j],B[(j+1)%B.length],A[i])>=0)notVisible++;
  }
  mixedRadii+=Number(new Set(radii).size>1);
  graph(A,B,E);nearest++;
  // Multiply the expected-edge inequality by m^s for p=1/m.
  for(const m of [2,3]){
    const s=B.length,h=A.length,den=m**s,prob=den-(m-1)**s;
    let scaled=0;
    for(const row of D)for(const d of row){
      const k=row.filter(x=>x<d).length;
      scaled+=(m-1)**k*m**(s-1-k);
    }
    if(scaled>(h-2)*prob+2*s*den/m||scaled>(2*h-2)*prob+s*den/m)
      throw Error('weighted sample bound');
    weightedChecks++;
  }
  for(const t of new Set(D.flat())){
    // Two covers: either all outer endpoints or all inner endpoints of shorter edges.
    const U=A.map((_,i)=>D[i].some(x=>x<t));
    const V=B.map((_,j)=>D.some(row=>row[j]<t));
    for(const useA of [true,false]){
      const EA=[], all=[];
      for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
        if(D[i][j]!==t)continue;
        all.push([i,j]);
        if(useA?!U[i]:!V[j])EA.push([i,j]);
      }
      if(all.length!==EA.length+(all.filter(([i,j])=>useA?U[i]:V[j])).length)
        throw Error('cover bookkeeping');
      graph(A,B,EA);
    }
  }
}
const grid=Array.from({length:16},(_,i)=>[i&3,i>>2]);
for(let mask=1;mask<1<<16;mask++){
  const P=grid.filter((_,i)=>mask>>i&1);
  const A=hull(P),as=new Set(A.map(key)),B=hull(P.filter(p=>!as.has(key(p))));
  for(const f of [0,1])test(A,B,f);
}
test(hull([[0,0],[-2,6],[6,0],[4,-6]]),hull([[1,0],[0,1],[1,-1]]),1);
test(hull([[0,2],[-3,0],[0,-2],[3,0]]),hull([[-1,0],[1,0]]),0);
if(!tightCycles||!notVisible||!mixedRadii)throw Error('diagnostics skipped a required case');
console.log({models,nearest,checks,edges,cycles,tightCycles,notVisible,mixedRadii,weightedChecks});
