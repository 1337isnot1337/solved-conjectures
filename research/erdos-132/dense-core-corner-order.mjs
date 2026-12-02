// Erdős dot 2. Partial Erdős #132 research (not a resolution).
// node research/erdos-132/dense-core-corner-order.mjs
import assert from "node:assert/strict";
const dist=([x,y],[u,v])=>(x-u)**2+(y-v)**2;
const cross=([x,y],[u,v],[a,b])=>(u-x)*(b-y)-(v-y)*(a-x);
function hull(points){
  const p=points.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  if(p.length<2) return p;
  function chain(seq){
    const c=[];
    for(const x of seq){
      while(c.length>=2 && cross(c.at(-2),c.at(-1),x)<=0)c.pop();
      c.push(x);
    }
    return c.slice(0,-1);
  }
  return [...chain(p),...chain(p.slice().reverse())];
}
let checked=0, branchLeaves=0, wires=0, multipleWires=0, skipped=0;
function check(P){
  const h=hull(P), H=new Set(h), s=hull(P.filter(p=>!H.has(p))), S=new Set(s);
  const all=[...new Set(P.flatMap((x,i)=>P.slice(i+1).map(y=>dist(x,y))))].sort((a,b)=>b-a);
  if(all.length<2) return;
  const [D,r]=all, Q=[...h,...s];
  const nbr=(p,r0,X)=>X.filter(q=>dist(p,q)===r0);
  let G=Q.slice();
  for(;;){
    const next=G.filter(p=>nbr(p,r,G).length>=2);
    if(next.length===G.length)break;
    G=next;
  }
  const A=G.filter(x=>H.has(x)), W=G.filter(x=>S.has(x));
  const b=Q.reduce((t,p)=>t+nbr(p,r,Q).length,0)/2;
  assert(Q.length-G.length<=3*Q.length-2*b);
  let t=0;
  for(const c of h){
    const N=nbr(c,D,h);
    if(N.length<=2)continue;
    for(const p of N){
      if(!N.some(x=>cross(c,p,x)>0)||!N.some(x=>cross(c,p,x)<0))continue;
      t++;
      assert(nbr(p,D,h).length===1);
      assert(nbr(p,r,s).length===0);
    }
  }
  branchLeaves+=t;
  assert(h.length-W.length>=t);
  if(W.length>=2){
    const used=new Set(), arcs=[];
    for(const x of W){
      const N=nbr(x,r,A);
      assert(N.length===2);
      let [p,q]=N;
      assert(cross(x,p,q)!==0);
      if(cross(x,p,q)<0)[p,q]=[q,p];
      arcs.push([p,q]);
      used.add(p);used.add(q);
    }
    const starts=new Set();
    let nonconsecutive=0;
    for(const [p,q] of arcs){
      assert(!starts.has(p));
      starts.add(p);
      const j=h.indexOf(p);
      if(h[(j+1)%h.length]!==q)nonconsecutive++;
      for(let i=(j+1)%h.length;h[i]!==q;i=(i+1)%h.length)
        assert(!used.has(h[i]));
    }
    assert(nonconsecutive<=h.length-W.length);
    skipped+=nonconsecutive;
    multipleWires++;
  }
  checked++;
  wires+=W.length;
}
const grid=Array.from({length:16},(_,i)=>[i%4,i>>2]);
for(let mask=0;mask<1<<16;mask++){
  const p=grid.filter((_,i)=>mask&(1<<i));
  if(p.length>=5)check(p);
}
for(let a=3;a<=30;a++) check([[-a,-a],[-a,a],[a,-a],[a,a],[-a+1,0],[a-1,0]]);
check([[0,0],[-7,24],[0,25],[7,24],[0,10],[1,10]]);
let rng=826627;
for(let t=0;t<15000;t++){
  const P=[];
  for(let j=0;j<81;j++){rng=(Math.imul(1664525,rng)+1013904223)>>>0;if((rng>>>28)<3)P.push([j%9,j/9|0]);}
  if(P.length>=5) check(P);
}
assert(checked>60000&&branchLeaves>0&&multipleWires>0);
console.log({checked,branchLeaves,wires,multipleWires,skipped});
