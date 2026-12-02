import assert from "node:assert/strict";

// Erdős #132: numerical smoke test for a translated-block obstruction.
// Tolerances classify only the prescribed shell values, not rare labels.
const d=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
const V=(p,r)=>p.map(x=>x*r);
const plus=(p,q)=>[p[0]+q[0],p[1]+q[1]];
const det=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
function hull(A){
  A=[...A].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const make=P=>{const B=[];for(const p of P){while(B.length>=2 && det(B.at(-2),B.at(-1),p)<=0)B.pop();B.push(p);}return B.slice(0,-1);};
  return [...make(A),...make(A.reverse())];
}
let fixtures=0,pairs=0,richBoth=0;
for(const L of [2,3,5,8,13])for(const B of [14,20,25,33]){
  let K=L*(B+3);if(K%2===0)K++;
  const a=Math.PI/K, k=(K-1)/2,D=2*Math.cos(a/2),r=2*Math.cos(3*a/2);
  const t=Math.sqrt(r*r-Math.sin(a)**2)-Math.cos(a),delta=1-t;
  assert(delta>0&&delta<2*t*Math.sin(a)&&2*t<r);
  const h=[],s=[];
  for(let j=0;j<L;j++)for(let i=0;i<B;i++){
    const t0=2*Math.PI*((k*(j*(B+3)+i))%K)/K;
    const p=[Math.cos(t0),Math.sin(t0)];
    const off=V([Math.sin(j+1),Math.cos((j+1)*1.7)], a*a*1e-5);
    h.push(plus(p,off));
    if(i>0&&i<B-1)s.push(plus(V(p,t),off));
  }
  assert(hull([...h,...s]).length===h.length&&hull(s).length===s.length);
  const core=[...h,...s],counts=[0,0,0];
  const tol=1e-11;
  for(let i=0;i<core.length;i++)for(let j=0;j<i;j++){
    const l=d(core[i],core[j]);
    assert(l<=D+tol&&(l<=r+tol||Math.abs(l-D)<tol)&&l>=delta-tol);
    [D,r,delta].forEach((x,k)=>{if(Math.abs(l-x)<tol)counts[k]++;});pairs++;
  }
  assert(counts[0]===L*(B-1)&&counts[1]===L*(3*B-7)&&counts[2]===L*(B-2));
  const N=core.length;
  assert(3*N-2*counts[1]===8*L&&2*N-counts[0]-counts[1]===4*L);
  const g=L*(B-6),w=Math.ceil(Math.sqrt(g));
  const lattice=Array.from({length:g},(_,i)=>{
    const u=i%w-(w-1)/2,v=Math.floor(i/w)-(w-1)/2;
    return V([u+v/2,Math.sqrt(3)*v/2],delta);
  });
  const boundary=hull(s);
  if(!lattice.every(p=>boundary.every((q,i)=>det(q,boundary[(i+1)%boundary.length],p)>0))){fixtures++;continue;}
  let e=counts[2];for(let i=0;i<g;i++)for(let j=0;j<i;j++)if(Math.abs(d(lattice[i],lattice[j])-delta)<tol)e++;
  assert(lattice.every(p=>core.every(q=>d(p,q)>delta&&d(p,q)<r)));
  assert(counts[1]>N+g);if(e>N+g)richBoth++;
  fixtures++;
}
assert(richBoth>=1);
console.log({fixtures,pairs,richBoth});
