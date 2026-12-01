// Erdős #132, Erdős dot 2: exact regression for the integer-radius turning budget.
// Not a search over finite orders of the conjecture. Run: node 132-shell-turn-budget-check.js.
// Local claim: within a strict convex vertex layer, count integer radii <= T
// for which one oriented contour arc has internal turn <= pi/3. If all
// squared distances <= T are integral, the count is at most
// h + 2*pi*T*(2 + cbrt(8*pi/3)*T^(2/3)), where h is the layer size.
// This test checks combinatorial and integer-metric steps behind the bound.

const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
const turn=(p,q,r)=>(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]);
const key=p=>p.join(',');
function hull(P) {
  const s=P.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  if(s.length<=2)return s;
  function chain(Q){
    const h=[];
    for(const p of Q){
      while(h.length>1&&turn(h.at(-2),h.at(-1),p)<=0)h.pop();
      h.push(p);
    }
    return h.slice(0,-1);
  }
  return [...chain(s),...chain(s.reverse())];
}
let tests=0,surplus=0,charges=0,fans=0;
function check(C,f,T) {
  const h=C.length;if(h<3)return;
  const P=i=>C[(i+h)%h], E=i=>sub(P(i+1),P(i));
  const q=([x,y])=>x*x+y*y+f*x*y;
  const dot2=(u,v)=>q(u)+q(v)-q(sub(u,v));
  const narrow=(u,v)=>dot2(u,v)>=0&&dot2(u,v)**2>=q(u)*q(v);
  const col=(u,v)=>u[0]*v[1]===u[1]*v[0];
  const charged=Array.from({length:h},()=>[]);
  const integerRadius=d2=>{
    for(let t=1;t<=T;t++)if(t*t===d2)return t;
    return 0;
  };
  for(let x=0;x<h;x++){
    const edges=[],rays=[];let last=0;
    for(let a=1;a<h;a++){
      const d=E(x+a-1);
      if(edges.some(e=>!narrow(d,e)))break;
      edges.push(d);
      const e=sub(P(x+a),P(x)),t=integerRadius(q(e));
      if(t){rays.push([e,t]);last=a;}
    }
    if(rays.length>=2)fans++;
    surplus+=Math.max(0,rays.length-1);
    for(let a=0;a<rays.length;a++)for(let b=a+1;b<rays.length;b++){
      const [u,s]=rays[a],[v,t]=rays[b];
      if(!narrow(u,v)||col(u,v)||q(sub(u,v))>T*T||2*s*t-dot2(u,v)<1)
        throw Error('gap');
      tests++;
    }
    for(let a=1;a<last;a++)charged[(x+a)%h].push(a);
  }
  for(let v=0;v<h;v++){
    const list=charged[v];if(!list.length)continue;
    const k=Math.max(...list);
    for(let a=0;a<=k;a++)for(let b=0;b<a;b++){
      if(q(sub(P(v-a),P(v-b)))>T*T)throw Error('charged diameter');
      tests++;
    }
    const p=Math.max(0,list.length-2);
    if(p**3>27*T*T)throw Error('loose integer occupancy bound');
    charges+=list.length;
  }
  tests++;
}
const grid=Array.from({length:16},(_,i)=>[i&3,i>>2]);
for(let mask=1;mask<1<<16;mask++){
  const C=hull(grid.filter((_,i)=>mask>>i&1));
  for(const f of [0,1])for(const T of [1,2,3,5])check(C,f,T);
}
// Explicit fans (two integer radii on distinct rays on a narrow arc).
for(let j=1;j<=20;j++){
  check(hull([[0,0],[j,0],[4*j,3*j]]),0,5*j);
  check(hull([[0,0],[3*j,0],[8*j,6*j]]),0,10*j);
}
for(let m=3;m<=100;m++){
  const A=Array.from({length:m},(_,i)=>[4*(i+1),(i+1)**2]);
  const D=A.map(([x,y])=>[x,y+1]),H=m*m+4;
  const all=[...A,...D,[4,H],[4*m,H]];
  const L1=new Set(hull(all).map(key));
  const L2=hull(all.filter(p=>!L1.has(key(p))));
  if(L1.size!==m+2||A.some(x=>!L1.has(key(x)))||L2.length!==m||
     L2.some((p)=>!D.some(q=>key(q)===key(p))))throw Error('cross-layer model');
  tests++;
}
if(!fans||!surplus||!charges)throw Error('degenerate diagnostic');
console.log({tests,surplus,charges,fans});
