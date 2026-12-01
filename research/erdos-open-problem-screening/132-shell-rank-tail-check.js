// Erdős dot 2: exact diagnostics for the high-rank shell turning charge.
// This is not a finite-order search for counterexamples to the conjecture.
const sub=([a,b],[c,d])=>[a-c,b-d];
const dot=([a,b],[c,d])=>a*c+b*d;
const cross=([a,b],[c,d])=>a*d-b*c;
const q=v=>dot(v,v);
const d=(a,b)=>q(sub(a,b));
const turn=(a,b,c)=>cross(sub(b,a),sub(c,a));
const key=p=>p.join(',');
function hull(P){
  const s=P.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  if(s.length<=2)return s;
  const make=Q=>{
    const C=[];
    for(const p of Q){
      while(C.length>1&&turn(C.at(-2),C.at(-1),p)<=0)C.pop();
      C.push(p);
    }
    return C.slice(0,-1);
  };
  return [...make(s),...make(s.reverse())];
}
// Half-open direction sectors starting with [0, pi/4).
function sector([x,y]){
  if(y>=0){
    if(x>0&&y<x)return 0;
    if(x>0&&y>=x)return 1;
    if(x<=0&&y>-x)return 2;
    if(x<0&&y>0)return 3;
    return 4;
  }
  if(x<0&&-y<-x)return 4;
  if(x<0&&-y>=-x)return 5;
  if(x>=0&&-y>x)return 6;
  return 7;
}
let models=0,tests=0,charges=0,ears=0,high=0,tailEdges=0;
function check(A,B,t){
  if(A.length===0||B.length<3)return;
  const n=B.length,T=t*t;
  const S=B.map((p,i)=>sector(sub(B[(i+1)%n],p)));
  const chains=[];
  for(let i=0;i<n;i++){
    if(S[i]===S[(i+n-1)%n])continue;
    const C=[i];
    for(let j=(i+1)%n;S[j]===S[i];j=(j+1)%n)C.push(j);
    if(S.filter(x=>x===S[i]).length!==C.length)throw Error('sector not contiguous');
    chains.push(C);
  }
  if(chains.length>8||chains.reduce((p,c)=>p+c.length,0)!==n)throw Error('assignment');
  const count=Array(n).fill(0);let moment=0,K=32,tail=0;
  for(const a of A){
    let total=0,js=0,earCubes=0;
    const seen=new Set;
    for(const c of chains){
      const b=c.filter(i=>d(a,B[i])<=T);
      total+=b.length;js+=Number(b.length>0);
      if(b.length<3)continue;
      earCubes+=(b.length-2)**3;
      const s=c.indexOf(b[0]),e=c.indexOf(b.at(-1));
      const x=B[c[s]],u=sub(B[c[e]],x),uu=q(u);
      for(let j=s+1;j<e;j++){
        const i=c[j],v=B[i],w=sub(v,x);
        if(dot(u,w)<0||dot(u,w)>uu||4*cross(u,w)**2>=T*uu)
          throw Error('chord sag');
        if(4*d(a,v)>9*T||seen.has(i))throw Error('charge locality or duplication');
        seen.add(i);count[i]++;charges++;tests++;
      }
      for(let k=1;k+1<b.length;k++){
        const p=B[b[k-1]],q_=B[b[k]],r=B[b[k+1]];
        if(turn(p,q_,r)<=0||[d(p,q_),d(p,r),d(q_,r)].some(v=>v>4*T))
          throw Error('ear');
        ears++;
      }
    }
    if(Math.max(0,total-2*js)**3>js*js*earCubes)throw Error('moment convexity');
    const x=Math.max(0,total-16);
    moment+=x**3;
    const rank=B.filter(b=>d(a,b)<T).length;
    if(rank>=K){tail+=B.filter(b=>d(a,b)===T).length;high++;}
    tests++;
  }
  for(let i=0;i<n;i++){
    const s=A.filter(a=>4*d(a,B[i])<=9*T).length;
    if(count[i]>s||Math.max(0,s-2)**3>4096*T)throw Error('charging cap');
    tests++;
  }
  if(tail*(K-16)**2>2*moment)throw Error('moment to tail');
  models++;tailEdges+=tail;
}
const grid=Array.from({length:16},(_,i)=>[i&3,i>>2]);
for(let mask=1;mask<1<<16;mask++){
  const P=grid.filter((_,i)=>mask>>i&1),A=hull(P),S=new Set(A.map(key));
  const B=hull(P.filter(p=>!S.has(key(p))));
  for(const t of [1,2,4])check(A,B,t);
}
// A distance boundary with at least 32 strictly closer target sites.
const B=hull([...Array.from({length:48},(_,i)=>[i+1,(i+1)**2]),[0,4096]]);
const A=hull([[0,0],[-5,2],[-8,7]]);
check(A,B,2048);
check(A,B,4096);
if(!charges||!ears||!high||!tailEdges)throw Error('missing nontrivial tests');
console.log({models,tests,charges,ears,high,tailEdges});
