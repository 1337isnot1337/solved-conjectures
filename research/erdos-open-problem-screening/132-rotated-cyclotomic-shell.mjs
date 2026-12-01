// Erdős dot 2: exact diagnostic for rotating the arithmetic core (#132).
import assert from 'node:assert/strict';

function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
const phi=new Map([[1,[-1,1]]]);
function quotient(a,b){
  a=a.slice();const q=Array(a.length-b.length+1).fill(0);
  for(let i=a.length-1;i>=b.length-1;i--){
    const j=i-b.length+1,c=a[i];q[j]=c;
    for(let h=0;h<b.length;h++)a[j+h]-=c*b[h];
  }
  assert.ok(a.every(x=>x===0));return q;
}
function Phi(n){
  if(phi.has(n))return phi.get(n);
  let a=Array(n+1).fill(0);a[0]=-1;a[n]=1;
  for(let i=1;i<n;i++)if(n%i===0)a=quotient(a,Phi(i));
  phi.set(n,a);return a;
}
function monomials(n){
  const p=Phi(n),d=p.length-1,M=[];
  for(let a=0;a<n;a++){
    if(a<d)M.push(Array.from({length:d},(_,j)=>+(j===a)));
    else{
      const prev=M.at(-1),c=prev.at(-1);
      M.push(p.slice(0,-1).map((p,j)=>(j?prev[j-1]:0)-c*p));
    }
  }
  return M;
}

const mod=(a,n)=>(a%n+n)%n;
const K=[13,17,27,55,81,121];
const P=[];
for(let a=-2;a<=2;a++)for(let b=-1;b<=1;b++)if(a||b)P.push([a,b]);
let models=0,pairs=0,ties=0,sparseRelations=0,goodPairs=0;
const ranks=[0,0,0];
for(const k of K)for(const l of [k,5*k])for(const witness of [false,true]){
  const n=3*l/gcd(3,l), z=n/k, w=n/l, M=monomials(n);
  const sz=Phi(n).length-1,D=gcd(k,111546435),b=k/D;
  // Polynomial representation over Z; sqrt(-3)=1+2*zeta_3.
  const zero=()=>new Map();
  const addTerm=(r,e,c)=>{
    e=mod(e,n);const v=(r.get(e)||0)+c;
    if(v)r.set(e,v);else r.delete(e);
  };
  const sum=(u,v,a=1)=>{const r=new Map(u);for(const [e,c] of v)addTerm(r,e,a*c);return r;};
  const mul=(u,v)=>{const r=zero();for(const [i,x] of u)for(const [j,y] of v)addTerm(r,i+j,x*y);return r;};
  const mon=(e,c=1)=>new Map([[mod(e,n),c]]);
  const scale=(u,c)=>sum(zero(),u,c);
  const shift=(u,j)=>mul(u,mon(j));
  const coords=(p,conj=false)=>{const [a,b]=p,c=conj?-b:b;return sum(mon(0,a+c),mon(n/3,2*c));};
  const Np=([a,b])=>a*a+3*b*b;
  const reduced=a=>{
    const u=Array(sz).fill(0);
    for(const [e,c] of a)for(let i=0;i<sz;i++)u[i]+=c*M[e][i];
    return u;
  };
  const isZero=a=>reduced(a).every(v=>v===0);
  const T=zero();
  if(witness){
    // 3/R = 4*cos(2*pi/k-2*pi/l) - 2*cos(8*pi/k-2*pi/l).
    for(const [e,c] of [[z-w,2],[w-z,2],[4*z-w,-1],[w-4*z,-1]])addTerm(T,e,c);
  }else T.set(0,3);
  const seen=new Map(), rows=[];
  for(let i=0;i<k;i++)for(const p of P){
    const U=shift(coords(p,true),i*z),W=shift(coords(p),-i*z);
    const label=sum(sum(scale(T,Np(p)),shift(U,-w),-3),shift(W,w),-3);
    const key=reduced(label).join(',');
    const row={i,p,U,W}, old=seen.get(key);
    if(old){
      rows.push({u:sum(U,old.U,-1),v:sum(W,old.W,-1),d:Np(p)-Np(old.p),row,old});
      ties++;
    }else seen.set(key,row);
    pairs++;
  }
  const first=rows.find(({u,d})=>d||!isZero(u));
  let L=mon(0),A=mon(0),N=zero(),rank=0;
  if(first){
    rank=1;const {u,v,d}=first;
    const make=(x,dx,y,dy)=>sum(scale(x,dy),scale(y,dx),-1);
    const second=rows.find(t=>!isZero(make(u,d,t.u,t.d)));
    if(second){
      rank=2;const {u:j,v:g,d:e}=second;
      L=make(u,d,j,e);A=make(g,e,v,d);
      N=sum(mul(u,g),mul(j,v),-1);
    }else if(d){
      L=mon(0,d);A=L;N=sum(u,v);
    }else{
      L=u;A=scale(v,-1);
    }
  }
  assert.ok(!isZero(A)&&!isZero(L));
  ranks[rank]++;
  const residue=e=>{
    // F coefficients add omega exponents. When 3 divides k the modulus b
    // divides k/3; when 3 does not divide k use the CRT projection onto Z/k.
    for(let j=0;j<3;j++){
      const f=mod(e-j*n/3,n);
      if(f%z===0)return (f/z)%b;
    }
    throw Error('outside F(zeta)');
  };
  const parts=x=>{
    const groups=new Map();
    for(const [e,c] of x){
      const r=residue(e);if(!groups.has(r))groups.set(r,zero());groups.get(r).set(e,c);
    }
    return new Map([...groups].filter(([,v])=>!isZero(v)));
  };
  const a=parts(A),c=parts(L),t=parts(N),a0=a.keys().next().value;
  assert.ok(a.size<=4&&c.size<=4&&t.size<=8);
  const good=i=>![...a.keys()].some(h=>c.has(mod(h+2*i,b)))&&!t.has(mod(a0+i,b));
  const goodIdx=Array.from({length:k},(_,i)=>i).filter(good);
  assert.ok(goodIdx.length>=k-24*D);
  for(const {u,v,d} of rows){
    const R=sum(sum(mul(A,u),mul(L,v)),scale(N,d),-1);
    assert.ok(isZero(R));
    for(const piece of parts(R).values())assert.ok(isZero(piece));
    sparseRelations++;
  }
  const buckets=new Map();
  for(const i of goodIdx)for(const p of P){
    const l0=sum(sum(scale(N,Np(p)),mul(A,shift(coords(p,true),i*z)),-1),
      mul(L,shift(coords(p),-i*z)),-1);
    const key=reduced(l0).join(',');
    if(!buckets.has(key))buckets.set(key,new Set());
    const group=buckets.get(key);
    assert.ok(!group.has(i));group.add(i);goodPairs++;
  }
  for(const group of buckets.values())assert.ok(group.size<=8*D);
  models++;
}
assert.ok(ranks.every(x=>x>0));
console.log(JSON.stringify({models,pairs,ties,ranks,sparseRelations,goodPairs}));
