// Erdős dot 2. Exact checks for off-center cores and radially varied shells (#132).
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
const P=[];
for(let a=-3;a<=3;a++)for(let b=-2;b<=2;b++)P.push([a,b]);
let models=0,pairs=0,candidateIndices=0,constantSlots=0,discardedPairs=0,collisions=0;
for(const k of [17,25,27,59,81,125,169])for(const t of [0,1,2,3]){
  const n=3*k/gcd(k,3),w=n/k,M=monomials(n),sz=Phi(n).length-1;
  const D=gcd(k,105), b=k/D;
  const add=(a,e,c)=>{
    e=mod(e,n);const v=(a.get(e)||0)+c;
    if(v)a.set(e,v);else a.delete(e);
  };
  const term=(e,c=1)=>new Map(c?[[mod(e,n),c]]:[]);
  const plus=(a,b,s=1)=>{
    const x=new Map(a);for(const [e,c] of b)add(x,e,c*s);return x;
  };
  const mul=(a,b)=>{
    const x=new Map();for(const [e,c] of a)for(const [f,d] of b)add(x,e+f,c*d);return x;
  };
  const cj=a=>new Map([...a].map(([e,c])=>[mod(-e,n),c]));
  const norm=a=>mul(a,cj(a));
  const key=a=>{
    const v=Array(sz).fill(0);
    for(const [e,c] of a)for(let i=0;i<sz;i++)v[i]+=c*M[e][i];
    return v.join(',');
  };
  const index=(i,j)=>mod(i+j,b);
  const coords=([a,b])=>plus(term(0,a+b),term(n/3,2*b));
  const R=2+t, u=(2+t)%k, v=(9+3*t)%k;
  const W=term(w*u,1+t%2), H=term(w*v,1+t);
  const az=mul(W,cj(H)), bz=cj(az);
  const U=[mod(-u,b),mod(-v,b)],V=[mod(u,b),mod(v,b)];
  const staticR=new Set([0,mod(u-v,b),mod(v-u,b)]);
  const s0=mod(-u,b);
  const good=i=>!U.some(a=>V.some(c=>index(a,i)===index(c,-i)))
    &&!staticR.has(index(s0,i));
  const G=Array.from({length:k},(_,i)=>i).filter(good);
  const shell=new Map(), factors=[];
  for(let i=0;i<k;i++){
    const f=1+(t?((i*7+t)%4):0);
    factors.push(f);shell.set(i,term(i*w,R*f));
  }
  const buckets=new Map();
  for(const i of G){
    const slot=index(s0,i), eligible=G.filter(j=>U.some(a=>index(a,j)===slot)||V.some(c=>index(c,-j)===slot));
    assert.ok(eligible.length<=4*D);candidateIndices+=eligible.length;
    const constants=eligible.filter(j=>
      !(index(U[0],j)===slot||index(V[0],-j)===slot));
    constantSlots+=constants.length;
    const a=shell.get(i), f=factors[i];
    for(const p of P){
      const z=coords(p), p0=plus(mul(W,z),H);
      const direct=norm(plus(a,p0,-1));
      let expanded=plus(term(0,R*R*f*f),norm(mul(W,z)));
      expanded=plus(plus(expanded,mul(az,z)),mul(bz,cj(z)));
      expanded=plus(plus(expanded,mul(a,cj(p0)),-1),mul(cj(a),p0),-1);
      assert.ok(key(plus(direct,norm(H),-1))===key(expanded));
      pairs++;
      const selected=mul(a,cj(mul(W,z)));
      // If translation shares the selected coset, add it there too.
      const select=U[0]===U[1]?plus(selected,mul(a,cj(H))):selected;
      const kz=key(select);
      if(kz===key(new Map())){discardedPairs++;continue;}
      if(constants.some(j=>{
        const h=shell.get(j);
        return key(index(U[1],j)===slot?mul(h,cj(H)):mul(cj(h),H))===kz;
      })){discardedPairs++;continue;}
      const kl=key(expanded);
      if(!buckets.has(kl))buckets.set(kl,new Set());
      else collisions++;
      const I=buckets.get(kl);
      assert.ok(!I.has(i));I.add(i);
    }
  }
  for(const J of buckets.values())assert.ok(J.size<=4*D);
  models++;
}
assert.ok(constantSlots>0&&discardedPairs>0&&collisions>0);
console.log(JSON.stringify({models,pairs,candidateIndices,constantSlots,discardedPairs,collisions}));
