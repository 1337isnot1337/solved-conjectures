// Erdős #132: exact diagnostics for rank-one cross-distance collisions.
// Run: node 132-rank-one-shell-check.mjs
import assert from 'node:assert/strict';
const C=n=>[BigInt(n),0n,0n];
const A=n=>[0n,BigInt(n),0n];
const add=(a,b)=>a.map((z,i)=>z+b[i]);
const sub=(a,b)=>a.map((z,i)=>z-b[i]);
const scale=(a,n)=>a.map(z=>z*BigInt(n));
const vec=(a,b)=>[C(a),C(b)];
const plus=(p,q)=>p.map((a,i)=>add(a,q[i]));
const minus=(p,q)=>p.map((a,i)=>sub(a,q[i]));
const conj=([a,b])=>[sub(a,b),scale(b,-1)];
const linmul=([a,b],c,d)=>[sub(scale(a,c),scale(b,d)),add(scale(a,d),scale(b,c-d))];
const rot=p=>linmul(p,3,-5).map(a=>a.map(z=>{
  assert.equal(z%7n,0n);
  return z/7n;
}));
const keys=z=>z.join(',');
const mkNorm=(degree,d)=>{
  const mul=(a,b)=>{
    const c=C(0);
    for(let i=0;i<degree;i++) for(let j=0;j<degree;j++)
      c[(i+j)%degree]+=a[i]*b[j]*(i+j>=degree?BigInt(d):1n);
    return c;
  };
  return ([a,b])=>sub(add(mul(a,a),mul(b,b)),mul(a,b));
};
const x=[A(7),C(0)];
const shift=vec(7,-14);
const refl=([a,b])=>[sub(a,b),scale(b,-1)]; // reflection fixing real axis
const cases=[
 ['translation',2,2,plus(x,shift),[p=>plus(p,shift),p=>plus(refl(p),shift)]],
 ['rotation',2,2,rot(x),[rot,p=>rot(refl(p))]],
 ['reflection and shift',3,2,plus(rot(conj(x)),shift),[p=>plus(rot(p),shift),p=>plus(rot(refl(p)),shift)]],
 ['quadratic, unequal widths',2,2,[A(14),C(0)],null],
 ['cubic, unequal widths',3,2,[A(14),C(0)],null],
];
let lookups=0, unequalQuadraticHits=0;
for(const L of [4,9,18,30]){
  const G=[];
  for(let a=-L;a<=L;a++) for(let b=-L;b<=L;b++) G.push(vec(7*a,7*b));
  const ids=new Map(G.map((p,i)=>[keys(p.flat()),i]));
  for(const [name,degree,d,y,maps] of cases){
    const norm=mkNorm(degree,d);
    const F=(z,p)=>keys(norm(minus(p,z)));
    const idx=new Map();
    G.forEach((q,j)=>{
      const k=F(y,q);
      if(!idx.has(k))idx.set(k,[]);
      idx.get(k).push(j);
    });
    const got=G.map(p=>idx.get(F(x,p))??[]);
    if(maps){
      const want=G.map(p=>[...new Set(maps.map(T=>ids.get(keys(T(p).flat())))
        .filter(j=>j!==undefined))].sort((a,b)=>a-b));
      assert.deepEqual(got,want,name);
    }else if(degree===3){
      assert.equal(got.flat().length,0,name);
    }else{
      // Check the reduced conic independently for each recorded match.
      for(let i=0;i<G.length;i++) for(const j of got[i]){
        const [[a],[b]]=G[i].map(z=>[z[0]/7n]);
        const [[c],[e]]=G[j].map(z=>[z[0]/7n]);
        const s=2n*c-e;
        assert.equal(2n*a-b,2n*s,name);
        assert.equal(s*s+b*b-e*e,8n,name);
        unequalQuadraticHits++;
      }
    }
    lookups+=G.length;
  }
}
assert.ok(unequalQuadraticHits>0);
console.log({lookups, unequalQuadraticHits});
