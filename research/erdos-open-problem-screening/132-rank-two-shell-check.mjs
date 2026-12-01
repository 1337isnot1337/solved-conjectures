// Erdős #132: exact diagnostics for rank-two cross-distance collisions.
// Run: node 132-rank-two-shell-check.mjs
import assert from 'node:assert/strict';

// Q(sqrt(2),sqrt(5)), represented on basis 1,sqrt(2),sqrt(5),sqrt(10).
// All pins and grid points use a common denominator of 7.
const C=n=>[BigInt(n),0n,0n,0n];
const add=(a,b)=>a.map((z,i)=>z+b[i]);
const sub=(a,b)=>a.map((z,i)=>z-b[i]);
const sc=(a,k)=>a.map(z=>z*BigInt(k));
const mul=(a,b)=>{
  const c=C(0);
  for(let i=0;i<4;i++) for(let j=0;j<4;j++)
    c[i^j]+=a[i]*b[j]*BigInt((i&j&1?2:1)*(i&j&2?5:1));
  return c;
};
const vadd=(p,q)=>p.map((a,i)=>add(a,q[i]));
const vsub=(p,q)=>p.map((a,i)=>sub(a,q[i]));
const conj=([a,b])=>[sub(a,b),sc(b,-1)];
const emul=([a,b],[c,d])=>[sub(mul(a,c),mul(b,d)),sub(add(mul(a,d),mul(b,c)),mul(b,d))];
const norm=([a,b])=>sub(add(mul(a,a),mul(b,b)),mul(a,b));
const d2=(p,q)=>norm(vsub(p,q));
const cp=(a,b)=>[C(a),C(b)];
const x=[[0n,7n,7n,0n],[0n,0n,14n,0n]];
const shear=[[0n,14n,7n,0n],[0n,0n,14n,0n]];
const distinctPlane=[[0n,7n,0n,7n],[0n,0n,0n,14n]];
const rot=p=>emul(cp(3,-5),p).map(a=>a.map(z=>{
  assert.equal(z%7n,0n);return z/7n;
})); // conj(3+omega) / (3+omega), norm denominator ideal 7
const shift=cp(7,-14);
const maps=[
  ['identity',x,p=>p],
  ['shift',vadd(x,shift),p=>vadd(p,shift)],
  ['rotation',rot(x),rot],
  ['reflection',vadd(rot(conj(x)),shift),p=>vadd(rot(conj(p)),shift)],
  ['nonisometric same residue plane',shear,null],
  ['different residue plane',distinctPlane,null],
];
let comparisons=0;
for(const L of [4,9,18,30]){
  const grid=[];
  for(let a=-L;a<=L;a++) for(let b=-L;b<=L;b++) grid.push(cp(7*a,7*b));
  const ds=grid.map(p=>d2(x,p));
  assert.equal(new Set(ds.map(a=>a.slice(1).join())).size,grid.length);
  const index=new Map(grid.map((p,i)=>[p.flat().join(),i]));
  for(const [name,y,T] of maps){
    const vals=grid.map((q,i)=>[d2(y,q).join(),i]);
    const inv=new Map(vals);
    assert.equal(inv.size,grid.length);
    const actual=ds.flatMap((d,i)=>{
      const j=inv.get(d.join());
      return j===undefined?[]:[[i,j]];
    });
    if(T){
      const expected=grid.flatMap((p,i)=>{
        const j=index.get(T(p).flat().join());
        return j===undefined?[]:[[i,j]];
      });
      assert.deepEqual(actual,expected,name);
    }else{
      assert.ok(actual.length<=2*(2*L+1),name);
      if(name.startsWith('nonisometric')){
        const residues=new Map(vals.map(([a,j])=>[a.split(',').slice(1).join(),j]));
        assert.ok(ds.filter(a=>residues.has(a.slice(1).join())).length>actual.length);
      }
    }
    comparisons+=grid.length;
  }
}
console.log({comparisons,cases:maps.length});
