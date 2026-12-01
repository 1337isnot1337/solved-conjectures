// Erdős #132: exact diagnostics for slicing collision tuples along short directions.
// Run: node 132-denominator-minima-check.mjs
import assert from 'node:assert/strict';
const G=(a,b)=>a*a-a*b+b*b;
const V=(a,b)=>[BigInt(a),BigInt(b)];
const check=(L,d,cy)=>{
  const E=[];
  for(let a=-L;a<=L;a++) for(let b=-L;b<=L;b++) E.push(V(a,b));
  // x=(1/d,0), y=(cy/d,0) in the Eisenstein basis.
  const F=([a,b],c)=>G(d*a-c,d*b);
  const rev=new Map();
  for(const q of E){
    const f=F(q,cy);
    if(!rev.has(f))rev.set(f,[]);
    rev.get(f).push(q);
  }
  const nullSlices=new Map(), nonNullSlices=new Map();
  let exceptional=0, regular=0;
  for(const p of E) for(const q of rev.get(F(p,1n))??[]){
    const [a,b]=p, [c,e]=q;
    assert.equal((d*(2n*a-b-cy*(2n*c-e))-(1n-cy*cy))%(d*d),0n);
    // u=(1,0,1,0) is null for the split leading form.
    // Test that a nonzero slope slice contains at most one collision.
    const slope=2n*d*d*(a-c)-d*d*(b-e)+2n*d*(cy-1n);
    const ns=[a-c,b,e].join();
    if(slope){
      assert.ok(!nullSlices.has(ns));
      nullSlices.set(ns,true);
      regular++;
    }else{
      exceptional++;
      if(cy===1n){
        // In this family the exceptional hyperplane factors exactly as
        // q=p or q=conj(p).
        assert.ok((c===a&&e===b)||(c===a-b&&e===-b));
      }
    }
    // w=(1,2,0,0) is never null and is in the residue kernel for all d.
    const os=[b-2n*a,c,e].join();
    const count=(nonNullSlices.get(os)??0)+1;
    assert.ok(count<=2);
    nonNullSlices.set(os,count);
  }
  return [E.length,regular,exceptional];
};
const total=[0,0,0];
for(const L of [4,11,22,37]) for(const d of [1n,3n,5n,13n,1000000000039n])
  for(const cy of [1n,-1n,2n]){
    const hit=check(L,d,cy);
    hit.forEach((n,i)=>total[i]+=n);
  }
assert.ok(total[1]>0&&total[2]>0);
console.log({lookups:total[0],regular:total[1],exceptional:total[2]});
