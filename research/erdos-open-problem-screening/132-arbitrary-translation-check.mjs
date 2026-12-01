// Exact checks of Erdős #132's arbitrary-translation projection and slicing.
// No floating-point distance comparisons or Lean.
import assert from "node:assert/strict";
const abs=x=>x<0n?-x:x;
const igcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x;};
const mul=([x,y],[s,t])=>[x*s-3n*y*t,x*t+y*s];
const conj=([x,y])=>[x,-y];
const sub=([x,y],[s,t])=>[x-s,y-t];
const grid=L=>Array.from({length:(2*L+1)**2},(_,i)=>[
  BigInt(Math.floor(i/(2*L+1))-L),BigInt(i%(2*L+1)-L)]);
function coeffs([u,v],[s,r],J) {
  // c=J sqrt(2), t=(1+i sqrt(2))/sqrt(3).
  // Coefficients in 1,sqrt(2),sqrt(3),sqrt(6), scaled by 3.
  return [3n*(u*u+3n*v*v+s*s+3n*r*r+4n*J*r+2n*J*J),
    6n*(u*(J+r)-v*s),-2n*u*s-6n*v*r,-2n*J*s];
}
let pairs=0,fibres=0,collisions=0,singular=0,regular=0;
for(let L=1;L<=8;++L)for(const J of [0n,1n,-2n,(1n<<93n)+1n]){
  const pts=grid(L), groups=new Map();
  for(const x of pts)for(const y of pts){
    const k=coeffs(x,y,J).join(",");
    const hits=groups.get(k);
    if(hits) hits.push([x,y]); else groups.set(k,[[x,y]]);
  }
  for(const group of groups.values()){
    fibres++;if(group.length>1)collisions++;
    const [x0,y0]=group[0];
    for(const [x,y] of group){
      ++pairs;
      const h=sub(x,x0),j=sub(y,y0), product=mul(h,conj(j));
      const g=mul(x0,conj(j)),f=mul(h,conj(y0));
      f[1]-=J*h[0];
      assert.deepEqual(product,[-f[0]-g[0],-f[1]-g[1]]);
      const [u,v]=x;
      const D=-u*u-3n*v*v;
      if(D===0n){singular++;continue;}
      regular++;
      // The matrix of j -> (h+x0) conjugate(j).
      const A=-f[0],B=-f[1];
      assert.equal((-u*A-3n*v*B),D*j[0]);
      assert.equal((u*B-v*A),D*j[1]);
    }
  }
}
let arithmetic=0,twoRoots=0,divisors=0,constant=0;
for(let n=-1000n;n<=1000n;++n){
  // Three synthetic slices: uniform, common-factor cancellation, and
  // nonsingular coprime numerator/denominator with no nonzero integral root.
  if(n!==0n){
    const d=-3n*n*n;
    assert.equal((-3n*n*n)/d,1n);
    constant++;
  }
  if(n!==0n&&n!==1n){
    const K=840n,Q=n-1n,P=K*n;
    assert.equal(igcd(Q,P),igcd(Q,K));
    if(P%Q===0n){assert.equal(K%Q,0n);divisors++;}
  }
  const d=1n+3n*n*n;
  assert.equal(igcd(n,d),1n);
  if(n%d===0n)assert.equal(n,0n);
  if(3n-3n*n*n===0n){++twoRoots;assert.equal(abs(n),1n);}
  ++arithmetic;
}
assert(regular>0&&singular>0&&collisions>0&&constant>0&&divisors>0);
assert.equal(twoRoots,2);
console.log({pairs,fibres,collisions,singular,regular,arithmetic,constant,divisors,twoRoots});
