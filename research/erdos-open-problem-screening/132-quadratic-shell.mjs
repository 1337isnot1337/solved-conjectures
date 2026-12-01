// Erdős #132: exact checks of the quadratic pinned-overlap identities.
// Coordinates (x,y) have norm x²+3y²; the real coefficient field is Q(sqrt(2)).
import assert from 'node:assert/strict';
const dot=([x,y],[u,v])=>x*u+3n*y*v;
const sub=([x,y],[u,v])=>[x-u,y-v];
const norm=(x)=>dot(x,x);
const perp=([x,y])=>[-3n*y,x]; // equal perpendicular length after dividing by sqrt(3)
function spectrum(A,B,L,h=2n) {
  const result=new Map();
  for(const a of L) {
    const e=sub(a,A), x=dot(e,B), y=dot(e,perp(B));
    const r=norm(e)+h*norm(B), b=-2n*x;
    if(b===0n)continue;
    const key=r+','+b;
    if(!result.has(key))result.set(key,[]);
    result.get(key).push([x,y]);
  }
  assert.ok([...result.values()].every(v=>v.length<=2));
  return result;
}
const grid=(w,h,dx,dy)=>Array.from({length:w*h},(_,i)=>[BigInt(i%w)+dx,BigInt(Math.floor(i/w))+dy]);
const core=grid(24,21,-11n,-10n), translated=grid(23,20,-29n,17n);
let checks=0, sameNorm=0, diffNorm=0, exceptional=0;
const dirs=[[2n,0n],[1n,1n],[-1n,1n],[-2n,0n],[-1n,-1n],[1n,-1n]];
for(let i=0;i<240;i++){
  const B=dirs[i%6],C=dirs[(5*i+1)%6].map(x=>x*BigInt(i%3===0?1:2));
  const M=norm(B), T=norm(C), a=BigInt(i%17)-8n;
  const shift=i>=216 ? 2n**180n : 0n;
  const P=spectrum([a+shift,a%3n],B,core);
  const Q=spectrum([a-20n+shift,a+26n],C,translated);
  for(const [d,items] of P)for(const [x,y] of items)for(const [z,v] of Q.get(d)??[]){
    checks++;
    assert.equal(x,z);
    const rhs=3n*(M-T)*(x*x-2n*M*T);
    assert.equal(T*y*y-M*v*v,rhs);
    if(M===T){sameNorm++;assert.equal(y*y,v*v)}
    else {diffNorm++;exceptional+=+(rhs===0n);}
  }
}
// Equal cross/outside squared labels can in fact have unequal radical-vector norm.
const X=[-7n,0n],U=[7n,0n],Y=[5n,4n],V=[-5n,-2n];
assert.equal(norm(X)+2n*norm(U),norm(Y)+2n*norm(V));
assert.equal(dot(X,U),dot(Y,V));
assert.notEqual(norm(U),norm(V));
// Exceptional slices do exist in other quadratic fields: delta=3, x=z=3.
const F=spectrum([0n,0n],[1n,0n],[[3n,0n]],3n);
const H=spectrum([0n,0n],[0n,1n],[[0n,1n]],3n);
assert.deepEqual([...F.keys()],["12,-6"]);
assert.deepEqual([...F.keys()],[...H.keys()]);
assert.ok(sameNorm>0&&diffNorm>0);
console.log(JSON.stringify({pinModels:240,checks,sameNorm,diffNorm,exceptional}));
