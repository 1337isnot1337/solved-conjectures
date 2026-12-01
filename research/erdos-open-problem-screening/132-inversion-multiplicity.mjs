// Erdős dot 2, Erdős #132. Common distance classes under inversion and
// first-order Möbius motions. Exact integer arithmetic; run with Node.js.
import assert from 'node:assert/strict';

const rays=[[1n,0n],[0n,1n],[1n,1n],[1n,-1n],[2n,3n],[-3n,2n]];
const norm=(x,y,d)=>x*x+d*y*y;
function add(m,k){m.set(k,(m.get(k)||0)+1);}
function check(P,o,d) {
  const n=P.length;
  const X=P.map(([x,y])=>[x-o[0],y-o[1]]);
  const radial=X.map(([x,y])=>norm(x,y,d));
  assert.ok(radial.every(a=>a>0n));
  const eq=new Map(), old=new Map(), midpoint=rays.map(()=>new Map());
  const split=new Map(), ms=new Map();
  let edges=0;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++) {
    const [x,y]=X[i],[u,v]=X[j],a=radial[i],b=radial[j], f=a*b;
    const r=norm(x-u,y-v,d);
    assert.ok(r>0n);
    // Inversion I(x)=x/norm(x); verify |I(x)-I(u)|^2=r/(a*b).
    assert.equal(norm(b*x-a*u,b*y-a*v,d),r*f);
    add(eq,r+':'+f);
    add(old,r);
    if(!split.has(r)){split.set(r,new Set());ms.set(r,[]);}
    split.get(r).add(f);
    ms.get(r).push([x+u,y+v]); // doubled midpoint
    rays.forEach(([p,q],k)=>add(midpoint[k],r+':'+(p*(x+u)+q*(y+v))));
    edges++;
  }
  const largest=Math.max(...eq.values());
  assert.ok(largest<=n);
  for(const m of midpoint)assert.ok([...m.values()].every(e=>e<=n));
  let rich=0;
  for(const [r,k] of old)if(k>n){
    rich++;
    assert.ok(split.get(r).size>=Math.ceil(k/n));
    const L=ms.get(r), [x,y]=L[0];
    const [u,v]=L.find(([a,b])=>a!==x||b!==y);
    assert.ok(L.some(([a,b])=>(u-x)*(b-y)!==(v-y)*(a-x)));
  }
  return {largest,rich,edges};
}
let state=20889;
function rng(k){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%k;}
let configurations=0,edges=0,richClasses=0;
const grid=Array.from({length:36},(_,i)=>[BigInt(i%6),BigInt(i/6|0)]);
for(let t=0;t<1300;t++){
  const P=grid.filter(()=>rng(11)<5+t%6);
  if(P.length<5)continue;
  const o=[-1n-BigInt(rng(7)),-1n-BigInt(rng(7))];
  const result=check(P,o,BigInt(1+t%4));
  configurations++; edges+=result.edges; richClasses+=result.rich;
}
const hex=[[2n,0n],[1n,1n],[-1n,1n],[-2n,0n],[-1n,-1n],[1n,-1n]];
const sharp=check(hex,[0n,0n],3n).largest;
assert.equal(sharp,6);
assert.ok(richClasses>0);
console.log(JSON.stringify({configurations,edges,richClasses,sharp}));
