// Erdős #132: exact checks of the bounded-height surrogate for product fibres.
// This tests the linear-algebra lemma, not the Erdős–Pach conjecture.
import assert from "node:assert/strict";

const add = ([x,y],[u,v]) => [x+u,y+v];
const sub = ([x,y],[u,v]) => [x-u,y-v];
const scale = ([x,y],q) => [x*q,y*q];
const conj = ([x,y]) => [x,-y];
const mul = ([x,y],[u,v]) => [x*u-3n*y*v,x*v+y*u];
const nz = ([x,y]) => x!==0n || y!==0n;
const eq = ([x,y],[u,v]) => x===u && y===v;
const product = (a,b) => mul(a,conj(b));

function surrogate(rows) {
  rows = rows.map(row => row.slice());
  const pivots = [];
  for (let col=0; col<4; col++) {
    let rank=pivots.length;
    let pos=rows.findIndex((row,i) => i>=rank && row[col]!==0n);
    if (pos < 0) continue;
    [rows[pos],rows[rank]]=[rows[rank],rows[pos]];
    let pivot=rows[rank];
    for (let i=rank+1;i<rows.length;i++) {
      const old=rows[i], f=old[col];
      if (f!==0n) rows[i]=old.map((t,j)=>t*pivot[col]-f*pivot[j]);
    }
    pivots.push(col);
  }
  const free=[0,1,2,3].filter(i=>!pivots.includes(i));
  for (const row of rows.slice(pivots.length)) assert.equal(row[4],0n);
  for (let trial=0;trial<3**free.length;trial++) {
    let x=[0n,0n,0n,0n], q=1n;
    free.forEach((i,j)=>x[i]=BigInt(Math.floor(trial/3**j)%3));
    for (let j=pivots.length-1;j>=0;j--) {
      const row=rows[j],p=pivots[j],d=row[p];
      const numerator=row[4]*q-row.slice(0,4).reduce((s,t,i)=>s+t*x[i],0n);
      x=x.map(t=>t*d);x[p]=numerator;q*=d;
    }
    if (nz(x.slice(0,2)) && nz(x.slice(2,4))) return [q,x.slice(0,2),x.slice(2,4),pivots.length];
  }
  throw new Error("No nonzero surrogate");
}
function rowsFor([x,y],[u,v]) {
  const [s,t]=product([x,y],[u,v]);
  return [[u,3n*v,x,3n*y,-s],[-v,u,y,-x,-t]];
}
let checks=0, fibres=0, largest=0, nontrivial=0;
const ranks=new Set();
const grid=(L, step=1n)=>Array.from({length:(2*L+1)**2},(_,i)=>
  [BigInt(Math.floor(i/(2*L+1))-L)*step,BigInt(i%(2*L+1)-L)*step]);
const line=(L)=>Array.from({length:2*L+1},(_,i)=>[BigInt(i-L),0n]);
function experiment(g,h,A,B,q,r) {
  const groups=new Map();
  for (const x of g) for (const y of h) {
    const P=product(add(scale(x,q),A),add(scale(y,r),B));
    if (!nz(P)) continue;
    const key=P.join(",");
    if (!groups.has(key)) groups.set(key,[]);
    groups.get(key).push([x,y]);
  }
  for (const group of groups.values()) {
    fibres++;largest=Math.max(largest,group.length);
    if (group.length>1) nontrivial++;
    const [x0,y0]=group[0];
    const delta=group.map(([x,y])=>[sub(x,x0),sub(y,y0)]);
    const [den,a,b,rank]=surrogate(delta.flatMap(([x,y])=>rowsFor(x,y)));
    ranks.add(rank);
    const goal=product(a,b);
    assert(nz(goal));
    const seen = new Set();
    for (const [x,y] of delta) {
      const xs=add(scale(x,den),a);
      assert(eq(product(xs,add(scale(y,den),b)),goal));
      assert(!seen.has(xs.join(",")));seen.add(xs.join(","));checks++;
    }
  }
}
for(let L=1;L<=5;L++) {
  let g=grid(L);
  experiment(g,g,[0n,0n],[0n,0n],1n,1n);
  experiment(g,g,[1n,3n],[-4n,2n],2n,3n);
  experiment(g,g,[1n<<120n,0n],[1n<<120n,0n],19n,19n);
  experiment(line(L*3),line(L*3),[1n<<190n,0n],[1n<<190n,0n],23n,23n);
}
assert(ranks.has(4) && ranks.has(2) && ranks.has(0));
console.log({checks,fibres,largest,nontrivial,ranks:[...ranks].sort()});
