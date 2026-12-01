// Erdős #132: exact diagnostic for the affine-residue envelope and one-shell budget.
// Coordinates (x,y) stand for x+i*sqrt(3)*y; T is transcendental.
// Labels are coefficient vectors of squared distance in Q[T], compared exactly.
// Run: node 132-residue-envelope.mjs
import assert from 'node:assert/strict';

const p = (x,y,b=0,d=0,c=0,e=0) => [[x,b,c],[y,d,e]];
const key = a => a.join(',');
const grid = (w,h) => Array.from({length:w*h}, (_,i)=>p(i%w,Math.floor(i/w)));
function normdiff(a,b) {
  const v=[0,0,0,0,0];
  for (let t=0;t<2;t++) for(let i=0;i<3;i++) for(let j=0;j<3;j++)
    v[i+j]+=(t===0?1:3)*(a[t][i]-b[t][i])*(a[t][j]-b[t][j]);
  return v;
}
function candidateLabels(core,chosen,w) {
  const seen=new Set(), fibers=[0,0,0];
  let bound=0, checked=0;
  for(const [j,b] of chosen.entries()) {
    const rank=+(b[0][1]*b[1][2]!==b[0][2]*b[1][1])+1;
    const after=new Set(), m=new Map();
    let newIrrationalPairs=0;
    for(const a of core) {
      const v=normdiff(a,b), k=key(v);
      if(!v.slice(1).some(Boolean)) continue;
      m.set(k,(m.get(k)??0)+1);
      if(!seen.has(k)) { newIrrationalPairs++; after.add(k); }
      checked++;
    }
    assert.ok([...m.values()].every(t=>t<=3-rank));
    assert.ok(newIrrationalPairs>=core.length-(j+1)*w);
    const increment=Math.max(0,Math.ceil((core.length-(j+1)*w)/(3-rank)));
    assert.ok(after.size>=increment);
    bound+=increment;
    for(const k of after) seen.add(k);
    fibers[rank]+=m.size;
  }
  assert.ok(seen.size>=bound);
  return [checked,bound,seen.size];
}

let cross=0, budgets=0, improvements=0;
for(const [w,h] of [[5,5],[5,9],[9,11],[16,17],[21,19]]) {
  const core=grid(w,h), W=Math.max(w,h);  // each line meets at most W grid points
  const radius=[[2,0],[1,1],[-1,1],[-2,0],[-1,-1],[1,-1]];
  for(let seed=0;seed<32;seed++) {
    // Two rank-two parallel distinct planes, then rank-one rows outside them.
    // Residue is the coefficient list (T,T^2,T^3,T^4).
    const probes=[p(seed,0,1,0,0,1),p(0,seed,2,0,0,1),
      p(seed,-seed,1,0),p(seed,0,2,0),p(0,seed,0,0,1,0)];
    cross+=candidateLabels(core,probes,W)[0];

    // In the shell experiment the six nonzero coefficient classes have norm 4.
    const outside=[];
    const weights=radius.map((_,j)=>w===21 && seed<4 ? 42+(j+seed)%6 : 1+((seed+7*j)%11));
    for(const [j,[b,d]] of radius.entries()) for(let i=0;i<weights[j];i++)
      outside.push(p(2*i-j,i*i%37-j,b,d));
    const m=core.length,k=outside.length,N=m+k, all=[...core,...outside];
    const counts=new Map(), crossPal=new Set();
    let shellEdges=0;
    for(let i=0;i<N;i++) for(let j=0;j<i;j++){
      const v=normdiff(all[i],all[j]), label=key(v);
      counts.set(label,(counts.get(label)??0)+1);
      if(v[2]===4) {
        if(j<m && i>=m) crossPal.add(label);
        if(j>=m) shellEdges++;
      }
    }
    const numerator=Math.max(0,Math.ceil((m-W)/2));
    const expected=weights.reduce((z,n,j)=>z+n*weights[(j+1)%6],0);
    assert.equal(shellEdges,expected);
    assert.ok(shellEdges<=Math.floor(k*k/4));
    assert.ok(crossPal.size>=numerator);
    assert.ok([...crossPal].filter(label=>counts.get(label)>N).length
       <=Math.floor((m*k+shellEdges)/(N+1)));
    if(numerator>=2+Math.floor((m*k+Math.floor(k*k/4))/(N+1))) {
      assert.ok([...crossPal].filter(label=>counts.get(label)<=N).length>=2);
      improvements+=+(numerator<2+Math.floor((m*k+k*(k-1)/2)/(N+1)));
    }
    budgets++;
  }
}
console.log(JSON.stringify({cross,budgets,improvements}));
