// Erdős #132: exact diagnostics for the rational high-denominator reduction.
// Run: node 132-rational-denominator-check.mjs
import assert from 'node:assert/strict';
const V=(a,b)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a+c,b+d];
const sub=([a,b],[c,d])=>[a-c,b-d];
const sc=([a,b],s)=>[a*s,b*s];
const norm=([a,b])=>a*a-a*b+b*b;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d];
const cj=([a,b])=>[a-b,-b];
const rot=p=>mul(V(3,-5),p);
const P=1000000000039n, B=7n*P;
const N=(p,x)=>norm(sub(sc(p,B),x));
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const den=([a,b])=>B/gcd(gcd(B,2n*a-b),2n*b-a);
const rank=rows=>{
  const a=rows.map(r=>r.slice());
  let i=0;
  for(let j=0;j<4&&i<a.length;j++){
    const k=a.findIndex((row,h)=>h>=i&&row[j]!==0n);
    if(k<0)continue;
    [a[i],a[k]]=[a[k],a[i]];
    for(let h=i+1;h<a.length;h++){
      if(a[h][j]===0n)continue;
      a[h]=a[h].map((v,l)=>a[i][j]*v-a[h][j]*a[i][l]);
      const g=a[h].reduce(gcd,0n);
      if(g)a[h]=a[h].map(v=>v/g);
    }
    i++;
  }
  return i;
};
const x=V(7,0), t=V(1,-2);
const y=add(V(3,-5),sc(t,B)); // rotation applied to x and then translated
const big=V(7*10000,7);
const cases=[
  ['small denominator spans full',V(0,0),V(0,0),4,'full'],
  ['two rational isometries',x,y,3,'isometry'],
  ['distinct large-denominator projections',big,big,2,'diagonal'],
  ['unequal squared numerator residues',x,V(14,0),0,'empty'],
];
let lookups=0,matches=0;
for(const L of [4,9,18,30]){
  const grid=[];
  for(let a=-L;a<=L;a++)for(let b=-L;b<=L;b++)grid.push(V(a,b));
  for(const [name,xp,yp,r,mode] of cases){
    const idx=new Map();
    for(const q of grid){
      const v=N(q,yp);
      if(!idx.has(v))idx.set(v,[]);
      idx.get(v).push(q);
    }
    const tuples=[];
    for(const p of grid){
      const qs=idx.get(N(p,xp))??[];
      for(const q of qs){
        tuples.push([...p,...q]);
        if(mode==='isometry'){
          const expected=[add(rot(p),sc(t,7n)),add(rot(cj(p)),sc(t,7n))];
          assert.ok(expected.some(z=>z.toString()===sc(q,7n).toString()),name);
        }else if(mode==='diagonal'){
          assert.deepEqual(p,q,name);
        }else if(mode==='empty'){
          assert.fail(name);
        }
      }
    }
    const actual=rank(tuples.slice(1).map(a=>a.map((v,i)=>v-tuples[0][i])));
    assert.equal(actual,r,name);
    if(xp[0]!==0n)assert.ok(den(xp)>BigInt((8*L)**4),name);
    lookups+=grid.length;
    matches+=tuples.length;
  }
}
console.log({lookups,matches});
