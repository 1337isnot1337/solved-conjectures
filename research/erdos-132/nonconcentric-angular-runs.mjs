import assert from "node:assert/strict";
// Erdős #132 partial: finite algebra checks for nonconcentric circular runs.
const sub=([a,b],[c,d])=>[a-c,b-d], det=([a,b],[c,d])=>a*d-b*c;
const T=[[0,0],[1,0],[-1,0],[0,1],[0,-1],[1,-1],[-1,1]];
const key=v=>v.join(",");
const D=[...new Map(T.flatMap(a=>T.filter(b=>key(a)!==key(b)).map(b=>sub(a,b))).map(v=>[key(v),v])).values()];
const maxdet=Math.max(...D.flatMap(a=>D.map(b=>Math.abs(det(a,b)))));
assert(maxdet===4);
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const conj=([a,b])=>[a,-b];
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-a,-b];
const zero=([a,b])=>a===0n&&b===0n;
let autocor=0, mono=0;
const vectors=[[1n,0n],[1n,2n],[0n,-2n],[-2n,3n],[3n,-1n]];
for(let a=-7;a<=7;a++)for(let b=-7;b<=7;b++)if(a||b){
  for(const C of vectors)for(const u of vectors)for(const v of vectors){
    const p=new Map();
    for(const [k,h] of [[0,C],[b,u],[-a,neg(v)]])p.set(k,add(p.get(k)||[0n,0n],h));
    const nonzero=[...p].filter(([,k])=>!zero(k)).sort(([i],[j])=>i-j);
    const corr=new Map();
    for(const [i,f] of nonzero)for(const [j,g] of nonzero)corr.set(i-j,add(corr.get(i-j)||[0n,0n],mul(f,conj(g))));
    const constant=[...corr].every(([k,z])=>k===0||zero(z));
    const expected=(a===0&&zero(add(C,neg(v))))||(b===0&&zero(add(C,u)))||(a===-b&&zero(add(u,neg(v))));
    assert(constant===(nonzero.length===1)&&constant===expected);
    autocor++;mono+=Number(constant);
  }
}
const B=13n,Z=[12n,5n],L=30,power=[[1n,0n]];
for(let i=0;i<L;i++)power.push(mul(power.at(-1),Z));
const sc=(a,s)=>a.map(t=>t*s);
const make=(c,w,i)=>add(sc(c,B**BigInt(L)),sc(mul(w,power[i]),B**BigInt(L-i)));
const d2=(a,b)=>a.reduce((s,x,i)=>s+(x-b[i])**2n,0n);
const center=[1n,0n], base=[0n,0n];
let ordinary=0,largest=0,skipped=0,fixtures=0;
for(const c of [[1n,0n],[2n,1n],[3n,-1n]])for(const r of [1n,2n,3n])for(const s of [1n,2n,3n]){
  const C=sc(c,B**BigInt(L)),B0=sc(base,B**BigInt(L)),labels=new Map();
  for(let i=0;i<25;i++)for(let j=0;j<25;j++){
    const p=make(base,[r,0n],i),q=make(c,[s,0n],j);
    if(d2(p,C)===0n||d2(q,B0)===0n||d2(p,add(q,neg(C)))===0n){skipped++;continue;}
    const d=d2(p,q);labels.set(d,(labels.get(d)||0)+1);ordinary++;
  }
  largest=Math.max(largest,...labels.values());fixtures++;
}
assert(ordinary>0&&skipped>0&&largest<10);
console.log({maxdet,autocor,mono,ordinary,skipped,largest,fixtures});
