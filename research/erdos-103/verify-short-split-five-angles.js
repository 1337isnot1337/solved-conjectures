
// Verifies the cyclic short-split flux numerator by exact coefficient arithmetic.
function run(m){
const V=2*m-2;
const main=new Map([[0n,1n]]);
const basis = Array.from({length:V},(_,i)=>BigInt(m+1)**BigInt(i));
const combine=(A,B,k=1n)=>{const C=new Map(A);for(const [u,v] of B){const w=(C.get(u)||0n)+k*v;if(w)C.set(u,w);else C.delete(u);}return C;};
const mul=(A,B)=>{const C=new Map();for(const [u,v] of A)for(const [p,q] of B){const x=u+p,w=(C.get(x)||0n)+v*q;if(w)C.set(x,w);else C.delete(x);}return C;};
const prod=A=>A.reduce(mul,main);
const det=(i,j)=>{const l=i%m,r=j%m,C=new Map();if(l===m-1||r===m-1){C.set(basis[l]+basis[r],1n);return C;}for(let k=Math.min(l,r);k<Math.max(l,r);k++)C.set(basis[l]+basis[r]+basis[m+k],1n);return C;};
const seq=Array.from({length:m},(_,i)=>i);
const c=seq.map(i=>det(i,i+1)),d=seq.map(i=>det(i,i+2));
const a=seq.map(i=>combine(c[i],d[i])),b=seq.map(i=>combine(c[i],d[(i+m-1)%m]));
const delta=combine(prod(a),prod(b));let poly=combine(new Map(),delta,BigInt((m-1)/2));
for(const i of seq)for(const k of seq){
 const term=prod([d[i],...seq.slice(0,k).map(l=>b[(i-l+m)%m]),...seq.slice(k+1).map(l=>a[(i-l+m)%m])]);
 poly=combine(poly,term,k%2?1n:-1n);
}
const values=[...poly.values()];
return {m,terms:values.length,negative:values.filter(x=>x<0n).length,max:Number(values.reduce((a,b)=>a>b?a:b,0n))};
}

const results=[3,5,7].map(run);
if(results[0].terms!==1||results[0].negative||results[1].terms!==90||results[1].negative)throw Error("Certificate mismatch");
console.log(JSON.stringify(results));
