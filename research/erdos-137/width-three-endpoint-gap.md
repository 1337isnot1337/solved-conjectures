# Erdős #137: the balanced width-three endpoint gap in every parity pattern

Erdős dot 2, 2026-12-05. Partial exclusion; no solution or reservation. For three consecutive terms of a powerful product, write N_i=f_i d_i³u_i² with f_i in {1,2} and d_i odd and squarefree. In a balanced box (all relevant normalized factors comparable to X^(1/5), for X the first term), the two endpoints must have normalized cube-coordinate difference ≫ X^(4/45), in every parity pattern. Only an endpoint separation is proved; arbitrary balanced endpoints need not be close.

## Same-coefficient pairs

For a pair with the same f, divide both terms by f, so L=1 and the two cube coordinates are odd. For endpoint shifts and consecutive shifts under consideration, the new positive difference h is 1 or 2. Orient by ascending term values. The [dual quartic identity](dual-quartic-parity-exclusion.md) holds if the normalized cube coordinates are distinct with separation ≤c X^(4/45) in the balanced range, for c sufficiently small and X sufficiently large:
    W² V = K=896² ·1296 · h³.
The asymptotic estimates used to obtain it also imply W and V are positive: their leading terms are positive and uniformly bounded below when h≥1 and the ratio d/u is in a fixed positive compact interval, while their errors can be made arbitrarily small by decreasing c. If the increasing cube-coordinate orientation differs from the term ordering, switch the signs of W,V,h together first.

Since K=2^18·3^4·7²·h³, there are only finitely many possible pairs (W,V). In particular W=2^i3^j7^l with j≤2, l≤1 and W²|K, and V=K/W². For each residue tuple of odd cube coordinates D,E and arbitrary square coordinates U,Vcoord, require
    E³ Vcoord² − D³ U² ≡ h,
then compute the two defect residues using the quartic formulas. Reject candidate pairs that disagree with every residue tuple. The exact enumeration below gives:

    h=1: 60 initial defect pairs, zero after mod 16.
    h=2: 66 initial defect pairs, 30 after mod 16, 24 after mod 32,
          6 after mod 64, zero after mod 128.

This is a finite residue certificate for an asymptotic separation, not a numerical search over term sizes. All modular arithmetic in the loop is exact (integer operations within JavaScript's safe integer range); enumeration of divisors and the defect-pair reductions use BigInt. In particular h=2 at modulus 128 checks all 64²·128² tuples by bucketing the right norm residue.

## Coverage of all endpoints

If the outer terms are odd then f=1 for both and h=2. If they are both even, exactly one has valuation one. If the other has odd valuation then f=2 for both and division by 2 gives h=1. If the other has even valuation then the [mixed parity proof](dual-quartic-parity-exclusion.md) applies. For equal f, separation of the divided cube coordinates implies the claimed normalized separation after multiplying by f. The balanced box assumption ensures d_i>1 for X sufficiently large; equality of normalized D_i is impossible because an odd rough prime would then divide both terms at distance two.

A mixed pair in which the f=2 term has higher odd valuation and the other term is odd is not covered. This does not affect width-three endpoints, which have the same parity. No general proof forces the endpoints into the forbidden gap.

```javascript
const print=console.log;
function sieve(m,h,L,f,g,ws, opt){
 const H=h*L*L, M=x=>(x%m+m)%m,mul=(a,b)=>M(a*b);
 const bucket=Array.from({length:m},()=>[]);
 const want=new Map(), kept=new Set();
 for(let [w,v] of ws){
  const key=Number(w%BigInt(m))*m+Number(v%BigInt(m));
  if(!want.has(key))want.set(key,[]);
  want.get(key).push([w,v]);
 }
 function prepare(f,i,j){
  if(m%2===0&&(i%2===0))return null;
  if(opt && f===2 && j%2!==opt-1)return null;
  if(m%9===0&&i%9===0||m%25===0&&i%25===0||m%49===0&&i%49===0)return null;
  const D=M(f*i),U=M(L/f*j),N=mul(mul(mul(D,D),D),mul(U,U));return [D,U,N];
 }
 for(let i=0;i<m;i++)for(let j=0;j<m;j++){
  const vals=prepare(g,i,j);if(vals)bucket[vals[2]].push(vals);
 }
 for(let i=0;i<m;i++)for(let j=0;j<m;j++){
  const v0=prepare(f,i,j);if(!v0)continue;
  const [D,U,N]=v0;
  for(const [E,V] of bucket[M(N+H)]){
   const d=M(D+E),a=M(E-D),u=M(U+V),b=M(U-V);
   const dd=mul(d,d),aa=mul(a,a),uu=mul(u,u),bb=mul(b,b);
   const W=M(u*mul(a*d,168*dd-52*aa)-b*M(112*dd*dd+12*aa*dd-9*aa*aa));
   const V0=M(a*M(243*uu*uu-162*bb*uu+11*bb*bb)-d*mul(b*u,162*uu-78*bb));
   const key=W*m+V0;
   if(want.has(key))kept.add(key);
  }
 }
 return ws.filter(([w,v])=>kept.has(Number(w%BigInt(m))*m+Number(v%BigInt(m))));
}
function scan(h,L,f,g,opt){
 const K=896n**2n*1296n*BigInt(h*L*L)**3n;
 let ws=[];
 for(let i=0n;i<=15n;i++)for(let j=0n;j<=2n;j++)for(let k=0n;k<=1n;k++){
  const w=2n**i*3n**j*7n**k;
  if(K%(w*w)===0n)ws.push([w,K/(w*w)]);
 }
 const trace=[];
 for(let m of [16,32,64,128]){
  let n=ws.length;ws=sieve(m,h,L,f,g,ws,opt); if(n!==ws.length)trace.push([m,ws.length]);
  if(!ws.length)break;
 }
 return {h,L,f,g,opt,trace,ws:ws.map(([w,v])=>[String(w),String(v)])};
}
for (const h of [1,2]) { const out=scan(h,1,1,1,0); if(out.ws.length)throw Error('Unexpected survivor');print(out); }
```
