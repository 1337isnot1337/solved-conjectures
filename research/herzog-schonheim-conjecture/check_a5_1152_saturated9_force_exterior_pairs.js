// Erdős #274: exterior A4, global 96 and 384, with universal finite 9.
const gcd=(a,b)=>b?gcd(b,a%b):a;
class Fraction {
  a=0n; b=1n;
  add(a,b){this.a=this.a*b+a*this.b;this.b*=b;const g=gcd(this.a,this.b);this.a/=g;this.b/=g;return this;}
  asString(){return this.a+"/"+this.b;}
  less(a,b){return this.a*b<a*this.b;}
}
const N=1_000_000;
const F=new Set([96,192,384]);
const divide=(d,p)=>{let e=0;while(d%p===0){d/=p;e++;}return e;};
function ledger(pair, saturated=false, oddFive=false){
 const weights=new Map();
 for(let v=1;3**v<=N;v++)for(let w=pair?1:0;3**v*5**w<=N;w++)
 for(let u=0,d=3**v*5**w;d<=N;u++,d*=2){
  if(w&&F.has(d/5**w))continue;
  for(const a of [96,48])for(const h of [4,6,12]){
   if(d%(a*h))continue;
   const i=u-divide(a*h,2),j=v-divide(a*h,3);
   if(a===48&&(saturated?h%3!==0:j===0))continue;
   // t is odd, with an extra three required for a bridge through the full 9 row.
   let ok=false;
   for(let x=0;x<=j-(a===48&&!saturated?1:0);x++)for(let y=0;y<=w-(oddFive?1:0);y++)
    if(Math.max(0,x-y)<=i&&i<=2*(x+y))ok=true;
   if(!ok)continue;
   const m=pair?(h===4?2:6)*a:a;
   weights.set(d,Math.max(weights.get(d)??0,m));
  }
 }
 const r=new Fraction();
 for(const [d,m] of weights)r.add(BigInt(m),BigInt(d));
 return {count:weights.size,total:r,at2880:weights.get(2880),weights};
}
const tail=new Fraction();
for(let v=0;v<=30;v++)for(let w=0;w<=25;w++){
 let q=3n**BigInt(v+1)*5n**BigInt(w);while(q<=1000000n)q*=2n;tail.add(2n,q);
}
// Complete remaining v- and w-strips by unrestricted geometric series.
tail.add(5n,4n*3n**31n).add(5n,4n*5n**26n);
if(!tail.less(1n,10000n))throw Error("tail");

const plus=(x,y)=>x^y, mul2=[0,2,3,1], mult=(x,i)=>i===0?x:i===1?mul2[x]:mul2[mul2[x]];
const prod=(a,b)=>4*((Math.floor(a/4)+Math.floor(b/4))%3)+(a%4^mult(b%4,Math.floor(a/4)));
const J=Array.from({length:12},(_,i)=>i), bits=J.map(i=>1<<i), arr=(m)=>J.filter(i=>m&bits[i]);
const of=(q)=>q.reduce((m,i)=>m|bits[i],0);
const match={4:new Set(),6:new Set(),12:new Set()};
for(const M of [[0],[0,1],[0,2],[0,3],...[4,5,6,7].map(a=>[0,a,prod(a,a)])])for(const g of J)match[12/M.length].add(of(M.map(x=>prod(g,x))));
const anchor=of([0,4,8]);
function choices(d){
 let out=[];
 for(const a of [96,48])for(const h of [4,6,12]){
  if(d%(a*h)||a===48&&h%3)continue;
  const n=d/(a*h),i=divide(n,2),j=divide(n,3),w=divide(n,5);
  for(let x=0;x<=j;x++)for(let y=0;y<=w;y++){
   if(Math.max(0,x-y)>i||i>2*(x+y))continue;
   const q=2**i*3**x*5**y,t=n/q;
   for(const m of match[h])if(!(m&anchor))out.push({m,pts:arr(m),q,t,w:a/d,h,a,f:1/n});
  }
 }
 return out;
}
const ng=(a,b)=>b?ng(b,a%b):a;

function go(cut,omit){
 const L=ledger(false,true);
 let denominator=L.total.b*10000n;
 for(const d of L.weights.keys())if(d<=cut) denominator=denominator*BigInt(d)/gcd(denominator,BigInt(d));
 const exact=(a,b)=>{if(denominator%BigInt(b))throw Error("non-common denominator");return BigInt(a)*(denominator/BigInt(b));};
 const start=exact(L.total.a,L.total.b)+exact(96,10000)-denominator;
 const rows=[...L.weights].filter(([d])=>d<=cut&&d!==384).sort((a,b)=>a[0]-b[0]).map(([d,a])=>({
   d,m:exact(a,d),op:(d===omit?[]:choices(d)).map(o=>({...o,w:exact(o.a,d),f:exact(1,d/(o.a*o.h))}))
 }));
 const lanes=J.map(()=>[]),tot=J.map(()=>0n);
 const valid=z=>z.pts.every(p=>tot[p]+z.f<=denominator&&lanes[p].every(o=>ng(z.t,o.t)>1||ng(z.q,o.q)>1));
 const larger=(a,b)=>a>b?a:b;
 let nodes=0;
 function dfs(ra,s){
   if(++nodes>1000000)throw Error("node cap");
   let cand=null,pool=[],best=-1;
   for(const r of ra){
     const op=r.op.filter(valid);
     const m=op.reduce((v,o)=>larger(v,o.w),0n);
     s-=r.m-m;
     if(s<0n)return;
     if(m>0n)pool.push({d:r.d,m,op});
   }
   // Floating estimates choose search order only. Every prune is exact.
   for(const r of pool){const score=Number(r.m)*(r.m>s?20:1)/(1+r.op.length)**.4;if(score>best){best=score;cand=r;}}
   if(!cand)throw Error("relaxation remains feasible");
   const rest=pool.filter(r=>r!==cand);
   if(s>=cand.m)dfs(rest,s-cand.m);
   for(const o of cand.op){
     if(s<cand.m-o.w)continue;
     for(const p of o.pts){tot[p]+=o.f;lanes[p].push(o);}
     dfs(rest,s-cand.m+o.w);
     for(const p of o.pts){tot[p]-=o.f;lanes[p].pop();}
   }
 }
 dfs(rows,start);
 return nodes;
}
if(Object.entries(match).some(([h,M])=>M.size!==({4:16,6:18,12:12})[h]))throw Error("A4 coset counts");
for(const d of [288,576])console.log(d,go(8000,d));
