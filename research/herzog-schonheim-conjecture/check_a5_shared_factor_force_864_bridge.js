// Erdős #274: shared A5 factor, 864 assumed wholly interior.
const N=2_000_000;
const F=new Set([6,9,12,18,24,27,36,48,54,72,96,144]);
const excluded=new Set([192,216,384,432,576,864,960,1152,1920]);
const gcd=(a,b)=>b?gcd(b,a%b):a;
class Rat{
 a=0n;b=1n;
 add(a,b){this.a=this.a*b+a*this.b;this.b*=b;const g=gcd(this.a,this.b);this.a/=g;this.b/=g;return this;}
 lt(a,b){return this.a*b<a*this.b;}
}
function valuation(d,p){let e=0;while(d%p===0){d/=p;e++;}return e;}
function ledger(omit2304,excludeWhole){
 const weights=new Map();
 for(let v=1;3**v<=N;v++)for(let w=0;3**v*5**w<=N;w++)
 for(let d=3**v*5**w;d<=N;d*=2){
  if(excluded.has(d)||omit2304&&d===2304||w&&F.has(d/5**w))continue;
  for(const a of [48,96])for(const h of a===48?[1,3,6,12]:[1,3,4,6,12])
  for(const c of [6,10,12,15,20,30,60]){
   if(d%(a*h*c)||excludeWhole&&a===96&&(d===1728||d===5184))continue;
   const n=d/(a*h*c),u=valuation(n,2),j=valuation(n,3),k=valuation(n,5);
   for(let x=0;x<=j-(a===48?1:0);x++)for(let y=0;y<=k;y++)
    if(Math.max(0,x-y)<=u&&u<=2*(x+y))weights.set(d,Math.max(weights.get(d)??0,a));
  }
 }
 const r=new Rat();
 for(const [d,w] of weights)r.add(BigInt(w),BigInt(d));
 console.log(weights.size,r.a+"/"+r.b);
 if(!r.add(96n*53n,1000000n).lt(3n,5n))throw Error("capacity");
}
const tail=new Rat();
for(let v=0;v<=30;v++)for(let w=0;w<=25;w++){
 let d=3n**BigInt(v+1)*5n**BigInt(w);
 while(d<=BigInt(N))d*=2n;
 tail.add(2n,d);
}
tail.add(5n,4n*3n**31n).add(5n,4n*5n**26n);
if(!tail.lt(53n,1000000n))throw Error("tail");
ledger(true,false);
ledger(false,true);
