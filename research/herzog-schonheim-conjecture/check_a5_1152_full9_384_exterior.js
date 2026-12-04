// Erdős #274: exterior A4, global 96 and 384, 9 projecting fully.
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
const whole=ledger(false),pair=ledger(true);
console.log(whole.count,whole.total.asString(),whole.at2880);
console.log(pair.count,pair.total.asString());
if(whole.at2880!==96)throw Error("2880 is not an allowed whole row");
if(!whole.total.add(96n,10000n).add(-1n,60n).less(1n,1n))throw Error("2880 not forced wholly exterior");
if(!pair.total.add(576n,10000n).less(1n,1n))throw Error("projected pair not excluded");

const satPair=ledger(true,true), satOddFive=ledger(true,true,true), satWhole=ledger(false,true);
console.log(satPair.count,satPair.total.asString(),satPair.weights.get(1440),satPair.weights.get(2880));
console.log(satOddFive.count,satOddFive.total.asString(),satOddFive.weights.get(1440));
console.log(satWhole.count,satWhole.total.asString(),satWhole.weights.get(288),satWhole.weights.get(2880));
if(satPair.weights.get(1440)!==288||satPair.weights.get(2880)!==576||!satPair.total.add(576n,10000n).add(-1n,5n).add(-1n,10n).less(1n,1n))throw Error("F288 conditional");
if(satOddFive.weights.get(1440)!==288||!satOddFive.total.add(576n,10000n).add(-1n,5n).less(1n,1n))throw Error("odd-five 2880 conditional");
// If 288 and F288 stay out of the exterior, debit their exact truncated sum.
for(let d=288;d<=N;d*=5){
 if(satWhole.weights.get(d)!==48)throw Error("unexpected 288 ray normalization");
 satWhole.total.add(-48n,BigInt(d));
}
if(satWhole.at2880!==96||!satWhole.total.add(96n,10000n).add(-1n,60n).less(1n,1n))throw Error("2880 not forced under both absent bridges");
