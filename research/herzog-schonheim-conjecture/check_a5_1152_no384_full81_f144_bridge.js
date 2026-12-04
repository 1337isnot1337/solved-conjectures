// Erdős #274: fully projected 9/27/81, 960 present, at least 372 opposite points.
const gcd=(a,b)=>b?gcd(b,a%b):a;
class Rat {
 a=0n;b=1n;
 add(a,b){this.a=this.a*b+a*this.b;this.b*=b;const g=gcd(this.a,this.b);this.a/=g;this.b/=g;return this;}
 lt(a,b){return this.a*b<a*this.b;}
}
const N=1_000_000;
const F=new Set([6,9,12,18,24,27,36,48,54,72,96,108]);
const pool=new Map();
const inside=[];
for(const p of [3,9])for(let u=0;u<=7;u++){
 const h=p*2**u;
 if(1152%h===0&&1152/h<=24)inside.push(h);
}
for(let v=1;3**v<=N;v++)for(let w=1;3**v*5**w<=N;w++)
for(let u=0,d=3**v*5**w;d<=N;u++,d*=2){
 if(F.has(d/5**w))continue;
 let best=0;
 for(const [a,hs] of [[1,inside],[48,[1,3,4,6,12]],[96,[1,3,4,6,12]]])
 for(const h of hs){
  if(d%(a*h))continue;
  let n=d/(a*h),i=0,j=0;
  while(n%2===0){n/=2;i++;}
  while(n%3===0){n/=3;j++;}
  const width=1152/h;
  const minOdd3=a===48?1:a===1?(width>=16?2:1):0;
  for(let x=0;x<=j-minOdd3;x++)for(let y=0;y<=w;y++){
   if(Math.max(0,x-y)>i||i>2*(x+y))continue;
   if(a!==1&&i===0&&y===0)continue;
   const weight=a===1?Math.min(144,144*12/width):a===48?144:(j>x?144:48);
   best=Math.max(best,weight);
  }
 }
 if(best)pool.set(d,best);
}
const r=new Rat();
for(const [d,w] of pool)r.add(BigInt(w),BigInt(d));
console.log(pool.size,r.a+"/"+r.b);
if(!r.add(144n,10000n).lt(1n,1n))throw Error("capacity");
const tail=new Rat();
for(let v=0;v<=30;v++)for(let w=0;w<=25;w++){
 let d=3n**BigInt(v+1)*5n**BigInt(w);
 while(d<=BigInt(N))d*=2n;
 tail.add(2n,d);
}
tail.add(5n,4n*3n**31n).add(5n,4n*5n**26n);
if(!tail.lt(1n,10000n))throw Error("tail");