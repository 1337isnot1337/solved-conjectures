const N=1_000_000;
const F=new Set([6,9,12,18,24,27,36,48,54,72,96,144]);
const gcd=(a,b)=>b?gcd(b,a%b):a;
class Rat {
 a=0n;b=1n;
 add(a,b){this.a=this.a*b+a*this.b;this.b*=b;const g=gcd(this.a,this.b);this.a/=g;this.b/=g;return this;}
 lt(a,b){return this.a*b<a*this.b;}
}
for(const odd of [false,true]){
 const pool=new Map();
 for(let v=1;3**v<=N;v++)for(let w=1;3**v*5**w<=N;w++)
 for(let d=3**v*5**w;d<=N;d*=2){
  if(F.has(d/5**w))continue;
  let best=0;
  for(const a of [96,48])for(const h of [1,3,4,6,12]){
   if(d%(a*h))continue;
   let n=d/(a*h),u=0,j=0;
   while(n%2===0){u++;n/=2;}
   while(n%3===0){j++;n/=3;}
   for(let k=0;k<=j;k++)for(let y=0;y<=w;y++){
    if(Math.max(0,k-y)>u||u>2*(k+y))continue;
    const t3=j>k;
    if(!t3&&(a===48||h%3))continue;
    const coeff=odd?(t3?3:1):(h%3===0?3:1);
    best=Math.max(best,coeff*a);
   }
  }
  if(best)pool.set(d,best);
 }
 const r=new Rat();
 for(const [d,w] of pool)r.add(BigInt(w),BigInt(d));
 console.log(odd,pool.size,r.a+"/"+r.b);
 if(!r.add(288n,10000n).lt(1n,1n))throw Error("capacity");
}
const tail=new Rat();
for(let v=0;v<=30;v++)for(let w=0;w<=25;w++){
 let d=3n**BigInt(v+1)*5n**BigInt(w);
 while(d<=BigInt(N))d*=2n;
 tail.add(2n,d);
}
tail.add(5n,4n*3n**31n).add(5n,4n*5n**26n);
if(!tail.lt(1n,10000n))throw Error("tail");