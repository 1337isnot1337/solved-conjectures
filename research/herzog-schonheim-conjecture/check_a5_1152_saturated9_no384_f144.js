// Erdős #274: positive 144 ray capacity, saturated finite 9, A4 exterior.
const cutoff=1_000_000;
const removed=new Set([6,9,12,18,24,27,36,48,54,72,96]);
const gcd=(a,b)=>b?gcd(b,a%b):a;
class Rat {
 a=0n;b=1n;
 add(a,b){this.a=this.a*b+a*this.b;this.b*=b;let g=gcd(this.a,this.b);this.a/=g;this.b/=g;return this;}
 lt(a,b){return this.a*b<a*this.b;}
}
function check(bridge){
 const pool=new Map();
 const tuples=bridge
  ? [[216,36,0],[144,72,0],[288,144,2],[144,144,2],
     [96,48,0],[288,144,0],[384,48,0],[576,144,0],[1152,144,0]]
  : [[216,72,0],[144,144,3]];
 for(const [base,weight,e] of tuples)
 for(let v=0;base*3**v*5<=cutoff;v++)
 for(let w=1;base*3**v*5**w<=cutoff;w++)
 for(let u=0,d=base*3**v*5**w;u<=e+2*(v+w)&&d<=cutoff;u++,d*=2){
   let core=d;while(core%5===0)core/=5;
   if(!removed.has(core))pool.set(d,Math.max(weight,pool.get(d)??0));
 }
 const sum=new Rat();
 for(const [d,m] of pool)sum.add(BigInt(m),BigInt(d));
 console.log(bridge,pool.size,sum.a+"/"+sum.b);
 if(!sum.add(144n,10000n).lt(1n,1n))throw Error("receiver capacity too large");
}
const tail=new Rat();
for(let v=0;v<=30;v++)for(let w=0;w<=25;w++){
 let d=3n**BigInt(v+1)*5n**BigInt(w);
 while(d<=BigInt(cutoff))d*=2n;
 tail.add(2n,d);
}
tail.add(5n,4n*3n**31n).add(5n,4n*5n**26n);
if(!tail.lt(1n,10000n))throw Error("tail");
check(false);check(true);