// Run with Node. Exact endpoint and Taylor-penalty checks for the upper strip.
const assert = b => { if (!b) throw Error("failed"); };
const B=100000n, eta=5n, mu=5n, zStop=20250n, hMin=18170n, hMax=18600n;
assert(4n*zStop+9n*mu < B-hMax); // interpolation radius a dominates width and losses
assert(2n*(15n*zStop+B-hMax-3n*B)-3n*(3n*hMax+60n)===2720n);
assert(4n*zStop < B-hMax && B-hMin < 5n*zStop);
let checks=3;
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[x,...p]));}
const starts=[4n,8n,9n,13n];
const positive=x=>x>0n?x:0n;
const pen=ks=>ks.reduce((s,k,j)=>s+positive(k-starts[j]),0n);
for(const ks of perms([6n,7n,8n,9n])) {assert(pen(ks)<=5n);checks++;}
for(let a=6n;a<=18n;a++)for(let b=a+1n;b<=19n;b++)for(let c=b+1n;c<=20n;c++)for(let d=c+1n;d<=21n;d++)
 for(const ks of perms([a,b,c,d])){assert(pen(ks)<=5n+a+b+c+d-30n);checks++;}
for(let h=hMin;h<=hMax;h++){
 const p2=3n*h+60n,z=h-eta,v=B-h,sigma=5n*(z+mu)-v;
 const margin2=2n*(45n*z-4n*B-5n*sigma)-13n*p2;
 assert(margin2>=31370n);
 checks++;
}
console.log({checks, analyticMargin:0.15685, terminalMargin:0.0136});
