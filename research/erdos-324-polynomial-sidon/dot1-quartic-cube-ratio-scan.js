/*
Erdős #324 partial; run node dot1-quartic-cube-ratio-scan.js
Scope: f(x)=x^4+2x, coprime width-ratio roots 1<=v<u<=5,
transverse displacement 1<=z<=30; all positive common width scales.
270 triples, 27,276 positive divisors, 16 integral midpoint pairs,
no positive integral squared-scale solutions. The method also tests
every reconstruction's input order, parity, and original equation.
Proof: dot1-quartic-cube-ratio-divisor.md.
Factoring uses deterministic trial division. Only the factorization
and positive divisor expansion use Number, with all operands within
the safe integer range; the derivation and candidate checks use BigInt.
*/

const gcd=(a,b)=>b?gcd(b,a%b):a;
function ds(n){if(!Number.isSafeInteger(n)||n<1)throw Error("invalid target");const f=[];
 for(let p=2;p*p<=n;p=p===2?3:p+2){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}f.push([p,e]);}
 if(n>1)f.push([n,1]);let out=[1];for(const [p,e] of f){const q=out.slice();let pe=1;for(let k=1;k<=e;k++){pe*=p;for(const a of q)out.push(a*pe);}}return out;
}
function sqrt(n){if(n<0n)return -1n;if(n<2n)return n;let x=n,y=(x+n/x)/2n;while(y<x){x=y;y=(x+n/x)/2n}return x*x===n?x:-1n}
function run(um,zm){let triples=0,divisors=0,midpoints=0,squares=0;const out=[];
 for(let u=2n;u<=um;u++)for(let v=1n;v<u;v++)if(gcd(u,v)===1n)for(let z=1n;z<=zm;z++){
  triples++;const D=u**8n-v**8n,Q=u**16n+u**8n*v**8n+v**16n,C=4n*(u**3n-v**3n),R=Q*z**3n-C*D**2n;
  for(const num of ds(Number(R<0n?-R:R))){
   divisors++;const T=BigInt(num),p=T+v**8n*z;if(p%D)continue;const U=p/D,V=U+z;
   if(U%u||V%v)continue;midpoints++;const X=U/u,Y=V/v,N=z*(3n*U*U+3n*z*U+z*z)-C;
   if(N%T)continue;const B=sqrt(N/T);if(B<=0n)continue;squares++;
   const g=B*u**3n,h=B*v**3n;if((X-g)%2n||(Y-h)%2n)continue;
   const x=(X-g)/2n,y=(Y-h)/2n;if(x<0n||x+g>=y)continue;
   const f=x=>x**4n+2n*x;if(f(x)+f(y+h)!==f(x+g)+f(y))throw Error("reconstruction");
   out.push([u,v,z,B,x,x+g,y,y+h].map(String));
  }
 }
 return {triples,divisors,midpoints,squares,collisions:out};}

console.log(JSON.stringify(run(5n,30n),null,2));
