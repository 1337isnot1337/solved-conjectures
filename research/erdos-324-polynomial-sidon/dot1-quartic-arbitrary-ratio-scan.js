/* Erdős #324 partial: f(x)=x^4+2x, noncube width ratios m/n with m<=8,
lower rational slope of denominator <=12, 1<=z<=48, all common scales.
Run: node dot1-quartic-arbitrary-ratio-scan.js
Proof and exact scope: dot1-quartic-arbitrary-ratio-divisor.md. */

const gcd=(a,b)=>b?gcd(b,a%b):a;
function ds(n){if(!Number.isSafeInteger(n)||n<1)throw Error("invalid target");const f=[];
 for(let p=2;p*p<=n;p=p===2?3:p+2){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}f.push([p,e]);}
 if(n>1)f.push([n,1]);let out=[1];for(const [p,e] of f){const q=out.slice();let pe=1;for(let k=1;k<=e;k++){pe*=p;for(const a of q)out.push(a*pe);}}return out;
}
function sqrt(n){if(n<0n)return -1n;if(n<2n)return n;let x=n,y=(x+n/x)/2n;while(y<x){x=y;y=(x+n/x)/2n}return x*x===n?x:-1n}

function slope(m,n,Q){
 let a=1n,b=1n;
 for(let q=1n;q<=Q;q++)for(let p=q;p**3n*n<m*q**3n;p++)if(p*b>a*q){a=p;b=q;}
 const g=gcd(a,b);return [a/g,b/g];
}
function run(M,Z,Q){
 let pairs=0,triples=0,divisors=0,midpoints=0,squares=0;const out=[];
 for(let m=2n;m<=M;m++)for(let n=1n;n<m;n++)if(gcd(m,n)===1n){
  if([...Array(Number(M)).keys()].some(i=>BigInt(i+1)**3n===m)&&[...Array(Number(M)).keys()].some(i=>BigInt(i+1)**3n===n))continue;
  const [p,q]=slope(m,n,Q),D=m**3n*q-n**3n*p,C=4n*(m-n),A=m*n*(m**8n-n**8n);
  pairs++;
  for(let z=1n;z<=Z;z++){
   const R=A*z**3n-C*D**3n;triples++;
   for(const tn of ds(Number(R<0n?-R:R))){
    const T=BigInt(tn),U=q*T+n**3n*z,V=p*T+m**3n*z;divisors++;
    if(U%D||V%D)continue;const X=U/D,Y=V/D;
    const N=n*Y**3n-m*X**3n-C;midpoints++;
    if(N%T)continue;const B=sqrt(N/T);if(B<=0n)continue;squares++;
    const g=B*m,h=B*n;if((X-g)%2n||(Y-h)%2n)continue;
    const a=(X-g)/2n,b=(Y-h)/2n;if(a<0n||a+g>=b)continue;
    const f=x=>x**4n+2n*x;if(f(a)+f(b+h)!==f(a+g)+f(b))throw Error("reconstruction");
    out.push([m,n,p,q,z,B,a,a+g,b,b+h].map(String));
   }
  }
 }
 return {pairs,triples,divisors,midpoints,squares,collisions:out};
}

console.log(JSON.stringify(run(8n,48n,12n),null,2));
