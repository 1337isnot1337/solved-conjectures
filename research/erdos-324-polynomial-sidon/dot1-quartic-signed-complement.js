// Verifies the signed identity with rational B²=N/T, without requiring a collision.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const check=(b)=>{if(!b)throw new Error("assertion failed")};
const sqrt=(n)=>{let a=1n<<BigInt(Math.ceil(n.toString(2).length/2)); for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}};
let pairs=0, identities=0, signed=0;
for(let u=2n;u<=210n;u++)for(let v=1n;v<u;v++)if(gcd(u,v)===1n){
 const a=u**8n,b=v**8n,D=a-b,S=a+b,Q=a*a+a*b+b*b,C=4n*(u**3n-v**3n);
 const e=a-u**4n*v**4n+b,F=a+u**4n*v**4n+b;
 check(e*F===Q && gcd(e,6n*C*D*F)===1n && sqrt(e)**2n!==e);pairs++;
 for(let d=0n;d<2n;d++)for(let z=1n;z<=3n;z++){
  const U=u**4n+d*u,T=D*U-b*z,N=z*(3n*U*U+3n*U*z+z*z)-C;
  if(T<=0n||N<=0n)continue;
  const w=(6n*z*U+3n*z*z)*T-D*N, R=Q*z**3n-C*D*D;
  check(D*D*N-3n*S*z*z*T-D*w===2n*R && gcd(e,R)===1n);identities++;
  if(U*U*T>=a*N){check(w>0n);signed++;}
 }
}
console.log({pairs,identities,signed});
