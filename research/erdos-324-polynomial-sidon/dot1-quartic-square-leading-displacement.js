// Exact checks for the square-leading displacement calculation.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const check=(b)=>{if(!b)throw Error("identity failed")};
let identities=0, exceptional=0;
for(let u=2n;u<=5n;u++)for(let v=1n;v<u;v++)if(gcd(u,v)===1n){
 const a=u**8n,b=v**8n,D=a-b,S=a+b,Q=a*a+a*b+b*b,C=4n*(u**3n-v**3n),M=48n*Q*C;
 // Factoring Q is unnecessary for the identities: 6Q is a representative
 // of the desired square class, even when not squarefree.
 const K=6n*Q,J=12n*Q; check(J*J===24n*Q*K);
 for(let h=1n;h<=30n;h++)for(let z=1n;z<=50n;z++){
  const k=K*h*h,P=2n*J*J*z*z+12n*S*K*K*h*h;
  const G=12n*Q*z**4n+6n*S*k*z*z-12n*C*D*D*z+k*k;
  check(8n*J*J*K*G-P*P===48n*D*D*K*K*(k*k-M*z));identities++;
 }
 for(let i=1n;i<=10n;i++){
  const h=2n*J*D*K*M*i,k=K*h*h,z=k*k/M;
  const P=2n*J*J*z*z+12n*S*K*K*h*h;
  check(P%(4n*J*D*K*h)===0n);const B=P/(4n*J*D*K*h);
  const G=12n*Q*z**4n+6n*S*k*z*z-12n*C*D*D*z+k*k;
  check(2n*D*D*k*B*B===G);
  const L=D**2n*B**2n-3n*S*z*z-k;
  // Cross-multiply the candidate roots without assuming D divides L.
  check(k*(D*(D*B*B-3n*z*z)-L)===6n*z*(b*k*z+8n*Q*C));
  check(k*(D*(D*B*B-3n*z*z)+L)===6n*z*(b*k*z+2n*Q*z**3n-2n*D*D*C));
  check((b*k*z+8n*Q*C)%(D*k)!==0n);
  check((b*k*z+2n*Q*z**3n-2n*D*D*C)%(D*k)!==0n);exceptional++;
 }
}
console.log({identities,exceptional});
