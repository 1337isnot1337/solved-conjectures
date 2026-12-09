// Exhaust the nonsingular good-prime alternatives in a small range.
const gcd=(a,b)=>b?gcd(b,a%b):a;
let unit=0,dividing=0,cubic=0;
for(let p=17;p<=97;p++){
 if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))continue;
 const sq=new Set(Array.from({length:p-1},(_,i)=>(i+1)**2%p));
 const mod=x=>((x%p)+p)%p;
 for(let u=3;u<=19;u+=2)for(let v=1;v<u;v+=2)if(gcd(u,v)===1){
  const a=u**8%p,b=v**8%p,D=mod(a-b),S=mod(a+b),Q=mod(a*a+a*b+b*b),C=mod(4*(u**3-v**3));
  if(mod(u*v*D*Q*C)===0)continue;
  if(Array.from({length:p},(_,z)=>z).some(z=>mod(Q*z**3-C*D**2)===0)){
   if(mod(36*C*D**2)===0)throw Error("non-simple cubic");cubic++;
  }
  dividing++;
  for(let k=1;k<p;k++){
   const denom=mod(2*D**2*k);
   const supported=new Set([...sq].map(x=>mod(x*denom)));
   const ok=Array.from({length:p},(_,z)=>z).some(z=>supported.has(mod(12*z*(Q*z**3-C*D**2)+6*S*k*z*z+k*k)));
   if(!ok)throw Error([u,v,p,k].join(","));unit++;
  }
 }
}
console.log({unit,dividing,cubic});
