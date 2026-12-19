// Check exact p-power cutoffs for the signed displacement congruence.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const val=(n,p)=>{let e=0;while(n%p===0n){n/=p;e++;}return e;};
const pow=(a,n,m)=>{let b=1n;while(n){if(n&1n)b=b*a%m;a=a*a%m;n>>=1n;}return b;};
function cutoff(A,B,p){
 const a=val(A,p),b=val(B,p);
 if(a>b)return b;
 if((b-a)%3)return b;
 const q=A/p**BigInt(a),c=B/p**BigInt(b);
 if(p===3n)return (c-q)%9n===0n||(c+q)%9n===0n?Infinity:b+1;
 if(p%3n===2n)return Infinity;
 return pow(c,(p-1n)/3n,p)===pow(q,(p-1n)/3n,p)?Infinity:b;
}
let checks=0;
const tests=[[1n,9n],[1n,81n],[1n,5n],[1n,17n],[9n,1n],[243n,243n],[1n,3n**3n*4n],[1n,3n**3n*8n]];
for(let u=2n;u<=18n;u++)for(let v=1n;v<u;v++)if(gcd(u,v)===1n){
 const a=u**8n,b=v**8n,D=a-b,Q=a*a+a*b+b*b,C=4n*(u**3n-v**3n);
 tests.push([2n*Q,2n*C*D*D]);
}
for(const [A,B] of tests)for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,31n]){
 const L=cutoff(A,B,p);
 for(let m=p,e=1;m<=2500n;m*=p,e++){
  let root=false;
  for(let t=0n;t<m;t++)if((A*t*t*t-B)%m===0n){root=true;break;}
  if(root!==(e<=L))throw Error([A,B,p,e,L].join(","));
  checks++;
 }
}
function countSieve(u,v,H){
 const a=u**8n,b=v**8n,D=a-b,Q=a*a+a*b+b*b,C=4n*(u**3n-v**3n);
 const prime=new Uint8Array(H+1),bad=new Uint8Array(H+1);
 for(let p=2;p<=H;p++)if(!prime[p]){
  for(let t=p+p;t<=H;t+=p)prime[t]=1;
  const L=cutoff(2n*Q,2n*C*D*D,BigInt(p));
  if(L!==Infinity){const d=p**(L+1);for(let t=d;t<=H;t+=d)bad[t]=1;}
 }
 return H-bad.reduce((a,b)=>a+b,0);
}
console.log({checks,counts:[[3n,1n],[5n,3n],[7n,1n]].map(([u,v])=>countSieve(u,v,1000000))});
