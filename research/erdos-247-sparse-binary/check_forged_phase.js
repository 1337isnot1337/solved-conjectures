// Exact finite check for the phase-forging construction with shifted packets.
const mod=(a,q)=>(a%q+q)%q;
const pow=(a,b,q)=>{let r=1n;for(;b;b>>=1n,a=a*a%q)if(b&1n)r=r*a%q;return r;};
function mul(A,B,K,q){
  let C=Array(K+1).fill(0n);
  for(let i=0;i<=K;i++)for(let j=0;i+j<=K;j++)C[i+j]=mod(C[i+j]+A[i]*B[j],q);
  return C;
}
function evalPoly(P,B,K,q){
  let A=Array(K+1).fill(0n);
  for(let j=P.length-1;j>=0;j--){A=mul(A,B,K,q);A[0]=mod(A[0]+P[j],q);}
  return A;
}
const fixtures=[[1,0,1],[3,-4,1],[-15,7,1],[1,1,0,1],[-3,1,0,0,1]];
let cases=0;
for(const q of [3n,5n,9n,15n,31n,105n,1155n])for(const coeffs of fixtures){
  const P=coeffs.map(BigInt), d=P.length-1;
  const h=d===2?mod((1n-P[1])*((q+1n)/2n),q):0n;
  const K=12,m=512,depth=20;
  const B=Array(K+1).fill(0n);B[0]=h;
  const target=evalPoly(P,B,K,q)[0];
  for (let k=1;k<=K;k++){
    const residual=evalPoly(P,B,K,q)[k];
    B[k]=mod((k===1?-target:0n)-residual,q); // derivative = 1
  }
  const full=evalPoly(P,B,K,q);
  if(full[0]!==target||full[1]!==mod(-target,q)||full.slice(2).some(a=>a!==0n))throw Error('formal recursion');
  const slots=Array.from({length:K},(_,i)=>(i+1)*m+(3*i)%7);
  const top=slots.at(-1);
  let numerator=mod(h*pow(2n,BigInt(depth),q),q)<<BigInt(top-depth);
  for(let k=1;k<=K;k++){
    const e=slots[k-1];
    const a=mod(B[k]*pow(2n,BigInt(e),q),q);
    numerator+=a<<BigInt(top-e);
  }
  const powers=Array(d+1).fill(1n);
  for(let r=1;r<=d;r++)powers[r]=powers[r-1]*numerator;
  for(let j=1;j<K;j++){
    for(const off of [128,200,300,400]){
      const n=j*m+off;
      let A=P[0];
      for(let r=1;r<=d;r++){
        const floor=powers[r]>>BigInt(r*top-n);
        const zr=mod(floor*pow((q+1n)/2n,BigInt(n),q),q);
        A+=P[r]*zr;
      }
      if(mod(A,q)!==0n)throw Error('normalized phase law');
      cases++;
    }
  }
}
console.log(cases,'exact phase identities on displaced finite packets');
