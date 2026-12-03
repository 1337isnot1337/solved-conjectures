// Fixed-modulus residue and reciprocal finite-difference checks. Run with Node.js.
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const norm=(x,m)=>(x%m+m)%m;
const inv=(u,m)=>{let r=u,s=m,x=1n,y=0n;while(s){const q=r/s;[r,s]=[s,r%s];[x,y]=[y,x-q*y]}if(r!==1n)throw Error("inv");return norm(x,m)};
const val=(n,p)=>{let j=0;while(n%p===0n){j++;n/=p}return [j,n]};
function check(spec) {
  const Q=2n*spec.reduce((q,[p,J,t])=>q*p**BigInt(Math.max(J,2*(J-1)+t)),1n);
  const mod=spec.map(([p,J,t])=>p**BigInt(J-1+t));
  const R=mod.reduce((q,m)=>q*m,1n);
  const qvec=n=>spec.map(([p,J],i)=>{
    const [v,u]=val(n,p);if(v>=J)throw Error("frozen");
    return norm(p**BigInt(J-1-v)*inv(u,mod[i]),mod[i]);
  });
  const eligible=n=>spec.every(([p,J])=>[n-1n,n,n+1n].every(k=>k%p**BigInt(J)!==0n));
  let pivot=2n;for(;pivot<=Q;pivot+=2n)if(eligible(pivot)&&spec.every(([p,J])=>val(pivot,p)[0]===J-1))break;
  if(pivot>Q)throw Error("no pivot");
  const g=qvec(pivot),seen=new Set();
  for(let k=0n;k<R;k++)seen.add(g.map((u,i)=>norm(u*k,mod[i])).join(","));
  if(BigInt(seen.size)!==R)throw Error("not generator");
  let period=0,gadgets=0;
  for(let n=2n;n<2n+Q&&period<1200;n++)if(eligible(n)){
     const v=qvec(n);for(let k=1n;k<=4n;k++)if(qvec(n+k*Q).join()!==v.join())throw Error("period");
     period++;
     for(let r=1;r<=5;r++){
      let num=0n,den=1n;const z=mod.map(()=>0n);
      for(let t=0;t<1<<r;t++){
       const x=n+3n*Q*BigInt(t);let s=1n;for(let k=t;k;k&=k-1)s=-s;
       num=num*x+s*den;den*=x;const d=gcd(num,den);num/=d;den/=d;
       qvec(x).forEach((a,i)=>z[i]=norm(z[i]+s*a,mod[i]));
      }
      if(num<=0n||z.some(x=>x))throw Error("gadget");
      for(let i=0;i<spec.length;i++){
       const[p,J,t]=spec[i];if(val(num,p)[0]-val(den,p)[0]<t)throw Error("rational residue");
      }
      gadgets++;
     }
  }
  return {Q:String(Q),R:String(R),pivot:String(pivot),period,gadgets};
}
for(const s of [[[2n,3,2]],[[2n,2,1],[3n,2,1]],[[2n,2,2],[3n,3,1],[5n,2,1]]])console.log(check(s));
