const Q=6000000n, mu=300n, nu=600n;
let count=0,min=null,large=1;
for(const [h,z] of [[1018800n,1018500n],[1029000n,1028700n],[1018800n,1104600n],[1029000n,1104600n]]){
  const v=Q-h, p=4n*h/3n+6n, E=6n*(z+mu)-v, t=2n*z-p-6000n, half=(z+t)/2n;
  if((z+t)%2n!==0n)throw Error("nonintegral vertex");
  for(const s of [t,half]){
    const rho=E-s+nu, d=s-rho, K=3n*s-E;
    if(!(rho>0n && rho<s && s<z && K>d && z-rho>5n*mu && z-s>5n*mu))throw Error("bad scales");
    const N=(2n*z-p-rho)*(d+K)-2n*d*d;
    if(N*10000n<=15n*Q*(d+K))throw Error("large determinant margin");
    large=Math.min(large,Number(N)/Number(Q*(d+K)));
  }
  for(const s of [half,z]){
    const rho=E-s+nu;
    if(!(rho>0n && rho<s && z-rho>5n*mu && 2n*E<6n*s))throw Error("bad scales");
    const cost=51n*p+6n*(Q-2n*p);
    for(let mask=0;mask<64;mask++){
      const rec=(j,used,weight)=>{
        if(j===6){
          const M=weight-cost;
          if(M<=0n)throw Error("finite determinant margin");
          count++;min=min===null||M<min?M:min;return;
        }
        const n=BigInt(Math.floor((j+1)/2)), J=BigInt(j);
        if(mask&(1<<j)){rec(j+1,used,weight+(n+1n)*v-n*E+J*s);return;}
        for(let i=0;i<6;i++)if(!(used&(1<<i))){
          const k=BigInt(9+i);
          let A=0n;
          for(let l=1n;l<=n;l++){
            const L=(2n*l-1n)*(E-s)+(k-J-4n*l-1n)*rho;
            if(L>A)A=L;
          }
          rec(j+1,used|(1<<i),weight+k*z-A);
        }
      };
      rec(0,0,36n*z);
    }
  }
}
console.log({count,worstFiniteMargin:Number(min)/Number(Q),worstLargeMargin:large});
