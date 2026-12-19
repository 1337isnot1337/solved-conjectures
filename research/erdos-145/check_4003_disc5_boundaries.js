// Erdős #145, comparison 4.003: degree-five boundary cover.
// The widened run envelopes p <= 4h/3 + .000326, .1576945 <= h <= .1625.
// This is a constituent strip check, not a higher-moment proof.
const R=480000000000n,mu=24000000n,e=480000000n,e2=48000000n,ka=480000n;
const rootMargins=[];
for(const full of [false,true]){
let least=1;
for(const h of [full?75693360000n:76756800000n,78000000000n]){
 const v=R-h,p=(full?4n*h/3n:197n*h/150n)+(full?156480000n:ka),raw=3n*R+7n*p-2n*v;
 if(raw%16n!==0n)throw Error("raw");
 const top=raw/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("terminal");
 for(const z of [h-mu,top]){
  const T=2n*z-p-e,T2=2n*z-p-e2,E=6n*(z+mu)-v,E2=7n*(z+mu)-v;
  if(!(2n*T>E && T<z && T2<z && 6n*T-2n*E>5n*mu && v-E-5n*(z-T)>5n*mu &&
       7n*T2-2n*E2>6n*mu&&v-E2-6n*(z-T2)>6n*mu))throw Error("zero-free");
  for(const s of [T,z]){
   const b=E>s?E-s:0n,rho=[e,b+e,(5n*z-v-s+b+2n)/3n+e].reduce((a,b)=>a>b?a:b);
   const x=v-5n*(z-s),y=6n*s-E,beta=(x<y?x:y)-E-7n*mu,H=2n*(s-rho)+beta;
   if(!(rho<s&&beta>0n&&5n*z-v-s+b-3n*rho+5n*mu<0n))throw Error("pole scale");
   const M=(2n*z-p-rho)*H-2n*(s-rho)**2n;
   if(M<=0n)throw Error("pole margin");
   least=Math.min(least,Number(M)/Number(R*H));
  }
 }
}
rootMargins.push(least);
}

console.log(rootMargins);