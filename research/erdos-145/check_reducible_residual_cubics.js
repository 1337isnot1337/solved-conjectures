// Run with Node: checks exact factorizations and integral model maps.
const ensure = q => { if (!q) throw Error("identity failed"); };
const abs = n => n < 0n ? -n : n;
const gcd = (a,b) => b ? gcd(b,a%b) : abs(a);
const monicModel=(a,b,c,e,d,L)=>{
  const x=9n*a*d+3n*b, y=27n*a*L;
  const A=27n*(3n*a*c-b*b), B=27n*(2n*b*b*b-9n*a*b*c+27n*a*a*e);
  ensure(y*y-x*x*x-A*x-B===729n*a*a*(L*L-(a*d*d*d+b*d*d+c*d+e)));
};
const splitCase=(a,b,c,e,f,d,s,v)=>{
  const linear=a*d+b, quad=c*d*d+e*d+f;
  const res=c*b*b-e*a*b+f*a*a, disc=e*e-4n*c*f;
  const g=gcd(linear,quad);
  ensure(res===a*a*quad-(c*(a*d-b)+e*a)*linear);
  if(g)ensure(res%g===0n);
  if(quad===s*v*v)ensure((2n*c*d+e)**2n-4n*c*s*v*v===disc);
  const R=[a*c,a*e+b*c,a*f+b*e,b*f];
  monicModel(...R,d,linear);
};
let generic=0,planted=0;
for(let i=1n;i<=1500n;i++){
  const a=i%31n+1n,c=i%11n+1n,d=i%53n-25n;
  const e=i%47n-24n, b=i%71n-30n,f=i%97n-51n;
  splitCase(a,b,c,e,f,d,2n,1n); generic++;
  const v=i%23n+1n,u=i%41n+1n, s=[-7n,-2n,-1n,1n,2n,7n][Number(i%6n)];
  const bb=s*u*u-a*d, ff=s*v*v-c*d*d-e*d;
  splitCase(a,bb,c,e,ff,d,s,v);
  monicModel(a*c,a*e+bb*c,a*ff+bb*e,bb*ff,d,s*u*v); planted++;
}
console.log({generic,planted});
