// BigInt checks for the integer constant-ordinate sectors in the .96 band.
const Q=10000000n*75n*24n*8n*34n*24n;
const kappa=Q/1000000n,eta=Q/10000000n,mu=Q/20000n;
const min=(...q)=>q.reduce((a,b)=>a<b?a:b),max=(...q)=>q.reduce((a,b)=>a>b?a:b);
const p=h=>98n*h/75n+kappa;
const rawTop=h=>(4n*Q+6n*p(h)+4n*h+33n)/34n+mu;
function height(h){
 const v=Q-h,P=p(h),T=P*(Q-2n*P)+eta*v;
 return [(3n*Q+9n*P-52n*h+55n*eta)*v+24n*T,v];
}
const h0=160590n*Q/1000000n, h1=162500n*Q/1000000n,zTop=rawTop(h1),vmin=Q-h1;
const [L0,V0]=height(h0),a4=128000n*Q/1000000n;
const a5=Q/10n;
const disc5=2n*L0+(6n*p(h0)-Q)*V0;
if(!(disc5<(3n*a5-7n*mu)*V0&&disc5<(vmin+4n*a5-5n*zTop-7n*mu)*V0))throw Error("degree-four threshold");
const disc=2n*L0+(7n*p(h0)-Q)*V0;
if(!(disc<(4n*a4-7n*mu)*V0&&disc<(vmin+4n*a4-4n*zTop-7n*mu)*V0))throw Error("degree-three threshold");
if(!(4n*zTop<vmin&&Q-h0<6n*(h0-mu)))throw Error("raw weight order");
function sectors(centered){
let accepted=0,excluded=0,least=1;
const thresholds=centered?
 [[160590,509000],[160700,503400],[160800,503300],[160900,503300],[161000,503000],[161100,503200],[161200,503100]]:
 [[160590,535500],[160700,534500],[160800,533700],[160900,533200],[161000,532000],[161100,531400],[161200,530800]];
for(const [lo,A] of thresholds){
 const start=BigInt(lo)*Q/1000000n,E=BigInt(A)*Q/1000000n;
 for(let i=0n;i<24n;i++){
   const h=start+i*(h1-start)/24n,H=start+(i+1n)*(h1-start)/24n;
   const [L,V]=height(h);
   const v=Q-H,z0=max(h-mu,(v+E)/8n-mu),Z0=rawTop(H),ph=p(H);
   if(L<0n||z0>Z0){excluded+=24;continue;}
   for(let j=0n;j<24n;j++){
   const z=z0+j*(Z0-z0)/24n, Z=z0+((j+1n)*(Z0-z0)+23n)/24n;
   const Ht=min(L,(6n*Q+9n*ph-31n*z-3n*v)*V);
   if(Ht<0n){excluded++;continue;}
   const W=j=>centered?v+E-j*Z-15n*mu:min(v+E-j*Z,(8n-j)*z)-7n*mu;
   const S1=E-Z,S2=E-2n*Z,S3=centered?E-3n*Z:max(0n,E-3n*Z);
   const u3=max(S3,min(S2,W(7n)));
   const pre2=max(S2,min(W(6n),2n*u3,S1,E));
   const D6=min(E,S1,S2,2n*u3,W(6n));
   const D5=min(E,S1,pre2+u3,W(5n));
   const u2=max(pre2,min(W(6n),2n*u3,E,W(5n)));
   const u1=max(S1,min(W(5n),u2+u3,E));
   const D4=min(E,u1+u3,2n*u2,W(4n));
   const G=min(u1+z,u2+2n*z,u3+3n*z,4n*z,v);
   const P=ph;
   const degreeMargin=min(D6-10n*P+2n*Q,D5-6n*P+Q,D4-7n*P+Q)*V-2n*Ht;
   const finalMargin=centered?(min(u1+u3,2n*u2,W(4n))-E-4n*mu)*V:(G-3n*P)*V-2n*Ht;
   const margin=min(degreeMargin,finalMargin);
   if(!(margin>0n))throw Error("sector "+lo+", slice "+i);
   least=Math.min(least,Number(margin)/Number(Q*V));accepted++;
   }
 }
}

return {thresholds,accepted,excluded,least};
}
const gcd=(x,y)=>{while(y){let t=x%y;x=y;y=t;}return x;};
let algebraCases=0;
for(let m=2n;m<=31n;m++)for(let u=1n;u<=5n;u++)if(gcd(m,u)===1n)
 for(let k=1n;k<=9n;k++)for(let b=0n;b<6n;b++)for(let B1=-20n;B1<=20n;B1++){
  const B2=m*b,B3=2n*k*u*m,D=k*m*m,A6=k*u*u,A5=u*b;
  const N=B2*B2+2n*B3*B1;
  if(N%(4n*D))continue;
  const A4=N/(4n*D),m0=m/gcd(m,4n*k);
  if(B3*B3!==4n*D*A6 || 2n*B3*B2!==4n*D*A5 ||
     N!==4n*D*A4 || B1%m0 || (2n*D*17n+B3*27n+B2*9n+B1*3n)%m0)throw Error("congruence");
  algebraCases++;
 }
console.log({constantOrdinate:sectors(false),centeredFourthJet:sectors(true),algebraCases});

