// Coefficient scale for all quadratic forms and affine checks.
const Q=6000000n,B=240000n,mu=300n,D=24000n;
const hz=[[947340n,947040n],[1029000n,1028700n],[947340n,1116000n],[1029000n,1116000n]];
let forms=0,points=0,min=1;
for(const [h,z] of hz){
 const vs=[];
 for(const [a,b,c,j,k] of [[546000n,720000n,480000n,6n,6n],[720000n,744000n,480000n,7n,6n],[744000n,z,480000n,7n,6n],[744000n,z,720000n,7n,7n]]){
  for(const s of [a,b]){
   const top=(k===6n&&s-D>720000n)?720000n:s-D;
   vs.push([s,c,j,k],[s,top,j,k]);
  }
 }
 for(const [s,u,K1,K2] of vs){
  const v=Q-h,p=4n*h/3n+6n,r0=3n*z-(v+s+u-B)/2n+6000n,R=r0>B?r0:B;
  const a1=v-K1*(z-s),a2=(K1+1n)*s-(s+u+B);
  const b1=v-K2*(z-u)+(s-u),b2=(K2-1n)*u-B;
  const beta1=(a1<a2?a1:a2)-K1*mu-s-u-B-2n*mu;
  const beta2=(b1<b2?b1:b2)-K2*mu-2n*u-B;
  if(!(u>R&&s-D>=u&&beta1>0n&&beta2>0n&&6n*z-v-s-u+B-2n*R+6n*mu<0n&&2n*B-3n*R+6n*mu<0n))throw Error("scales");
  // Quadratic numerator is scaled by 8Q. Cross term is xy, not 2xy.
  const t1=2n*(s+u)+beta1,t2=4n*u+beta2;
  if(!(t1>4n*R&&t2>4n*R))throw Error("index order");
  for(const tt of [t1,t2]){
   const F=8n*(2n*z-p-R),L=16n*(R-s),M=16n*(R-u);
   const A=4n*s+t1+2n*beta1-8n*R,C=4n*u+t2+2n*beta2-8n*R,H=8n*u+2n*tt-16n*R;
   const test=(x,y,d)=>{
    if(d<0n){d=-d;x=-x;y=-y}
    if(!(d>0n&&x>=0n&&y>=0n&&x+y<=d))return;
    const N=F*d*d+(L*x+M*y)*d+A*x*x+H*x*y+C*y*y;
    if(1000n*N<=3n*8n*Q*d*d)throw Error("margin");
    min=Math.min(min,Number(N)/Number(8n*Q*d*d));points++;
   };
   test(0n,0n,1n);test(1n,0n,1n);test(0n,1n,1n);
   test(-L,0n,2n*A);test(0n,-M,2n*C);
   const den=2n*(A-H+C), num=-L+M-H+2n*C;
   test(num,den-num,den);
   const det=4n*A*C-H*H;
   test(-2n*C*L+H*M,-2n*A*M+H*L,det);
   forms++;
  }
 }
}
console.log({forms,points,worstMargin:min});
