const Q=3000000, mu=150, s=303000, B=90000, rho=B, a=25, m=20;
let worst=Infinity,count=0;
for(const [h,z] of [[473670,473520],[514500,514350],[473670,558000],[514500,558000]]){
 const p=4*h/3+3,v=Q-h;
 const lam=Math.max(6*(z-rho)-v-s-B+6*mu,-7*rho+6*mu);
 if(!(2*z-p-s>0&&v-s-B-6*(z-s)-6*mu>0&&7*s-2*(s+B)-6*mu>0&&v-z-B-mu>0))throw Error("branch");
 const C=(a*(a-1)+m*(m-1))/2*p+m*(Q-2*p);
 let loss=0;const dif=[];
 for(let j=0;j<m;j++){
  const n=Math.floor((j+1)/2);
  let A=0;
  for(let l=1;l<=n;l++)A=Math.max(A,-j*rho+(2*l-1)*(B+rho)+l*lam);
  loss+=A;
  dif.push((n+1)*v+(j-n)*s-n*mu-n*B+A);
 }
 dif.sort((a,b)=>a-b);let d=0;
 for(let r=0;r<=m;r++){
   if(r)d+=dif[r-1];
   const k=m-r;
   const g=a*(a-1)/2*z-C-loss+d+(z-rho)*k*(2*a+k-1)/2;
   if(g<=0)throw Error("determinant");
   worst=Math.min(worst,g);count++;
 }
}
console.log({count,worstNumerator:worst,denominator:Q});
