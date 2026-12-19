// All exponent numerators use the common denominator 3,000,000.
const Q=3000000, mu=150, s=270000, a=22, m=16;
let count=0, worst=Infinity;
for(const [h,z] of [[473670,473520],[514500,514350],[473670,558000],[514500,558000]]){
  const p=4*h/3+3,v=Q-h,b=Q-2*p, l=Math.max(0,6*z-v-s+6*mu);
  if(!(2*z-p-s>0&&v-2*s-6*(z-s)-6*mu>0&&5*s-6*mu>0))throw Error("zero-free scales");
  const cost=(a*(a-1)+m*(m-1))/2*p+m*b;
  for(let mask=0;mask<1<<m;mask++){
    let g=a*(a-1)/2*z-cost,k=a;
    for(let j=0;j<m;j++){
      const n=Math.floor((j+1)/2);
      if(mask&(1<<j))g+=(n+1)*v+(j-n)*s-n*mu;
      else g+=k++*z-n*l;
    }
    if(g<=0)throw Error("nonpositive");
    count++;worst=Math.min(worst,g);
  }
}
console.log({count,worstNumerator:worst,denominator:Q});
