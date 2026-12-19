const Q=3000000n, B=120000n, R=B, mu=150n,r=2n;
let worst=1;
for(const [h,z] of [[473670n,473520n],[514500n,514350n],[473670n,558000n],[514500n,558000n]]){
 const p=4n*h/3n+3n,v=Q-h,beta=v-r*z-B-(2n*r+8n)*mu;
 if(!(beta>0n&&z>R&&7n*z-v-B-8n*mu>0n&&4n*z-v+R+6n*mu<0n&&2n*B-3n*R+6n*mu<0n))throw Error("scale");
 const A=4n*(z-R)+beta; // four times the quadratic coefficient, scaled by Q
 const numerator=(2n*z-R-p)*A-4n*(z-R)**2n;
 if(numerator*1000n<=3n*Q*A)throw Error("leading margin");
 worst=Math.min(worst,Number(numerator)/Number(Q*A));
}
console.log({vertices:4,worstLeadingMargin:worst});
