const Q=12000000n, C=1920000n, mu=600n, U=960000n, gap=12000n;
let least=1,count=0;
for(const [h,z] of [[1894680n,1894080n],[2058000n,2057400n],[1894680n,2232000n],[2058000n,2232000n]])for(const s of [1092000n,z]){
 const v=Q-h,p=4n*h/3n+12n,A=6n*z-v-s+C;
 const R=[U+gap,A/4n+gap,2n*C/5n+gap].reduce((a,b)=>a>b?a:b);
 if(A%4n!==0n||!(s>R&&R>U&&6n*z-v-s+C-4n*R+6n*mu<0n&&2n*C-5n*R+6n*mu<0n))throw Error("large circle");
 const g=v-6n*(z-s),d=6n*s-C;
 const beta=(g<d?g:d)-s-C-8n*mu;
 if(!(beta>0n))throw Error("small circle");
 const H=2n*(s-R)+beta,M=(2n*z-R-p)*H-2n*(s-R)**2n;
 if(M*1000n<=5n*Q*H)throw Error("margin");
 least=Math.min(least,Number(M)/Number(Q*H));count++;
}
const cap3=1986000n,v=Q-cap3,p=4n*cap3/3n+12n,Z=2160000n;
if(!(16n*Z+2n*v>3n*Q+7n*p&&6n*(Z+mu)-v<1280400n+C))throw Error("cap three arithmetic");
console.log({count,least});
