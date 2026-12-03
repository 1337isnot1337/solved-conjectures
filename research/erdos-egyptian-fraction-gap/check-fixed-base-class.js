// Check the base-class substitutions, not the analytic prime estimate.
// node check-fixed-base-class.js
const gcd=(a,b)=>b?gcd(b,a%b):a;
const mod=(a,b)=>(a%b+b)%b;
function inv(a,m){for(let i=1;i<m;i++)if(mod(a*i,m)===1)return i;throw Error('nonunit');}
function check(v){if(!v)throw Error('failed invariant');}
const units=(m)=>Array.from({length:m-1},(_,i)=>i+1).filter(i=>gcd(i,m)===1);
let crt=0,phaseCancellation=0,cauchy=0,compatibility=0;
for(const F of [5,8,9,10,12,14]){
 const available=[3,5,7,11,13,17].filter(p=>gcd(p,F)===1);
 const [q,s,r0]=available;
 for(const C of units(F))for(const n of [1,2,3,5,7,11,13,17]){
  if(gcd(n,F*q*s*r0)!==1)continue;
  const A=-2,B=3;
  for(const r of [r0,r0+F*q]){
   if(gcd(r,F*q*s*B*n)!==1||gcd(B,r*s)!==1)continue;
   const rs=r*s,L=F*q*rs,b=2;
   const tF=mod(C*inv(q*rs*n,F),F),tq=mod(b*inv(F*rs*n,q),q),trs=mod(A*inv(B*F*q*n,rs),rs);
   const m=mod(q*rs*tF+F*rs*tq+F*q*trs,L);
   check(mod(m*n,F)===C && mod(m*n,q)===mod(b,q)&&mod(B*m*n,rs)===mod(A,rs));
   crt++;
   if(r!==r0){
    for(const h of [-13,1,7,15]){
     const uF0=mod(C*inv(q*r0*s*n,F),F),uq0=mod(b*inv(F*r0*s*n,q),q);
     check(mod((h+F*q)*tF-h*uF0,F)===0);
     check(mod((h+F*q)*tq-h*uq0,q)===0);
     phaseCancellation++;
    }
   }
  }
 }
 for(const C of units(F))for(const v of units(F)){
  const long=mod(C*inv(v,F),F);
  // Fix short class, drop long support with a common positive square bound.
  let projected=0,unrestricted=0;
  for(let m=1;m<=12*F;m++){
   const weight=(m%13-5)**2;
   unrestricted+=weight;
   if(mod(m,F)===long){check(mod(m*v,F)===C);projected+=weight;}
   else check(mod(m*v,F)!==C);
  }
  check(projected<=unrestricted);cauchy++;
 }
 for(const v of units(F)){
  const g=s*q;
  for(const u1 of units(g))for(const u2 of units(g)){
   const n1=v+F*mod((u1-v)*inv(F,g),g);
   const n2=v+F*mod((u2-v)*inv(F,g),g);
   const c1=2,c2=q===3?4:3;
   if(gcd(c2,g)!==1)continue;
   const a=mod(c1*inv(n1,g),g), b=mod(c2*inv(n2,g),g);
   check((a===b)===(mod(n2*inv(n1,g),g)===mod(c2*inv(c1,g),g)));
   check(mod(n2*inv(n1,F),F)===1);
   compatibility++;
  }
 }
}
console.log({crt,phaseCancellation,cauchy,compatibility});
