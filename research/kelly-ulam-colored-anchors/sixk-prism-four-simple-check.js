// Exact four-simple-root 6k signed-prism arithmetic certificate.
// Bounds are on type multiplicities, never the total graph order.
// Every test is integer; no approximate square roots or eigenvalues.
const assert=(x,m)=>{if(!x)throw Error(m)};
function isqrt(n){let x=0;while((x+1)*(x+1)<=n)x++;return x}
const profiles=[];
for(let a=1;a<=14;a++)for(let b=1;b<=14;b++)
for(let c=1;c<=14;c++)for(let d=1;d<=14;d++)
for(let e=1;e<=14;e++){
 if(c*e%d)continue;const f=c*e/d;if(f<1||f>14)continue;
 if((a+b)%2||(c+d)%2||(e+f)%2||(a+c+e)%2)continue;
 const N=a+b+c+d+e+f,discount=Number(a===1&&b===1)+2*Number(c===1&&d===1)+2*Number(e===1&&f===1);
 const ua=N-a-discount,ub=N-b-discount;
 if(ua>12||ub>12||(ua>=9&&N-a>12)||(ub>=9&&N-b>12))continue;
 const K=a*c*b*d,R=isqrt(K);if(R*R!==K)continue;
 const top=(a+c+f)*b*d+a*c*(b+d+e),bottom=2*R;
 if(top%bottom)continue;const L=top/bottom;
 if(L>2*(N-1))continue;
 profiles.push({a,b,c,d,e,f,N,L});
}
assert(profiles.length===20,"exact size profile count");
assert(profiles.every(x=>x.a===x.b&&x.c===x.d&&x.e===x.f&&x.L===x.a+x.c+x.e),"paired size balance");
const middle=[],last=[];
for(let {a,c,e,L} of profiles){
 for(let beta=-a-c;beta<=-c-1;beta++)for(let u=-e;u<=0;u++){
  if(c*u%e)continue;const v=c*u/e;
  // Twice the within-type centered signed midpoint coefficients.
  const diag=[2*(beta+a+c)-a,2*(beta+u+L)-c,2*(beta+v+c)+e],sizes=[a,c,e];
  if(diag.some((x,i)=>x < -sizes[i]||x>sizes[i]-2))continue;
  const B=[[a+c,0,-e],[0,u+L,u],[-a,v,v+L-a]];
  const tr=B.reduce((s,r,i)=>s+r[i],0);
  const tr2=B.reduce((s,r,i)=>s+r.reduce((z,v,j)=>z+v*B[j][i],0),0);
  const S=tr-L,twoQ=S*S-(tr2-L*L);assert(twoQ%2===0,"quadratic constant integral");
  const Q=twoQ/2,disc=S*S-4*Q,atL=L*L-S*L+Q;
  middle.push({a,c,e,beta,u,L,S,Q,disc,atL});
  if(disc>0&&Q!==0&&atL!==0)last.push({a,c,e,beta,u,L,S,Q});
 }
}
assert(middle.length===8,"midpoint parameter count");
assert(last.length===0,"distinct invisible roots");
console.log(JSON.stringify({profiles,middle,last},null,2));
