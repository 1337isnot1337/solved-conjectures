/*
Exact Erdős #313 balanced and all-denominator gap-prime search.
Run: node four-prime-balanced-and-all-gap-core-scan.js 101

Scope: the even-seed (1,2,2,2) template with one repeated prime l
dividing d. This covers the balanced single-denominator case and the
case of all three denominators. The complementary single-denominator
case is handled separately by four-prime-complementary-gap-core-scan.js.

Completeness at fixed core S follows from
four-prime-asymmetric-repeated-gap-core-bound.md. For the balanced
case the two moments on stripped endpoints determine dK_1/l^r and
dK_2/l^r. Their l-valuations recover r exactly because K_1,K_2 are units.
The simple-prime derivative congruence gives dK_3=C_3+E_3 mod c_3*e_3.
For three denominators the search uses l^(floor(e/2)+1)<=S-1, exponents
(a,b,b) with b<e, a<4e, and equal endpoint valuations r_i<e. The code
enumerates a superset of the proven root-distance patterns to avoid
relying on additional filtering. The leading search is exact and
logarithmic on the positive integer h_3 interval by convexity.
No leading survivor was found; any survivor would still need a full
polynomial and specialization check.

At core limit 101: {"cores":42,"alloc":384,"balancedK":8,"balancedRecords":0,"balancedDenoms":0,"allRecords":748,"allDenoms":748,"leading":0,"integral":0}.
Combined with the two outside-gap scans and the complementary gap
scan, this excludes a sole repeated prime at each odd squarefree
core through 101 in the stated template. It is not a solution of #313.
*/

const B=BigInt,abs=x=>x<0n?-x:x,max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b,ceil=(a,b)=>(a+b-1n)/b;
function floor(a,b){return a<0n?-ceil(-a,b):a/b}
function pf(n){const f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++}f.push([p,e]);}if(n>1)f.push([n,1]);return f}
function ds(n){const d=[];for(let k=1;k*k<=n;k++)if(n%k===0){d.push(k);if(k*k!==n)d.push(n/k)}return d}
function search(d,C,E,A){
 if(C.some((x,i)=>x===E[i]||(x-E[i])%d!==0n))return null;
 const M=C[0]*C[1]*C[2],w=C.map(x=>M/x),z=E.map(x=>M/x), f=w.reduce((a,x,i)=>a+x*E[i],-3n*M),g=z.reduce((a,x,i)=>a+x*C[i],-3n*M);
 let D=w[0]*z[1]-w[1]*z[0];const pm=D<0n?-1n:1n;D*=pm;if(!D)throw Error('det');
 const a=[pm*(f*z[1]-w[1]*g),pm*(w[0]*g-f*z[0]),0n], b=[pm*(w[1]*z[2]-w[2]*z[1]),pm*(w[2]*z[0]-w[0]*z[2]),D];
 let lo=1n,hi=floor(min(C[2]*f,E[2]*g)-1n,M);
 for(let i=0;i<2;i++){if(b[i]>0n)lo=max(lo,floor(-a[i],b[i])+1n);else if(b[i]<0n)hi=min(hi,floor(a[i]-1n,-b[i]));else if(a[i]<=0n)return [];}
 if(lo>hi)return [];
 const X=A.map(x=>d*x*D);
 function F(h){const Y=X.map((x,i)=>x+a[i]+b[i]*h);return [X[0]*Y[1]*Y[2]+X[1]*Y[0]*Y[2]+X[2]*Y[0]*Y[1],Y[0]*Y[1]*Y[2]]}
 const cmp=(x,y)=>x[0]*y[1]-y[0]*x[1],cut=(l,r,pred)=>{while(l<r){const m=(l+r)/2n;if(pred(m))r=m;else l=m+1n;}return l;};
 const h0=cut(lo,hi,h=>cmp(F(h),F(h+1n))<=0n);
 const pts=[cut(lo,h0,h=>cmp(F(h),[1n,1n])<=0n),cut(h0,hi,h=>cmp(F(h),[1n,1n])>=0n)];
 if(h0<hi)pts.push(h0+1n);
 return [...new Set(pts)].filter(h=>!cmp(F(h),[1n,1n])).map(h=>{const t=a.map((x,i)=>x+b[i]*h), ok=t.every(x=>x%(D*d)===0n);return {C,E,h,integer:ok,K:ok?t.map(x=>x/(D*d)):null,A};});
}

function g(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function val(v,p){let e=0;if(!v)throw Error('zero');while(v%p===0n){v/=p;e++;}return e}
function run(N){
 const t={cores:0,alloc:0,balancedK:0,balancedRecords:0,balancedDenoms:0,allRecords:0,allDenoms:0,leading:0,integral:0},out=[];
 for(let n=1;n<=N;n+=2){
 const sl=pf(n);if(sl.some(x=>x[1]!==1))continue;t.cores++;
 const S=B(n),c=[1n,1n,1n],e=[1n,1n,1n];
 function walk(i){
 if(i<sl.length){const p=B(sl[i][0]);for(let j=0;j<3;j++)for(let k=0;k<3;k++)if(j!==k){c[j]*=p;e[k]*=p;walk(i+1);c[j]/=p;e[k]/=p}return}
 if(c.some((x,i)=>x===e[i]))return;t.alloc++;
 const w=c.map(x=>S/x),z=e.map(x=>S/x),sf=w.reduce((a,x,i)=>a+x*e[i],-3n*S),sg=z.reduce((a,x,i)=>a+x*c[i],-3n*S);
 const Dt=w[0]*z[1]-w[1]*z[0];if(!Dt)throw Error('det0');
 const fac=c.map((x,i)=>S/(x*e[i]));
 const diff=Number(abs(c[2]-e[2]));
 function keep(rs,kind,l,d){for(const x of rs??[]){t.leading++;if(x.integer){t.integral++;out.push({kind,S,l,d,...x});}}}
 for(const dn of ds(diff))if(dn>=3&&dn%2)for(const [ln,ex] of pf(dn)){
 const l=B(ln), d=B(dn), V=l**B(ex), d0=dn/Number(V);
 const mm=c[2]*e[2], j0=(c[2]+e[2])%mm || mm;
 for(let h=j0;h*S<min(c[2]*sf,e[2]*sg);h+=mm){
  if(h%d)continue;t.balancedK++;
  const P=sf-w[2]*h,Q=sg-z[2]*h,t1=P*z[1]-w[1]*Q,t2=w[0]*Q-P*z[0];
  if(t1*Dt<=0n||t2*Dt<=0n)continue;
  const r=ex-val(t1,l)+val(Dt,l);if(r<1||r!==ex-val(t2,l)+val(Dt,l))continue;
  const U=l**B(r);
  if((U*t1)%(Dt*d)||(U*t2)%(Dt*d))continue;
  const C=[U*c[0],U*c[1],c[2]],E=[U*e[0],U*e[1],e[2]];
  if(C.some((v,i)=>(v-E[i])%d))continue;t.balancedRecords++;
  const K=[U*t1/(Dt*d),U*t2/(Dt*d),h/d];
  for(const g0 of ds(d0))for(const h0 of ds(d0/g0)){
   t.balancedDenoms++;
   const A=[B(g0),B(h0),B(d0/(g0*h0))*V*U*U].map((x,i)=>x*fac[i]),X=A.map((x,i)=>x+K[i]);
   if(X.some(x=>x%d))continue;
   if(A[0]*X[1]*X[2]+A[1]*X[0]*X[2]+A[2]*X[0]*X[1]!==X[0]*X[1]*X[2])continue;
   t.leading++;t.integral++;out.push({kind:'balanced',S,l,d,C,E,K,A});
  }
 }
 }
 const gcd=c.reduce((x,y,i)=>g(x,y-e[i]),0n);
 for(let ln=3;ln<=n;ln+=2)if(pf(ln).length===1&&pf(ln)[0][1]===1&&n%ln){
 const l=B(ln);for(let ex=2;l**B(Math.floor(ex/2)+1)<=S-1n;ex++){
 const V=l**B(ex);
 for(let b=1;b<ex;b++)for(let a=b;a<4*ex;a++){
 const A0=a+2*b-ex;if(A0<2||A0>3*(ex-1))continue;
 for(let r0=0;r0<ex;r0++)for(let r1=0;r1<ex;r1++){
 const r2=A0-r0-r1;if(r2<0||r2>=ex||[r0,r1,r2].filter(j=>j>0).length<2)continue;
 if(a===b&&Math.min(r0,r1,r2)===0)continue;
 if(a>b&&((r1===0)!==(r2===0)))continue;
 const R=[r0,r1,r2].map(x=>l**B(x)),C=c.map((x,i)=>x*R[i]),E=e.map((x,i)=>x*R[i]);
 if(C.some((v,i)=>(v-E[i])%V))continue;t.allRecords++;
 for(const dn of ds(Number(gcd)))if(dn%2&&dn%ln){
 const d=V*B(dn);
 for(const u of ds(dn))for(const v of ds(dn/u)){
 const A=[B(u)*l**B(a),B(v)*l**B(b),B(dn/(u*v))*l**B(b)].map((x,i)=>x*fac[i]);
 t.allDenoms++;keep(search(d,C,E,A),'all',l,d);
 }
 }
 }
 }
 }
 }
 }walk(0);
 }
 return {t,out};
}
const n=Number(process.argv[2]??"101");if(!Number.isSafeInteger(n)||n<1||n>5000)throw new Error("Choose a core limit from 1 to 5000.");
console.log(JSON.stringify(run(n),(_,v)=>typeof v==="bigint"?String(v):v,null,2));
