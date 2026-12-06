/*
Erdős #313 partial: mixed balanced/all-denominator scan at fixed squarefree core.
Run: node four-prime-mixed-balanced-gap-core-scan.js 499
At core limit 499: 204 odd squarefree cores, 5,304 oriented endpoint cores,
418,728 denominator allocations, 0 leading survivors.
Scope: even-seed (1,2,2,2) template, d>1, at least two distinct repeated
primes in M. Allowed repeats are balanced with one bad denominator
(inside or outside d), or all-bad inside d. No complementary, crossing,
or concentrated outside-gap allocations. This does not test #313 itself.

For completeness in this scope see four-prime-asymmetric-multiple-balanced-gap-bound.md.
For each oriented core, enumerate only primes in the stripped endpoint
differences or the three pair determinants (the evidence needed by every
nontrivial local choice). At a plain gap prime allocate e freely to
denominators. At a balanced prime assign (r,r,0) to endpoints and e+2r
to the opposite denominator; outside d this uses e=0. For all-bad gap
primes use (a,b,b) with 0<b<e and a<4e and enumerate a superset of the
compatible endpoint valuations (all <e, at least two nonzero, sum
a+2b-e and min<e/2). The s[i] bounds impose d|(C_i-E_i). Combine
local options by multiplication. Each final leading test is exact BigInt
arithmetic on the positive interval of the two moment equations.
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


function v(n,p){return val(abs(n),p)}
function run(N){
 const t={cores:0,alloc:0,denom:0,leading:0,integral:0},out=[];
 const pairs=[[0,1,2],[0,2,1],[1,2,0]];
 for(let n=1;n<=N;n+=2){
 const sf=pf(n);if(sf.some(x=>x[1]!==1))continue;t.cores++;
 const S=B(n),c=[1n,1n,1n],e=[1n,1n,1n];
 function walk(i){
 if(i<sf.length){const p=B(sf[i][0]);for(let j=0;j<3;j++)for(let k=0;k<3;k++)if(j!==k){c[j]*=p;e[k]*=p;walk(i+1);c[j]/=p;e[k]/=p}return;}
 if(c.some((x,i)=>x===e[i]))return;t.alloc++;
 const diff=c.map((x,i)=>abs(x-e[i])),det=pairs.map(([i,j])=>abs(c[i]*e[j]-c[j]*e[i]));
 if(det.some(x=>!x))throw Error('det');
 const primes=[...new Set([...diff,...det].flatMap(x=>pf(Number(x)).map(y=>y[0])))].filter(p=>p%2&&n%p);
 const P=primes.map(ln=>{
  const l=B(ln),s=diff.map(x=>v(x,l)),m=det.map(x=>v(x,l)), rows=[];
  function add(ex,r,a,R=0){rows.push({d:l**B(ex),W:r.map(x=>l**B(x)),A:a.map(x=>l**B(x)),R});}
  for(let ex=0;ex<=Math.min(...s);ex++) for(let a=0;a<=ex;a++)for(let b=0;b<=ex-a;b++)add(ex,[0,0,0],[a,b,ex-a-b]);
  for(let u=0;u<3;u++){
   const [i,j,k]=pairs[u];
   for(let ex=0;ex<=s[k];ex++)for(let r=Math.max(1,ex-s[i],ex-s[j]);r<=ex+m[u];r++){
    const w=[0,0,0],a=[0,0,0];w[i]=w[j]=r;a[k]=ex+2*r;add(ex,w,a,1);
   }
  }
  for(let ex=2;ex<=2*Math.max(...s);ex++)for(let b=1;b<ex;b++)for(let a=b;a<4*ex;a++){
   const tot=a+2*b-ex;if(tot<2||tot>3*(ex-1))continue;
   for(let i=0;i<(a===b?1:3);i++){
    const A=[b,b,b];A[i]=a;
    for(let r0=Math.max(0,ex-s[0]);r0<ex;r0++)for(let r1=Math.max(0,ex-s[1]);r1<ex;r1++){
     const r=[r0,r1,tot-r0-r1];if(r[2]<Math.max(0,ex-s[2])||r[2]>=ex||2*Math.min(...r)>=ex)continue;
     if(r.filter(x=>x>0).length<2)continue;
     if(a===b&&Math.min(...r)===0)continue;
     if(a>b&&((r[(i+1)%3]===0)!==(r[(i+2)%3]===0)))continue;
     add(ex,r,A,1);
    }
   }
  }
  return rows;
 }).filter(rows=>rows.length>1);
 function comb(i,d,W,A,R){
 if(i<P.length){for(const x of P[i])comb(i+1,d*x.d,W.map((w,j)=>w*x.W[j]),A.map((a,j)=>a*x.A[j]),R+x.R);return;}
 if(R<2||d===1n)return;
 t.denom++;
 for(const x of search(d,c.map((u,j)=>u*W[j]),e.map((u,j)=>u*W[j]),A)??[]){
 t.leading++;if(x.integer){t.integral++;out.push({S,d,...x});}}
 }
 comb(0,1n,[1n,1n,1n],c.map((x,j)=>S/(x*e[j])),0);
 }
 walk(0);
 }
 return {t,out};
}

const n=Number(process.argv[2]??"499");
if(!Number.isSafeInteger(n)||n<1||n>499)throw Error("Choose a core limit from 1 to 499.");
console.log(JSON.stringify(run(n),(_,v)=>typeof v==="bigint"?String(v):v,null,2));
