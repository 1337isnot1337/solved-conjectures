/*
Exact complementary repeated-gap-prime scan for Erdős #313.
Run: node four-prime-complementary-gap-core-scan.js 101

Scope only: even-seed (1,2,2,2) templates whose excess has one repeated
prime l dividing the first gap, in one denominator with complementary
endpoint valuations. See four-prime-asymmetric-complementary-gap-finite.md
and four-prime-asymmetric-complementary-gap-effective.md.

A contains the two good denominators and the fixed factor H of the third
denominator H*U. The cutoff routine uses coefficient L1 bounds and only
rounds constants upward. The search routine solves both endpoint moments
and tests the strictly convex leading reciprocal sum on the allowed
integer h3 interval using binary search. It checks the integer
minimizer's neighbor too (the discrete minimum may have two entries).
Remaining integrality and full residual equations can be checked on
the reported survivors; no leading survivor occurred in this run.

At N=101: {"cores":42,"alloc":612,"gaps":616,"denoms":864,"powers":47392,"endpoint":31372,"lead":0,"integral":0}
The counts may include extra denominator allocations allowed by the
arithmetic screen. There is no cutoff on the repeated exponent except
the proven bound. This is a partial result, not a solution to #313.
*/

const B=BigInt,abs=x=>x<0n?-x:x,max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b,ceil=(a,b)=>(a+b-1n)/b;
function floor(a,b){return a<0n?-ceil(-a,b):a/b}
function pf(n){const f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++}f.push([p,e]);}if(n>1)f.push([n,1]);return f}
function ds(n){const d=[];for(let k=1;k*k<=n;k++)if(n%k===0){d.push(k);if(k*k!==n)d.push(n/k)}return d}
function cutoff(S,V,d,c,e,A){
 const [c1,c2,c3]=c,[e1,e2,e3]=e,[A1,A2,H]=A;
 const P=ceil(e1,c1)+ceil(e2,c2)+ceil(e3,c3),Q=ceil(c2,e2)+ceil(c1,e1)+ceil(c3,e3);
 const C=2n*d*(ceil(A1,V*e1)+ceil(A2,V*c2));
 const einv=max(ceil(4n*c1,e1*c3),ceil(4n*e2,c2*e3));
 const rr=1n+d*H*einv;
 const U0=max(2n*C,max(ceil(4n*(3n+ceil(e2*Q,c2))*c1,e1),ceil(4n*(3n+ceil(c1*P,e1))*e2,c2)));
 const bb=[2n*d*A1*rr,2n*d*A2*rr,2n*d*C*H];
 const r=[c.map(x=>S/x),e.map(x=>S/x)];r[0][2]*=V;r[1][2]*=V;
 const J=[V*(S/c1*e1+S/c2*e2+abs(S/c3*e3-3n*S)),V*(S/e1*c1+S/e2*c2+abs(S/e3*c3-3n*S))];
 let Z=U0;
 for(let i=0;i<3;i++){
  const [j,k]=[0,1,2].filter(x=>x!==i), D=r[0][j]*r[1][k]+r[0][k]*r[1][j], q0=J[0]+bb[i]*r[0][i],q1=J[1]+bb[i]*r[1][i];
  const n=[];n[i]=bb[i]*D;n[j]=q0*r[1][k]+q1*r[0][k];n[k]=r[0][j]*q1+r[1][j]*q0;
  const X=A.map(x=>d*x*D),Y=X.map((x,j)=>x+n[j]);
  Z=max(Z,1n+max(D,Y[0]*Y[1]*Y[2]+X[0]*Y[1]*Y[2]+X[1]*Y[0]*Y[2]+X[2]*Y[0]*Y[1]));
 }return Z;
}
function search(S,V,d,c,e,A,U){
 const C=[V*c[0],V*U*c[1],c[2]], E=[V*U*e[0],V*e[1],e[2]];
 if(C.some((x,i)=>x===E[i]||(x-E[i])%d!==0n))return null;
 const M=S*V*V*U,w=C.map(x=>M/x),z=E.map(x=>M/x), f=w.reduce((a,x,i)=>a+x*E[i],-3n*M),g=z.reduce((a,x,i)=>a+x*C[i],-3n*M);
 let D=w[0]*z[1]-w[1]*z[0];const pm=D<0n?-1n:1n;D*=pm;if(!D)throw Error('det');
 const a=[pm*(f*z[1]-w[1]*g),pm*(w[0]*g-f*z[0]),0n], b=[pm*(w[1]*z[2]-w[2]*z[1]),pm*(w[2]*z[0]-w[0]*z[2]),D];
 let lo=1n,hi=floor(min(C[2]*f,E[2]*g)-1n,M);
 for(let i=0;i<2;i++){if(b[i]>0n)lo=max(lo,floor(-a[i],b[i])+1n);else if(b[i]<0n)hi=min(hi,floor(a[i]-1n,-b[i]));else if(a[i]<=0n)return [];}
 if(lo>hi)return [];
 const X=[A[0],A[1],A[2]*U].map(x=>d*x*D);
 function F(h){const Y=X.map((x,i)=>x+a[i]+b[i]*h);return [X[0]*Y[1]*Y[2]+X[1]*Y[0]*Y[2]+X[2]*Y[0]*Y[1],Y[0]*Y[1]*Y[2]]}
 const cmp=(x,y)=>x[0]*y[1]-y[0]*x[1],cut=(l,r,pred)=>{while(l<r){const m=(l+r)/2n;if(pred(m))r=m;else l=m+1n;}return l;};
 const h0=cut(lo,hi,h=>cmp(F(h),F(h+1n))<=0n);
 const pts=[cut(lo,h0,h=>cmp(F(h),[1n,1n])<=0n),cut(h0,hi,h=>cmp(F(h),[1n,1n])>=0n)];
 if(h0<hi)pts.push(h0+1n);
 return [...new Set(pts)].filter(h=>!cmp(F(h),[1n,1n])).map(h=>{const t=a.map((x,i)=>x+b[i]*h), ok=t.every(x=>x%(D*d)===0n);return {C,E,h,integer:ok,K:ok?t.map(x=>x/(D*d)):null,A:[A[0],A[1],A[2]*U]};});
}
function run(N){
 const t={cores:0,alloc:0,gaps:0,denoms:0,powers:0,endpoint:0,lead:0,integral:0},out=[];
 for(let n=1;n<=N;n+=2){const sf=pf(n);if(sf.some(x=>x[1]!==1))continue;t.cores++;
 const S=B(n),c=[1n,1n,1n],e=[1n,1n,1n];
 function walk(i){
 if(i<sf.length){const p=B(sf[i][0]);for(let j=0;j<3;j++)for(let k=0;k<3;k++)if(j!==k){c[j]*=p;e[k]*=p;walk(i+1);c[j]/=p;e[k]/=p}return}
 if(c[2]===e[2])return;t.alloc++;
 for(const dn of ds(Number(abs(c[2]-e[2]))))if(dn>=3&&dn%2)for(const [l,q] of pf(dn)){
 t.gaps++;const d=B(dn),V=B(l)**B(q), d0=dn/Number(V);
 for(const g of ds(d0))for(const h of ds(d0/g)){
 t.denoms++;const A=[B(g),B(h),B(d0/(g*h))*V**3n].map((x,j)=>x*(S/(c[j]*e[j])));
 const bound=cutoff(S,V,d,c,e,A);
 for(let U=B(l);U<=bound;U*=B(l)){t.powers++;const res=search(S,V,d,c,e,A,U);if(res===null)continue;t.endpoint++;
 for(const j of res){t.lead++;if(j.integer){t.integral++;out.push({S,l,V,U,d,...j});}}
 }
 }
 }
 }walk(0);
 }
 return {t,out}
}
const n=Number(process.argv[2] ?? "101");
if (!Number.isSafeInteger(n) || n<1 || n>5000) throw new Error("Choose a core limit from 1 to 5000.");
console.log(JSON.stringify(run(n),(_,v)=>typeof v==="bigint"?String(v):v,null,2));
