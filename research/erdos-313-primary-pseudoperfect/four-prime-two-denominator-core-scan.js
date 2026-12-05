/*
Exact Erdős #313 two-denominator search. Run: node four-prime-two-denominator-core-scan.js 299

Partial result: in the even-seed (1,2,2,2) template, no odd squarefree
S<=299 allows a sole repeated prime l outside d in exactly two denominators.
This does not solve Erdős #313.

Proof of completeness for this slice: see
four-prime-asymmetric-two-denominator-core-bound.md,
four-prime-asymmetric-two-bad-split-lift.md and
four-prime-asymmetric-two-bad-intermediate.md.
The proof gives finite bounds on U=l^m and V=l^a independently of gap
and seed. Each T bound is at most 3*S^2 (each numerator factor <= S),
so the sieve cap 3*N^2 does not omit a candidate prime.
For the crossing, the good-index h3=d*K3 has valuation a.
For the intermediate case it has valuation a+j, because J/l^j has
unit leading coefficient. Both bad h1,h2 are units at l; the normalized
bad polynomials have unit leading coefficients. At simple primes the
endpoint congruence gives h3=C3+E3 modulo c3*e3.
The two endpoint equations uniquely recover h1,h2 from h3: the
two bad C/E ratios cannot coincide. In the intermediate case equality
of the core ratios would force c3/e3 to be an inverse square and hence
all stripped factors to be 1, already excluded (S=1). In the crossing
case their l-valuations are opposite. The checks impose the two
integrality congruences by refining the progression for h3.
For each remaining vector, enumerate d dividing both its entries and
the endpoint differences, and allocate the prime powers of d among A_i.
The simple excess primes have forced denominator index. Any leading
survivor would still need full identity and specialization checks.

At N=299: {"cores":122,"alloc":3787,"cross":1472080,"inter":86118,"budget":70442,"k":2710,"positive":62,"gap":70,"denom":24,"leading":0}
The two power-record counts are after excluding equal endpoints. All
equations and progression logic use exact integer arithmetic.
*/

const B=BigInt, abs=x=>x<0n?-x:x, mod=(a,n)=>(a%n+n)%n;
function g(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function inv(a,n){let x=0n,y=1n,r=n,s=mod(a,n);while(s){const k=r/s;[r,s]=[s,r-k*s];[x,y]=[y,x-k*y]}if(r!==1n)throw Error('inv');return mod(x,n)}
function ds(a){const v=[];for(let j=1n;j*j<=a;j++)if(a%j===0n){v.push(j);if(j*j!==a)v.push(a/j)}return v}
function run(N){
 const P=[],mark=new Uint8Array(3*N*N+1);for(let j=3;j<mark.length;j+=2)if(!mark[j]){P.push(j);for(let k=j*j;k<mark.length;k+=2*j)mark[k]=1}
 const t={cores:0,alloc:0,cross:0,inter:0,budget:0,k:0,positive:0,gap:0,denom:0,leading:0},out=[];
 for(let n=1;n<=N;n+=2){
 const p=[];for(const z of P){if(z>n)break;if(n%z===0)p.push(B(z));}if(p.reduce((x,y)=>x*y,1n)!==B(n))continue;
 const S=B(n),c=[1n,1n,1n],e=[1n,1n,1n];t.cores++;
 function check(l,V,C,E,Z,kind){
 if(C.some((v,i)=>v===E[i]))return;t[kind]++;
 const M=S*V*V,w=C.map(v=>M/v),f=E.map(v=>M/v);
 const a=w.reduce((x,y,i)=>x+y*E[i],-3n*M),b=f.reduce((x,y,i)=>x+y*C[i],-3n*M);
 const cut=i=>C[i]*a<E[i]*b?C[i]*a:E[i]*b;
 if(cut(0)<=M*V&&cut(1)<=M*V)return;t.budget++;
 const A=a*f[1]-w[1]*b,AA=w[1]*f[2]-w[2]*f[1], D=w[0]*b-f[0]*a,DD=w[2]*f[0]-w[0]*f[2];
 const det=w[0]*f[1]-w[1]*f[0],d0=abs(det);if(!det)throw Error('det');
 const m=c[2]*e[2],hinit=mod((C[2]+E[2])*inv(Z,m),m)||m;
 let h=Z*hinit,step=Z*m;
 function impose(q,k){const x=q+k*h,y=k*step,u=g(y,d0),r=d0/u;if(x%u)return false;h+=step*mod((-x/u)*inv(y/u,r),r);step*=r;return true;}
 if(!impose(A,AA)||!impose(D,DD))return;
 for(;h*M<cut(2);h+=step){
 t.k++;if(h%(Z*l)===0n)continue;
 const h1=(A+AA*h)/det,h2=(D+DD*h)/det;if(h1<=0n||h2<=0n||h1%l===0n||h2%l===0n||(h1<=V&&h2<=V))continue;t.positive++;
 let G=g(g(h,h1),h2);for(let i=0;i<3;i++)G=g(G,C[i]-E[i]); 
 for(const d of ds(G))if(d%2n&&d%l){
 t.gap++;const K=[h1/d,h2/d,h/d];
 for(const u of ds(d))for(const v of ds(d/u)){
 const A0=[u*V,v*V,d/(u*v)].map((x,i)=>x*(S/(c[i]*e[i])));
 if(K[0]<=A0[0]&&K[1]<=A0[1])continue;t.denom++;
 const L=A0.map((x,i)=>x+K[i]);if(L.some(x=>x%d))continue;
 if(A0[0]*L[1]*L[2]+A0[1]*L[0]*L[2]+A0[2]*L[0]*L[1]!==L[0]*L[1]*L[2])continue;
 t.leading++;out.push({S,l,V,d,C,E,K,A0});
 }
 }
 }
 }
 function walk(i){
 if(i<p.length){const a=p[i];for(let j=0;j<3;j++)for(let k=0;k<3;k++)if(j!==k){c[j]*=a;e[k]*=a;walk(i+1);c[j]/=a;e[k]/=a}return}
 t.alloc++;
 const b1=e[1]*e[2],T1=c[0]*b1+e[0]*c[1]*e[2]+e[0]*c[2]*e[1],b2=c[0]*c[2],T2=e[1]*b2+c[1]*e[0]*c[2]+c[1]*e[2]*c[0];
 const b3=e[0]*e[1]*e[2],T3=(c[0]*e[1]*e[2]+c[1]*e[0]*e[2]+c[2]*e[0]*e[1])*(e[0]>e[1]?e[0]:e[1]);
 for(const z of P){const l=B(z);if(l*b1>=T1&&l*b2>=T2&&l*b3>=T3)break;if(S%l===0n)continue;
 for(let U=l;;U*=l){const cross=U*b1<T1||U*b2<T2,inter=U*b3<T3;if(!cross&&!inter)break;
 if(cross)check(l,U*U,[U*c[0],c[1],U**3n*c[2]],[e[0],U*e[1],U**3n*e[2]],U*U,'cross');
 if(inter)for(let V=U*U*l;V*b3<U*T3;V*=l){
 if(S===1n)throw Error('core1');const Z=(V/U)**2n;check(l,V,[U*c[0],U*c[1],Z*c[2]],[e[0],e[1],V*V*e[2]],Z,'inter');
 }
 }
 }
 }
 walk(0);
 }
 return {t,out};
}
const n=Number(process.argv[2] ?? "299");
if (!Number.isSafeInteger(n) || n<1 || n>5000) throw new Error("Choose an integer core limit from 1 to 5000.");
console.log(JSON.stringify(run(n),(_,v)=>typeof v==="bigint"?String(v):v,null,2));
