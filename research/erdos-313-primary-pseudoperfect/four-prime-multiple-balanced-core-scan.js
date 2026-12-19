/*
Erdős #313: exact scan for multiple balanced primes outside the gap.
Run: node four-prime-multiple-balanced-core-scan.js 299

Partial scope: even-seed (1,2,2,2) templates in which EVERY nonsimple
prime in the excess lies outside d, occurs in just one coefficient
denominator, and has the balanced endpoint split. There must be at
least two such distinct primes. Mixed patterns are not covered.

Proof of the new finite bound:
By four-prime-asymmetric-balanced-split-lift.md, a balanced prime l
has exponent 2m in the excess; it occurs to exponent m in C_i,E_i
at each of two good indices and to exponent 2m in A_k at the other.
Strip these primes from the endpoints, so C_i=w_i*c_i and E_i=w_i*e_i.
The c_i and e_i are the endpoint triples of the squarefree core S.
Set x_i=d K_i/w_i. The two derivative moments say that
 sum_i x_i/c_i = sum_i e_i/c_i - 3,
 sum_i x_i/e_i = sum_i c_i/e_i - 3.
For a prime balanced on i,j, x_i and x_j have valuation exactly -m:
both K_i,K_j are units there, since d and A_i,A_j are units and the
leading coefficients of d q_i-D and d q_j-D are units modulo l. At k
the weight w_k is coprime to l, so x_k is integral at l.
Multiply the two moment equations by l^m and reduce modulo l^m.
The two columns i,j, with both unknowns units, lie in the kernel.
Multiplying by the adjugate proves that l^m divides c_i*e_j-c_j*e_i.
Thus for each pair the PRODUCT U_ij of all its balanced prime powers
l^m divides that same fixed determinant, without a cutoff on the
number of primes or their exponents.

The three endpoint ratios c_i/e_i are pairwise distinct: equality
would force the third ratio to be an inverse square, impossible for
its squarefree numerator/denominator unless both are 1, giving a
centered quadratic (these primes were stripped equally at each end).
Thus no determinant can vanish. Enumerate the three divisor choices
U_12,U_13,U_23. They are odd, pairwise coprime and coprime to S, and
must collectively contain at least two distinct primes for this run.
Then w_i is the product of adjacent choices and A_i contains the
square of the opposite choice. Since d is coprime to all w_i, it divides
the gcd of the stripped endpoint differences. Allocate its factors
among the denominators, and apply the exact endpoint and leading
checks as in four-prime-asymmetric-direct-endpoint-reconstruction.md.
Any surviving arithmetic tuple would still need identity and prime
specialization checks.

At core limit 299: {"cores":122,"alloc":2616,"weights":24312,"gap":24888,"denom":26040,"leading":0,"integral":0}.
All 26,040 denominator allocations failed the exact leading check.
This sharpens a restricted template search, not the full conjecture.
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
 const t={cores:0,alloc:0,weights:0,gap:0,denom:0,leading:0,integral:0},out=[];
 for(let n=1;n<=N;n+=2){
 const sf=pf(n);if(sf.some(x=>x[1]!==1))continue;t.cores++;
 const S=B(n),c=[1n,1n,1n],e=[1n,1n,1n];
 function walk(i){
 if(i<sf.length){const p=B(sf[i][0]);for(let j=0;j<3;j++)for(let k=0;k<3;k++)if(j!==k){c[j]*=p;e[k]*=p;walk(i+1);c[j]/=p;e[k]/=p}return}
 if(c.some((x,i)=>x===e[i]))return;t.alloc++;
 const pairs=[[0,1],[0,2],[1,2]],dd=pairs.map(([i,j])=>Number(abs(c[i]*e[j]-c[j]*e[i])));if(dd.some(x=>!x))throw Error('ratios');
 const gg=c.reduce((x,y,i)=>g(x,y-e[i]),0n),tab=dd.map(x=>ds(x).filter(y=>y%2&&g(B(y),S)===1n));
 const fac=c.map((x,i)=>S/(x*e[i]));
 for(const a of tab[0])for(const b of tab[1])if(g(B(a),B(b))===1n)for(const q of tab[2]){
 if(g(B(a)*B(b),B(q))!==1n||pf(a).length+pf(b).length+pf(q).length<2)continue;
 t.weights++;
 const k=[B(a)*B(b),B(a)*B(q),B(b)*B(q)],C=c.map((x,i)=>x*k[i]),E=e.map((x,i)=>x*k[i]);
 const rep=[B(q)**2n,B(b)**2n,B(a)**2n];
 for(const dn of ds(Number(gg)))if(dn%2&&g(B(dn),B(a)*B(b)*B(q))===1n){
 t.gap++;const d=B(dn);
 for(const x of ds(dn))for(const y of ds(dn/x)){
 t.denom++;const A=[B(x),B(y),B(dn/(x*y))].map((k,i)=>k*rep[i]*fac[i]);
 const r=search(d,C,E,A); 
 for(const row of r??[]){t.leading++;if(row.integer){t.integral++;out.push({S,d,a,b,q,...row});}}
 }
 }
 }
 }walk(0);
 }
 return {t,out};
}
const n=Number(process.argv[2]??"299");if(!Number.isSafeInteger(n)||n<1||n>5000)throw new Error("Choose a core limit from 1 to 5000.");
console.log(JSON.stringify(run(n),(_,v)=>typeof v==="bigint"?String(v):v,null,2));
