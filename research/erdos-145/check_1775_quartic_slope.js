// Erdős dot 2, #145: quartic localization and stronger transverse separation, .1775.
const Q=1000000000n,H=177500000n,V=Q-H,N=36,offset=100n,eta=50000n,ks=[[5,0],[4,1],[1,2],[0,3],[4,0],[2,1]];
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,cmp=(a,b)=>a<b?-1:a>b?1:0;
function one(p,P,[i0,j0]){
 const b=Q-2n*p,B=Q-2n*P,peak=min(P,max(p,Q/4n));
 const T=peak*(Q-2n*peak)+offset*V;
 const C=[],W=[];
 for(let i=0n;i<N;i++)for(let j=0n;j<N;j++){
  if(i<i0||j<j0) C.push([i*p+j*b,i*P+j*B]);
  W.push(i*T+j*V*V);
 }
 C.sort((a,b)=>cmp(a[0],b[0]));W.sort(cmp);let xl=0n,xr=0n,ys=0n,high=-Q*Q,used=0;
 for(let n=1;n<=N;n++){
   xl+=C[n-1][0];xr+=C[n-1][1];ys+=W[n-1];
   const G=ys+BigInt(n*(n-1)/2)*((H-eta)*V-T)-V*max(xl,xr);
   if(n>=3&&G>high){high=G;used=n;}
 }
 return [high,used];
}
let least=new Map(),boxes=0,exceptions=0,fails=new Map();
for(let p=246600000n;p<334600000n;p+=20000n){
 const P=min(p+20000n,334600000n);
 for(const k of ks){const a=one(p,P,k);if(a[0]<=0n){if((k[0]===2&&k[1]===1&&P<=290000000n)||(k[0]===4&&k[1]===0&&P<=264500000n)){const q=k.join(",");let b=fails.get(q)??[String(p),String(P),0];b[1]=String(P);b[2]++;fails.set(q,b);exceptions++;continue;}throw Error("mask "+[p,P,k,a[0]]);}
 if(!least.has(k.join(","))||a[0]<least.get(k.join(","))[0])least.set(k.join(","),[a[0],String(p),a[1]]);}
 boxes++;
}
console.log({boxes,exceptions,fails:[...fails],least:[...least].map(([k,a])=>[k,Number(a[0])/Number(Q*V),a[1],a[2]])});

{
 // The d^4 mask alone does not rule out the mixed leading term d^3q.
 let cells=0,least=1n<<100n;
 for(let p=264440000n;p<334600000n;p+=20000n){
  const P=min(p+20000n,334600000n);
  for(const k of [[4,0],[3,1]]) {
   const g=one(p,P,k)[0];
   if(g<=0n)throw Error("remaining quartic support "+[p,P,k,g]);
   least=min(least,g);
  }
  cells++;
 }
 console.log({higherQuarticCells:cells,bothDegreeFourMasksMargin:Number(least)/Number(Q*V)});
}

{
 const z0=H-eta,z1=185000000n,p=264500000n,eps=1000000n,mu=50000n;
 const L=177400000n,A=246600000n,B=334600000n,I=352000000n,R=411400000n;
 const t=x=>x*(Q-2n*x)+offset*V, maxT=Q*Q/8n+offset*V;
 const checks=[
  t(L),t(R),(H-eta)*V-maxT,V*V-5n*maxT,
  7n*t(L)-V*V,7n*t(A)-V*V,V+Q-4n*A,
  (28n*(H-eta)+V-3n*Q-7n*A)*V-7n*t(A),
  15n*(H-eta)-4n*(Q-B),V*V-6n*t(I),
  21n*(H-eta)-9n*Q+15n*I,Q-H-2n*I,2n*z0-I,
  H-10000n-L,R-(Q-H)/2n-10000n,
  5n*z0-V+eps,V-4n*z1-eps-4n*mu,eps-5n*mu
 ];
 let loss=0n;
 for(let j=0n;j<30n;j++)loss+=max(0n,59n-j-j-4n);
 if(loss!==784n) throw Error("transverse rank penalty");
 for(const z of [z0,z1])checks.push(1770n*z-30n*Q-810n*p-loss*(5n*z-V+eps));
 if(checks.some(x=>x<=0n))throw Error("outer inequalities "+checks.map(String));
 // Exact degree-five identity: F(w,J) at a=b=e=0 and c=-6D is
 // (J-3w^2)^2 + C(w)-9w^4, after setting D=1.
 const J=[0,0,3,-4,5,-6,7];
 const C=[0,0,0,0,9,0,0], W=J.map((_,k)=>{
   let sum=C[k]+(k>=2?-6*J[k-2]:0);
   for(let i=0;i<=k;i++)sum+=J[i]*J[k-i];
   return sum;
 });
 if(W.join()!=="0,0,0,0,0,0,16")throw Error("double quadratic identity");
 console.log({scalarChecks:checks.length,loss:Number(loss),
              transverseMargins:checks.slice(-2).map(String),jet:W});
}
