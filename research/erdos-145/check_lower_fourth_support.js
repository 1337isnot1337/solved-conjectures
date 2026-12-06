// Run with Node. Exact endpoint checks for the lower fourth-moment support sieve.
const B=1000000, eta=50, eps=100, L=45;
const endpoints=[[157890,[[7,0],[4,1],[2,2],[0,3]]],
                 [160200,[[1,2]]],[162500,[[6,0]]],
                 [165500,[[3,1]]],[169800,[[5,0]]]];
const ensure = v => { if (!v) throw Error("failed exact comparison"); };
let certs=0, lowest=1, maxUsed=0;
for(const [h,masks] of endpoints){
 const p=4*h+3, v=B-h;
 const T=p*(3*B-2*p)+9*eps*v, V=9*v*v, Z=9*(h-eta)*v-T;
 const rows=[]; for(let i=0;i<L;i++)for(let j=0;j<L;j++)rows.push(i*T+j*V);
 rows.sort((a,b)=>a-b); const G=[];let W=0;
 for(let j=0;j<L;j++){W+=rows[j];G.push(W+j*(j+1)/2*Z);}
 for(const [a,b] of masks){
  const cols=[];for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(i<a||j<b)
    cols.push([i*p+j*(3*B-2*p),i-2*j]);
  cols.sort((a,b)=>a[0]-b[0]); let cost=0,slope=0,best=0,used=0;
  for(let j=0;j<L;j++){
   cost+=cols[j][0];slope+=cols[j][1];const A=j*(j+1)/2;
   // Along the upper boundary, gain derivative is at least (9/25)A;
   // (4/3)*slope is the reference cost derivative.
   if(j>=2&&slope>=0&&27*A>100*slope&&G[j]-3*v*cost>best){best=G[j]-3*v*cost;used=j+1;}
  }
  ensure(best>0);certs++;lowest=Math.min(lowest,best/(9*B*v));maxUsed=Math.max(maxUsed,used);
 }
}
const h0=157890,h1=171500,m=512,lambda=104000,p0=4*h0+3,p1=4*h1+3;
ensure(3*(2*m-1)*(h0-eta)-3*(m-1)*lambda-3*B-(m-3)*p0>3*160000);
ensure(3*(16*186000+2*(B-h1)-3*B)>7*p1);
ensure((B-h1)>4*186000+8*eta && B-h0<5*186000);
function bin(n,k){if(k<0)return 0; if(n<0)return (k%2?-1:1)*bin(-n+k-1,k);if(k>n)return 0;let r=1;for(let j=1;j<=k;j++)r=r*(n-j+1)/j;return Math.round(r);}
const U=k=>[...Array.from({length:4},(_,j)=>+(j===k)),...Array.from({length:2},(_,j)=>2*bin(-2,k-j))];
const W=k=>[...Array.from({length:4},(_,j)=>bin(-2,k-j)),...Array.from({length:2},(_,j)=>bin(-4,k-j))];
function det(a){if(a.length===1)return a[0][0];return a.reduce((s,r,j)=>s+(-1)**j*a[j][0]*det(a.filter((x,i)=>i!==j).map(r=>r.slice(1))),0);}
const rootMatrix=det([U(0),U(1),U(2),U(3),W(7),W(8)]);
ensure(rootMatrix===-400);
console.log({certs,lowest,maxUsed,rootMatrix});
