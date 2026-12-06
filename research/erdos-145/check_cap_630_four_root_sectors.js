// Exact six-dimensional sector checks; run with Node.
function det(A){if(!A.length)return 1n;return A[0].reduce((d,a,i)=>d+(i%2?-a:a)*det(A.slice(1).map(row=>row.filter((_,j)=>i!==j))),0n);}
function onSimplex(F,L,A){
 let pass=true;
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;

   let val=2n*F*d*d;
   for(let i=0;i<A.length;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<A.length;j++)val+=A[i][j]*n[i]*n[j];
   }
   if(val<=0n)pass=false;
 };
 check(new Array(A.length).fill(0n),1n);
 for(let mask=1;mask<(1<<A.length);mask++){
  const I=Array.from({length:A.length},(_,i)=>i).filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=new Array(A.length).fill(0n);
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
 return pass;
}

const Q=12000000;
function checkExact(X,k,K){
 const q=120n*BigInt(Q),m=600n*120n,e=1200n*120n,kap=12n*120n;
 const [h,z,...S]=X.map(t=>120n*BigInt(t)),s=S[0],a=S[3],p=4n*h/3n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n);
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 if(!k){let R=2n*z-p-e;return min(R-s,8n*R-2n*E-7n*m,v-E-7n*(z-R)-7n*m,z-R)>0n;}
 const k0=BigInt(k),b=S.slice(k).reduce((a,b)=>a+b,0n);
 let R=S[k]+e;
 if(k<3)R=max(R,(6n*(z+m)-v-E+2n*b)/(6n-2n*k0)+e,(2n*b+6n*m)/(7n-2n*k0)+e);
 if(k===3&&v+E-6n*(z+m)-2n*a<=0n)return false;
 if(S[k-1]<=R)return false;
 const B=[],J=[],C=[],r=[];
 for(let [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),c=i=>BigInt(i)*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0n);
  const bb=(i,n)=>{const t=S[i];return min(v+E-n*(z-t)-n*m,n===6n?min(7n*t+a,8n*t):(n+1n)*t)-2n*d(i)-8n*m;};
  const b=min(bb(l,BigInt(K0)),bb(u,BigInt(K1)));
  // use a common scale of 12 for all simplex coefficients
  const j=12n*c(u)/k0+6n*b/k0;
  if(b<=0n||j<=12n*R)return false;
  B.push(b);J.push(j);r.push(S[l]);C.push(BigInt(u-l+1));
 }
 const F=12n*(2n*z-p-R),L=r.map(t=>24n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*t+J[i]+6n*B[i]/C[i]-24n*R:12n*min(t,u)+min(J[i],J[j])-24n*R));
 return onSimplex(F,L,A);
}


const sectors=[
 [[165903,143411,105504,64922,41389],1800,2,[[0,0],[1,1]]],
 [[175786,141467,139004,75837,65232],1800,2,[[0,1]]],
 [[167633,151929,84007,75863,56423],1800,3,[[0,0],[1,1],[2,2]]],
 [[172873,172049,78781,70486,45957],1800,3,[[0,0],[1,1],[2,2]]],
 [[164393,126511,78077,72278,56803],1800,3,[[0,0],[1,2]]],
 [[167122,139094,83869,60717,48822],1800,3,[[0,0],[1,1],[2,2]]],
 [[165881,147338,80037,76843,40572],1800,3,[[0,0],[1,2]]],
 [[163919,133580,75885,64884,39372],1800,3,[[0,0],[1,1],[2,2]]],
 [[164554,125256,87674,67864,49054],1800,3,[[0,0],[1,1],[2,2]]],
 [[172085,171607,103109,84359,65991],1000,3,[[0,0],[1,1],[2,2]]]
];
for(const [t,d,k,groups] of sectors){
 const K=groups.map(([i,j])=>[i,j,6,6]);
 const box=[[160200,162500],...t.map(v=>[v-d,v+d])].map(ab=>ab.map(v=>12*v));
 for(let c=0;c<64;c++)if(!checkExact(box.map((ab,i)=>ab[c>>i&1]),k,K))throw Error(`sector ${t}, vertex ${c}`);
}
function coeff(n,j){
 if(j<0)return 0n;
 let b=1n;
 for(let i=0;i<j;i++)b=b*BigInt(n-i)/BigInt(i+1);
 return b;
}
// Coefficients of 1 and lambda^4 in the real-strip example.
const YB=[[-2n,-10n],[4n,0n],[-6n,0n],[8n,0n]];
const model=(j,part,n)=>YB.reduce((a,b,i)=>a+b[part]*coeff(-2,j-i),0n)+(part===0?coeff(n,j):0n);
if(model(7,0,-4)!==0n||model(7,1,-4)!==80n||model(8,0,-4)!==25n||model(8,1,-4)!==-90n)throw Error("example jets");
const h=161000n,z=165000n,a=116000n,Q0=1000000n;
if(!(a<z && 8n*z-4n*a>Q0-h && 3n*a>6n*z-4n*h-3n && z<4n*a))throw Error("example exponents");
console.log({sectors:sectors.length,vertices:sectors.length*64,example:"real-strip jets checked"});
