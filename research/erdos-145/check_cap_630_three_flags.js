// Exact replay for three separated poles in the (6,3,0) cap.
// Node: node check_cap_630_three_flags.js
const Q=3000000n,mu=150n,R=1200n,eps=300n;
const boxes=[
 [[160200,162500],[170000,172000],[150000,154000],[135000,140000],[119000,124000]],
 [[160200,162500],[167000,170000],[148000,158000],[130000,141000],[108000,125000]],
 [[160200,162500],[172000,175000],[154000,164000],[137000,149000],[123000,134000]],
 [[160200,162500],[174000,176000],[161000,167000],[144000,152000],[128000,138000]],
];
const min=(a,b)=>a<b?a:b;
function det(A){if(!A.length)return 1n;return A[0].reduce((d,a,i)=>d+(i%2?-a:a)*det(A.slice(1).map(row=>row.filter((_,j)=>i!==j))),0n);}
const ok=(p,tag)=>{if(!p)throw Error(tag)};
let stationary=0,vertices=0;
function onSimplex(F,L,A){
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;
   stationary++;
   let val=2n*F*d*d;
   for(let i=0;i<3;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<3;j++)val+=A[i][j]*n[i]*n[j];
   }
   ok(val>0n,"simplex minimum");
 };
 check([0n,0n,0n],1n);
 for(let mask=1;mask<8;mask++){
  const I=[0,1,2].filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=[0n,0n,0n];
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
}
const margin=7500n; // 0.0025
for(const box of boxes)for(let c=0;c<32;c++){
 const [h,z,s,u,w]=box.map((ab,i)=>3n*BigInt(ab[c>>i&1]));
 const p=4n*h/3n+3n,v=Q-h,E=s+u+w;
 const r=[s,u,w],D=[E,2n*u+w,3n*w];
 const K=7n;
 const B=r.map((t,i)=>min(v+E-K*(z-t),(K+1n)*t)-2n*D[i]-(K+4n)*mu);
 const J=D.map((d,i)=>2n*d+B[i]); // six times the index exponent
 ok(w>R&&s-u>eps&&u-w>eps&&z-s>eps,"pole separation");
 ok(v+E>6n*(z+mu)&&B.every(b=>b>margin)&&J.every(j=>j>6n*R),"contour");
 const F=6n*(2n*z-p-R-margin),L=r.map(t=>12n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?6n*t+J[i]+3n*B[i]-12n*R:6n*min(t,u)+min(J[i],J[j])-12n*R));
 onSimplex(F,L,A);vertices++;
}
console.log({boxes:boxes.length,vertices,stationary,savingAbove:'.0025'});
