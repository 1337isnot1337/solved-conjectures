// Exact lower-strip nearest-root certification, scale Q.
const Q=3000000n, mu=150n, eps=3000n, Z=558000n;
const caps=[
 [473670n,480600n,6n,273000n,[0n,0n,0n,8n,7n]],
 [480600n,487500n,6n,277050n,[0n,0n,8n,0n,-1n]],
 [487500n,496500n,5n,320100n,[0n,8n,7n,6n,-1n]],
 [496500n,509400n,5n,326100n,[8n,7n,6n,-1n]],
];
let points=0, min=1;
for(const [lo,hi,a,s,tests] of caps){
 const base=[[lo,lo-mu],[hi,hi-mu],[hi,Z],[lo,Z]];
 for(let j=0;j<tests.length;j++){
   const K=tests[j],r=BigInt(j+1);
   if(K===-1n)continue;
   const sign=([h,z])=>K*(z+mu)-(Q-h)-r*s;
   const verts=base.map(([h,z])=>[h,z,1n]);
   if(K)for(let i=0;i<4;i++){
     const P=base[i], R=base[(i+1)%4], f=sign(P),g=sign(R);
     if(f*g<0n){
       let den=g-f,h=g*P[0]-f*R[0],z=g*P[1]-f*R[1];
       if(den<0n){den=-den;h=-h;z=-z}
       verts.push([h,z,den]);
     }
   }
   for(const [h,z,d] of verts){
     const v=Q*d-h,p=4n*h+9n*d,rho=6n*z-p-3n*eps*d;
     // rho is stored with an extra factor of three, allowing rational h.
     const e0=r*s*d,e1=K*(z+mu*d)-v,e=!K||e0<e1?e0:e1;
     const margins=[rho-3n*s*d,(a+1n)*rho-6n*e-3n*a*mu*d,
       3n*(v-e-a*(z+mu*d))+a*rho,rho];
     for(const L of margins){if(L<=0n)throw Error("exponent margin");min=Math.min(min,Number(L)/Number(3n*Q*d))}
     if(rho>=3n*z)throw Error("no geometric savings");
     points++;
   }
 }
}
const c=(k,s)=>{if(k<0)return 0n;let a=1n;for(let i=1;i<s;i++)a=a*BigInt(k+i)/BigInt(i);return k%2?-a:a;};
const determinant=a=>a.length===0?1n:a[0].reduce((s,x,j)=>s+(j%2?-x:x)*determinant(a.slice(1).map(row=>row.filter((_,i)=>i!==j))),0n);
const stamps=[[6,3,1,4,-400],[6,3,1,5,160],[6,3,0,3,125],[6,3,0,5,10],[5,3,0,2,9],[5,3,0,3,80],[5,3,0,4,-16],[5,3,0,5,10],[5,2,0,1,9],[5,2,0,2,-104],[5,2,0,3,16],[5,2,0,4,-8]];
for(const [a,b,d,r,ans] of stamps){
 const row=(u,k)=>[...Array.from({length:b+1},(_,j)=>u?BigInt(j===k):c(k-j,2)),...Array.from({length:d+1},(_,j)=>u?2n*c(k-j,2):c(k-j,4))];
 const M=[...Array.from({length:r},(_,k)=>row(true,k)),...Array.from({length:b+d+2-r},(_,k)=>row(false,a+1+k))];
 if(determinant(M)!==BigInt(ans))throw Error("jet determinant");
}
console.log({points,smallestMargin:min,jetMaps:stamps.length});
