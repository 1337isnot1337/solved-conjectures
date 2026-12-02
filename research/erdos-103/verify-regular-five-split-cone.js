// Exact split cone verification for regular five-matching dipoles.
// Z[phi], phi=(1+sqrt(5))/2. No numeric tolerance is used.
const Z=[0n,0n], O=[1n,0n], P=[0n,1n];
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-a,-b];
const mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d];
const scale=([a,b],k)=>[BigInt(k)*a,BigInt(k)*b];
function sign([a,b]){
 const u=2n*a+b;
 if(b===0n)return u>0n?1:u<0n?-1:0;
 if(u===0n||(u>0n)===(b>0n))return b>0n?1:-1;
 return u*u>5n*b*b ? (u>0n?1:-1):(b>0n?1:-1);
}
const sines=[Z,O,P,P,O,Z,neg(O),neg(P),neg(P),neg(O)];
const cos2=[scale(O,2),P,add(P,neg(O)),add(O,neg(P)),neg(P),scale(O,-2),neg(P),add(O,neg(P)),add(P,neg(O)),P];
const inds=[0,1,2,3,4], rows=[0,1,2,3], rest=[2,3,4], atoms=[];
for(let k=2;k<=5;k++)for(let t=0;t<5;t++){
 const s=inds.map(()=>0);
 for(let j=t;j<t+k;j++)s[j%5]=j<5?1:-1;
 const b=rows.map(i=>inds.reduce((a,j)=>add(a,scale(sines[(j-i+10)%10],s[i]*s[j])),Z));
 const C=rest.map(i=>rest.map(j=>{
  const off=scale(O,-2*s[i]*s[j]);
  if(i!==j)return off;
  return inds.reduce((a,l)=>add(a,scale(cos2[(l-i+10)%10],s[i]*s[l])),off);
 }));
 atoms.push({s,b,C});
}
function* combinations(n,k,p=[],j=0){
 if(k===0){yield p;return;}
 for(let i=j;i<=n-k;i++)yield* combinations(n,k-1,[...p,i],i+1);
}
function det(A){
 if(A.length===0)return O;
 if(A.length===1)return A[0][0];
 let d=Z;
 for(let j=0;j<A.length;j++)if(sign(A[0][j])){
  const term=mul(A[0][j],det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))));
  d=add(d,j%2?neg(term):term);
 }
 return d;
}
const counts=[0,0,0,0,0,0], zeroMinors=[0,0,0,0];
for(let k=1;k<=5;k++)for(const subset of combinations(atoms.length,k)){
 const M=rows.map(i=>subset.map(j=>atoms[j].b[i]));
 let v;
 for(const J of combinations(4,k-1)){
  const N=J.map(j=>M[j]);
  const u=subset.map((_,i)=>{
   const d=det(N.map(row=>row.filter((_,j)=>j!==i)));
   return i%2?neg(d):d;
  });
  if(u.some(x=>sign(x))){v=u;break;}
 }
 if(!v||!sign(v[0])||!v.every(x=>sign(x)===sign(v[0])))continue;
 if(M.some(r=>sign(r.reduce((a,x,j)=>add(a,mul(x,v[j])),Z))))continue;
 if(sign(v[0])<0)v=v.map(neg);
 const Q=rest.map((_,i)=>rest.map((_,j)=>subset.reduce((a,l,k)=>add(a,mul(v[k],atoms[l].C[i][j])),Z)));
 counts[k]++;
 for(let m=1;m<=3;m++)for(const I of combinations(3,m)){
  const d=det(I.map(i=>I.map(j=>Q[i][j]))), sig=sign(d);
  if(sig<0)throw Error("Negative minor: "+subset+" "+I);
  if(sig===0)zeroMinors[m]++;
 }
}
console.log(JSON.stringify({counts,zeroMinors,total:counts.reduce((a,b)=>a+b,0)}));
