// Exact diagnostics of Taylor pivots, residue factors, and run packing.
// Run: node check_subpower_barrier.js
function assert(x){if(!x)throw new Error("diagnostic failure");}
function bin(a,k){let b=1n; a=BigInt(a); for(let i=1;i<=k;i++)b=b*(a-BigInt(i-1))/BigInt(i);return b;}
function det(a){
 a=a.map(row=>row.slice());const n=a.length;let sign=1n,old=1n;
 for(let i=0;i<n-1;i++){
  if(a[i][i]===0n){let j=i+1;while(j<n&&a[j][i]===0n)j++;if(j===n)return 0n;[a[i],a[j]]=[a[j],a[i]];sign=-sign;}
  const p=a[i][i];
  for(let j=i+1;j<n;j++){for(let k=i+1;k<n;k++){const x=p*a[j][k]-a[j][i]*a[i][k];assert(x%old===0n);a[j][k]=x/old;}a[j][i]=0n;}
  old=p;
 }
 return sign*a[n-1][n-1];
}
let state=145;
function next(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
const pair=(k)=>k*(k-1)/2;
let minorChecks=0, modularChecks=0, nonzero=0, packing=0;
for(let l=0;l<1000;l++){
 const m=2+next(9), map=new Map();
 while(map.size<m){const i=next(13),j=next(7);map.set(i+","+j,[i,j]);}
 const mons=[...map.values()], slope=new Map(), qCounts=new Map();
 for(const [i,j] of mons){const s=i-2*j;slope.set(s,(slope.get(s)||0)+1);qCounts.set(j,(qCounts.get(j)||0)+1);}
 const A_d=[...qCounts.values()].reduce((a,b)=>a+pair(b),0), rows=[];
 let A=0,B=0;
 for(let r=0;r<Math.max(...slope.values());r++){
  const q=[...slope.values()].filter(x=>x>r).length;
  A+=pair(q);B+=r*q;for(let a=0;a<q;a++)rows.push([a,r]);
 }
 assert(rows.length===m&&A_d<=A);
 assert(det(rows.map(([a,r])=>mons.map(([i,j])=>bin(i-2*j,a)*bin(j,r))))!==0n);
 const pn=5+next(40), pb=pn*(100-2*pn), h=1+next(pb), t=next(h+1), ld=next(h-t+1), le=h-t-ld;
 const C=mons.reduce((a,[i,j])=>a+100*(pn*i+(100-2*pn)*j),0), W=t*A+(10000-h)*B;
 assert(C-W>=(pb-t)*A+h*B && C-W>=ld*A_d+le*B);
 minorChecks++;
 const Md=BigInt(2+next(4)), Me=7n, n=BigInt(1000+next(1000)), e0=BigInt(next(7)), block=BigInt(1+next(5));
 const points=[];
 while(points.length<m){
  const d=block+Md*BigInt(1+next(80));
  if(d%Me===0n||points.some(([u])=>u===d))continue;
  let q=0n;while((d*d*q-n-e0)%Me!==0n)q++;q+=Me*BigInt(1+next(100));
  points.push([d,q]);
 }
 const z=det(points.map(([d,q])=>mons.map(([i,j])=>d**BigInt(i)*q**BigInt(j))));
 const divisor=Md**BigInt(A_d)*Me**BigInt(B);
 assert(z%divisor===0n);modularChecks++;if(z!==0n)nonzero++;
}
for(let rep=0;rep<1200;rep++){
 const k=2+next(15),n=2*k+2+next(100),del=new Set();
 for(let i=0;i<n;i++)if(next(9)===0)del.add(i);
 let ok=0;
 for(let i=0;i+k<=n;i++){let good=true;for(let j=0;j<k;j++)if(del.has(i+j))good=false;if(good)ok++;}
 assert(ok>=n-k+1-k*del.size);
 packing++;
}
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){let b=m,x=1n,y=0n;while(b!==0n){const q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}assert(a===1n);return mod(x,m);}
const primes=[5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n];
let phaseChecks=0;
for(let j=0;j<400;j++){
 const k=2+next(6), P=primes.slice();
 for(let i=P.length-1;i>0;i--){const t=next(i+1);[P[i],P[t]]=[P[t],P[i]];}
 const pp=P.slice(0,k).map(p=>p*p), Q=pp.reduce((a,b)=>a*b,1n), L=36n, r=BigInt(1+next(30));
 const R=L*Q;
 let h=inv(Q,L)*Q;
 for(let i=0;i<pp.length;i++){const d=Q/pp[i];h-=r*BigInt(i)*inv(mod(d,pp[i]),pp[i])*L*d;}
 h=mod(h,R);
 assert(h%L===1n);
 for(let i=0;i<pp.length;i++)assert(mod(h+BigInt(i)*r*L,pp[i])===0n);
 phaseChecks++;
}
const report={minorChecks,modularChecks,nonzero,packing,phaseChecks};
if(typeof text==="function")text(report);else console.log(report);
