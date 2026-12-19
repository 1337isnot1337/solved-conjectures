// Exact coefficient lattice checks; no asymptotic assumption.
// Run: node check_progression_lattice.js
function assert(x){if(!x)throw new Error("diagnostic failure");}
const abs=x=>x<0n?-x:x;
function eg(a,b){
 let x=1n,y=0n,u=0n,v=1n;
 while(b!==0n){const q=a/b;[a,b]=[b,a-q*b];[x,u]=[u,x-q*u];[y,v]=[v,y-q*v];}
 return a===-1n?[-x,-y]:[x,y];
}
function evalAt(c,x){let y=0n;for(let i=c.length-1;i>=0;i--)y=y*x+c[i];return y;}
function E(c,a,J){const d=c.length-1;return c.reduce((s,y,j)=>s+y*J**BigInt(d-j)*(-a)**BigInt(j),0n);}
function round(n,d){return n<0n?-round(-n,d):(2n*n+d)/(2n*d);}
let state=145;
function next(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
let checks=0, membership=0, large=0;
for(let rep=0;rep<1200;rep++){
 const J=30n,k=2+next(5),d=1+next(8),a=J*BigInt(1+next(10000))+1n;
 const m=Array.from({length:k},(_,i)=>a+J*BigInt(i));
 const M=m.reduce((a,b)=>a*b,1n), S=E(Array.from({length:d+1},(_,i)=>i%2?-1n:1n),a,J);
 const A=a**BigInt(d), [x,y]=eg(J**BigInt(d),(-a)**BigInt(d)), F=new Array(d+1).fill(0n);
 F[0]=M*x;F[d]=M*y;
 assert(E(F,a,J)===M);
 const base=F.slice();
 let numer=0n;
 for(let j=0;j<d;j++){
  numer=base[j]*a**BigInt(j)-J*numer;
  const r=round(numer,a**BigInt(j+1));
  F[j]-=a*r;F[j+1]-=J*r;
 }
 assert(E(F,a,J)===M);
 const R=F.map(abs).reduce((a,b)=>a>b?a:b,0n);
 assert(R*S>=M && 2n*A*R<=2n*M+(a+J)*A);
 if(M>S*a){assert(R>a);large++;}
 for(const c of [F,base,F.map((x,i)=>i===0?x+1n:x),Array.from({length:d+1},()=>BigInt(next(100)-50))]){
  assert(m.every((s,i)=>evalAt(c,BigInt(i))%s===0n)===(E(c,a,J)%M===0n));membership++;
 }
 checks++;
}
const report={checks,membership,large};
if(typeof text==="function")text(report);else console.log(report);
