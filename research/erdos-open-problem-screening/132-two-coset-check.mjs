// Erdős #132: exact arithmetic for the two-coset distance budget.
import assert from 'node:assert/strict';
const add=([u,v],[x,y])=>[u+x,v+y];
const neg=([u,v])=>[-u,-v];
const scale=([u,v],q)=>[u*q,v*q];
const mul=([u,v],[x,y])=>[u*x-3n*v*y,u*y+v*x];
const norm=([u,v])=>u*u+3n*v*v;
const cmp=(a,b)=>a<b?-1:a>b?1:0;
const grid=L=>Array.from({length:(2*L+1)**2},(_,i)=>
 [BigInt(Math.floor(i/(2*L+1))-L),BigInt(i%(2*L+1)-L)]);
let state=1414213562;
function next(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state;}
let cases=0,pairs=0,classes=0,twoDisplacements=0,rational=0,rank2=0;
for(let L=1;L<=5;L++)for(let sample=0;sample<30;sample++){
 const s=BigInt(sample%5+1), D=s*s+3n, U=[s*s-3n,2n*s];
 assert.equal(norm(U),D*D);
 const H=BigInt(sample%7-3), J=BigInt(1+sample%4);
 const independent=sample%3===0&&H!==0n;
 const A=grid(L).filter((_,i)=>i===0||next()%5<3).map(x=>scale(x,D));
 const B=grid(L).filter((_,i)=>i===0||next()%7<4).map(y=>neg(mul(U,y)));
 const g=([u,v])=>H*u+3n*J*v;
 const order=(x,y)=>cmp(g(x),g(y))||cmp(x[0],y[0])||cmp(x[1],y[1]);
 A.sort(order);B.sort(order);
 const chain=[...A.map(x=>add(x,B[0])),...B.slice(1).map(y=>add(A.at(-1),y))];
 assert.equal(new Set(chain.map(String)).size,A.length+B.length-1);
 const maxrow=points=>{let counts=new Map();for(const x of points){let z=g(x);counts.set(z,1+(counts.get(z)||0));}return Math.max(...counts.values())};
 assert(chain.filter(z=>g(z)===0n).length<=maxrow(A)+maxrow(B)-1);
 const fibres=new Map();
 for(const x of A)for(const y of B){
   const z=add(x,y), r=norm(z)+D*D*(2n*H*H+(independent?15n:6n)*J*J);
   const k=independent?[r,2n*D*H*z[0],6n*D*J*z[1]].join(','):[r,2n*D*g(z)].join(',');
   if(!fibres.has(k))fibres.set(k,{c:0,d:new Set()});
   const f=fibres.get(k);f.c++;f.d.add(z.join(','));pairs++;
 }
 let h=0;
 for(const [key,f] of fibres){
   assert(f.d.size<=(independent?1:2));
   assert(f.c<=f.d.size*Math.min(A.length,B.length));
   if(f.d.size===2)twoDisplacements++;
   if(key.split(',').slice(1).every(s=>s==='0'))rational++;else h++;
 }
 if(independent){rank2++;assert(h>=A.length+B.length-2);}
 else assert(2*h>=A.length+B.length-maxrow(A)-maxrow(B));
 cases++;classes+=fibres.size;
}
let budgetChecks=0;
for(let N=5;N<=120;N++)for(let m=1;m<N;m++)for(let n=1;n<=m&&m+n<=N;n++){
 const M=m+n, k=N-M, P=m*n+k*M+k*(k-1)/2;
 assert.equal(P,N*(N-1)/2-m*(m-1)/2-n*(n-1)/2);
 // Complete the square in the limiting (Ruzsa) normalized gap.
 const lhs=4*N*(M+n)-8*m*n-4*(N*N-M*M);
 const rhs=2*M*M+6*M*N-(9*N*N)/2+8*(n-M/2+N/4)**2;
 assert.equal(lhs,rhs);budgetChecks++;
}
assert(twoDisplacements>0&&rank2>0&&rational>0);
console.log({cases,pairs,classes,twoDisplacements,rational,rank2,budgetChecks});
