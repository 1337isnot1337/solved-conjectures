// Reproduce the finite relaxed-model checks in high-power-projection.md.
// Run with node high-power-projection-check.mjs. This is not an equality search.
function high(a,m,X,ends=false){
 const blocks=[];let tested=0;
 const inv=(u,v)=>{for(let i=1;i<v;i++)if((i*u)%v===1)return i;throw Error("unit")};
 for(let p=2;p<=m;p++){
  let prime=true;for(let j=2;j*j<=p;j++)if(p%j===0){prime=false;break}if(!prime)continue;
  let h=p,H=p;while(h<=X)h*=p;while(H*p<=m)H*=p;if(h>H)continue;
  const q=p*H/h,ns=[],cs=[];
  for(let n=Math.ceil(a/h)*h;n<=m;n+=h){let u=n,k=H;while(u%p===0){u/=p;k/=p}ns.push(n);cs.push(k*inv(u%q,q)%q)}
  if(!ns.length)continue;
  if(ns.length>20)throw Error('prototype uses small bit masks');
  const vals=[];
  function f(j,z,s){if(j===ns.length){tested++;if(z===0&&(!ends||ns.every((n,i)=>n!==a&&n!==m||((s>>i)&1))))vals.push(s);return}f(j+1,z,s);f(j+1,(z+cs[j])%q,s|(1<<j))}
  f(0,0,0);blocks.push({p,h,H,q,ns,vals})
 }
 if(blocks.some(b=>!b.vals.length))return {invalid:true,tested};
 const forced=new Set();for(const {ns,vals} of blocks)ns.forEach((n,j)=>{if(!vals.some(v=>v&(1<<j)))forced.add(n)});
 const simple=[...forced].filter(n=>forced.has(n+1));
 // Exact CSP. Single-assignment blocks first, then shortest remaining tables.
 blocks.sort((a,b)=>a.vals.length-b.vals.length);
 const gone=new Set();let nodes=0;
 function dfs(i){
  nodes++;if(i===blocks.length)return true;
  const {ns,vals}=blocks[i];
  for(const v of vals){const omit=ns.filter((n,j)=>!(v&(1<<j)));
   if(omit.some(n=>gone.has(n-1)||gone.has(n+1)))continue;
   omit.forEach(n=>gone.add(n));if(dfs(i+1))return true;
   omit.forEach(n=>gone.delete(n))
  }
  return false
 }
 return {simple,feas:!simple.length&&dfs(0),nodes,blocks,tested};
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
let matched=0,leaves=0;
for(let M=2;M<=23;M++)for(let a=Math.max(2,M-12);a<=M;a++)for(const ends of [false,true]){
 const X=Math.sqrt(M),r=high(a,M,X,ends);
 const primes=[];for(let p=2;p<=M;p++)if(!primes.some(q=>p%q===0))primes.push(p);
 let feasible=false;
 for(let mask=0;mask<(1<<(M-a+1));mask++){
  const bit=n=>(mask>>(n-a))&1;
  if(ends&&(!bit(a)||!bit(M)))continue;
  if(Array.from({length:M-a},(_,j)=>a+j).some(n=>!bit(n)&&!bit(n+1)))continue;
  leaves++;
  let v=0n,d=1n;
  for(let n=a;n<=M;n++)if(bit(n)){const N=BigInt(n);v=v*N+d;d*=N;const g=gcd(v,d);v/=g;d/=g}
  if(primes.every(p=>{let h=p;while(h<=X)h*=p;return d%BigInt(h)!==0n})){feasible=true;break}
 }
 if(feasible!==Boolean(r.feas))throw Error(`mismatch ${a},${M},${ends}`);
 matched++;
}
if(matched!==416||leaves!==25520)throw Error("unexpected brute-force counts");
console.log({matched,leaves});
for(const endpoints of [false,true]){
 const types={endpoint:0,pair:0,possible:0,cross:0};
 const record=r=>++types[r.invalid?"endpoint":r.simple.length?"pair":r.feas?"possible":"cross"];
 if(!endpoints){
  for(let m=3;m<=200;m++)for(let a=2;a<=m;a++)record(high(a,m,Math.sqrt(m)));
 }else{
  for(let m=12;m<=1200;m++)for(let k=0;k<8;k++){
   const a=Math.max(2,Math.floor(m*(.36+.079*k))),X=Math.max(Math.sqrt(m),m/(3+(m%7)));
   record(high(a,m,X,true));
  }
 }
 const expected=endpoints?[6073,3431,8,0]:[0,19646,253,0];
 if(Object.values(types).some((v,i)=>v!==expected[i]))throw Error(JSON.stringify(types));
 console.log({endpoints,...types});
}