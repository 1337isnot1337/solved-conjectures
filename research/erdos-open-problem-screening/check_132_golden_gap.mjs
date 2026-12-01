import assert from 'node:assert/strict';
// #132: exact sanity checks; the structural proof covers arbitrary n.
let valid=0;
for(let mask=0;mask<32768;mask++){
 const n=6, mat=Array.from({length:n},()=>Array(n).fill(0)),deg=Array(n).fill(0);
 let m=0,k=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++,k++)if(mask>>k&1){
  mat[a][b]=mat[b][a]=1;deg[a]++;deg[b]++;m++;
 }
 let bad=false;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  const v=[a,b,c,d],s=v.map(i=>v.reduce((t,j)=>t+mat[i][j],0)).sort();
  // The C4 is a subgraph and is prohibited even if it has diagonals.
  if(['1,1,1,1','1,1,2,2','2,2,2,2','2,2,3,3','3,3,3,3'].includes(s.join()))bad=true;
 }
 if(bad)continue;
 const star=m===0||deg.includes(m);let T=false;
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=b+1;c<n;c++){
  if(!mat[a][b]||!mat[a][c]||!mat[b][c])continue;
  if(deg[a]+1===m&&deg[b]===2&&deg[c]===2)T=true;
 }
 assert(star||T);valid++;
}
for(let q=1n;q<=300n;q++)for(let p=0n;p<=q;p++){
 const raw=q*(2n*q-3n*p)**2n-p*(4n*p-q)*(4n*q-p);
 const fact=4n*(p+q)*(p*p-3n*p*q+q*q);
 assert.equal(raw,fact);
}
// u=2 cos(2 pi/5), u^2=1-u. Work in the basis (1,u).
const mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c-b*d];
assert.deepEqual(mul([3,1],[1,-1]),[2,-1]); // diag^2 * u^2 = side^2.
const pentagon=[0,2,4,1];
for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
 const k=Math.abs(pentagon[a]-pentagon[b]);assert.equal(k===2||k===3,b===a+1);
}
console.log(`checked 32768 graphs (${valid} admissible), polynomial identity, and regular-pentagon equality`);
