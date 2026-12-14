'use strict';
const assert=require('node:assert/strict');
for(let c=2;c<=100000;c++)assert(Math.ceil(3*c/2)+1<=2*c);
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
for(const star of [false,true]){
 const s=star?11:9,n=s+5+(star?4:3),all=(1<<n)-1,adj=Array(n).fill(0);
 function add(u,v){adj[u]|=1<<v;adj[v]|=1<<u;}
 for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)add(i,j);
 for(let i=0;i<5;i++)add(s+i,s+(i+1)%5);
 const center=s+5;
 for(let j=1;j<=(star?3:2);j++)add(center,center+j);
 for(let i=0;i<4;i++)for(let j=s;j<s+5;j++)add(i,j);
 for(let i=4;i<s;i++)for(let j=center;j<n;j++)add(i,j);
 let cuts=0;
 for(let D=0;D<=all;D++){
  let rem=all^D,c=0;
  while(rem){
   c++;let Q=rem&-rem;rem^=Q;
   while(Q){const b=Q&-Q;Q^=b;const add=adj[Math.log2(b)]&rem;rem^=add;Q|=add;}
  }
  if(c>=2){assert(pop(D)>=2*c);cuts++;}
 }
 const cyc=[0,...Array.from({length:5},(_,i)=>s+i),1,2,3,4,center+1,center,center+2,5];
 if(star)cyc.push(center+3,6);
 for(let i=(star?7:6);i<s;i++)cyc.push(i);
 assert.equal(cyc.length,n);assert.equal(new Set(cyc).size,n);
 for(let i=0;i<n;i++)assert(adj[cyc[i]]&(1<<cyc[(i+1)%n]));
 const subset=[s,s+1,center,center+1];let count=0;
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(adj[subset[i]]&(1<<subset[j]))count++;
 assert.equal(count,2);
 console.log((star?'C5 and claw':'C5 and 3-vertex path')+': '+cuts+' disconnecting vertex cuts, integral stitched cycle and induced-2K2 witness checked.');
}
