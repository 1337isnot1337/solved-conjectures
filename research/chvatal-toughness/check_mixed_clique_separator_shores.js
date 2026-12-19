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

function endpointReplay(large,star) {
 const a=large?5:4,b=large?(star?8:6):(star?7:5),s=a+b,
       n=s+5+(star?4:3),K=s+5, neighbors=Array(n).fill(0);
 const range=(j,k)=>Array.from({length:k-j},(_,i)=>j+i);
 function edge(u,v){neighbors[u]|=1<<v;neighbors[v]|=1<<u;}
 for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)edge(i,j);
 for(let i=0;i<5;i++)edge(s+i,s+(i+1)%5);
 for(let i=1;i<=(star?3:2);i++)edge(K,K+i);
 const cores=[range(s,s+5),range(K,n)],ports=[range(0,a),range(a,s)];
 const base=[[cores[0]],star?[[K+1,K,K+2],[K+3]]:[[K+1,K,K+2]]];
 for(let i=0;i<2;i++){
  const Q=cores[i],V=ports[i];
  for(const v of V)for(const w of Q)edge(v,w);
  const full=Q.reduce((m,v)=>m|(1<<v),0);
  for(let D=full;;D=(D-1)&full){
   let rem=full^D,c=0;
   while(rem){
    c++;let todo=rem&-rem;rem^=todo;
    while(todo){const f=todo&-todo;todo^=f;const u=neighbors[Math.log2(f)]&rem;rem^=u;todo|=u;}
   }
   if(c)assert(4*(V.length+pop(D))>=(large?9:8)*(c+1));
   if(!D)break;
  }
 }
 let checked=0;
 for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){
  const shore=v=>v<s?-1:v<K?0:1;
  if(!large&&!(shore(x)>=0&&shore(y)>=0&&shore(x)!==shore(y)))continue;
  let first=x<s?[x]:null,last=y<s?[y]:null;
  const middle=[], used=new Set([...(first||[]),...(last||[])]);
  for(let i=0;i<2;i++){
   const V=ports[i].filter(v=>!used.has(v));
   const pieces=[];
   for(const P of base[i]){
    const ix=P.indexOf(x),iy=P.indexOf(y), cuts=[];
    if(ix>=0&&iy>=0){cuts.push(Math.min(ix,iy)+1,Math.max(ix,iy));}
    else {
     const p=Math.max(ix,iy);
     if(p>0&&p<P.length-1)cuts.push(p+1);
    }
    let k=0;
    for(const j of [...new Set([...cuts,P.length])]){pieces.push(P.slice(k,j));k=j;}
   }
   function chain(P,mark){
    const result=[];
    if(mark===undefined){assert(V.length);result.push(V.shift());}
    else {
      const j=P.findIndex(L=>L.includes(mark));assert(j>=0);
      const L=P.splice(j,1)[0];if(L[0]!==mark)L.reverse();assert.equal(L[0],mark);
      P.unshift(L);
    }
    for(const L of P){assert(V.length);result.push(...L,V.shift());}
    for(const v of result)if(v<s){assert(!used.has(v));used.add(v);}
    return result;
   }
   const a0=shore(x)===i,a1=shore(y)===i;
   if(a0&&a1){
    const j=pieces.findIndex(L=>L.includes(y));
    const P=pieces.splice(j,1);
    first=chain(pieces,x);last=chain(P,y);
   } else if(a0) first=chain(pieces,x);
   else if(a1) last=chain(pieces,y);
   else middle.push(...chain(pieces));
  }
  assert(first&&last);
  const P=[...first,...middle,...range(0,s).filter(v=>!used.has(v)),...last.reverse()];
  assert.equal(P[0],x);assert.equal(P[P.length-1],y);
  assert.equal(P.length,n);assert.equal(new Set(P).size,n);
  for(let j=1;j<n;j++)assert(neighbors[P[j-1]]&(1<<P[j]));
  checked++;
 }
 return checked;
}
let endpoints=0,strong=0;
for(const star of [false,true]){endpoints+=endpointReplay(false,star);strong+=endpointReplay(true,star);}
console.log('Marked endpoint stitching: '+endpoints+' distinct-shore paths at toughness two; '+strong+' arbitrary endpoint paths in the 9/4-tough examples.');
