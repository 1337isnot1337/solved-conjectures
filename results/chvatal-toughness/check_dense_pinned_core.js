const assert=(a,b)=>{if(!a)throw Error(JSON.stringify(b));};
const ar=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
let forestLists=0, closures=0;
for(let L=1;L<=4;L++)for(let Z=0;Z<7**(L+1);Z++){
 let n=Z;const A=ar(0,L+1).map(()=>{const x=n%7+1;n=Math.floor(n/7);return x});
 const ends=A[0]&A[L];if(!ends)continue;
 for(let I=1;I<8;I++){
  const vis=A.filter(x=>x&I).length, after=Number(Boolean(ends&I));
  const discrepancy=Number(Boolean(A[0]&I)&&Boolean(A[L]&I)&&!after);
  assert(vis-after<=L+discrepancy,{L,A,I,vis,after,discrepancy});forestLists++;
 }
}
const e=ar(0,6).flatMap(v=>ar(v+1,6).map(w=>[v,w])), F=[[[0,1],[1,2]],[[0,1],[2,3]]];
for(let S=0;S<1<<e.length;S++){
 const G=Array(6).fill(0),D=Array(6).fill(0);
 e.forEach(([v,w],i)=>{if(S>>i&1){G[v]|=1<<w;G[w]|=1<<v;D[v]++;D[w]++;}});
 if(e.some(([v,w],i)=>!(S>>i&1)&&D[v]+D[w]<8))continue;
 for(const L of F){
  let H=[...G];for(const [v,w] of L){H[v]|=1<<w;H[w]|=1<<v;}
  function dfs(C,M){
   if(C.length===6)return Boolean(H[C[5]]&1)&&L.every(([v,w])=>{let d=Math.abs(C.indexOf(v)-C.indexOf(w));return d===1||d===5});
   const v=C.at(-1);for(let w=1;w<6;w++)if((H[v]>>w&1)&&!(M>>w&1)&&dfs([...C,w],M|(1<<w)))return true;
   return false;
  }
  assert(dfs([0],1),{S,L,D});closures++;
 }
}
const M=13,T=4,n=M+8,x=0,y=12,s=5, full=(1<<n)-1,G=Array(n).fill(0);
const add=(a,b)=>{G[a]|=1<<b;G[b]|=1<<a};
const eligible=v=>(v<=9?1:0)|(v>=3?2:0);
for(let a=0;a<M;a++)for(let b=a+1;b<M;b++)if(a!==x||b!==y)add(a,b);
for(let i=0;i<2;i++)for(let j=0;j<4;j++){
 const u=M+4*i+j;add(u,M+4*i+(j+1)%4);
 for(let a=0;a<M;a++)if(eligible(a)>>i&1)add(a,u);
}
const cnt=z=>{let c=0;for(;z;z&=z-1)c++;return c};
let cuts=0;
for(let X=1;X<full;X++){
 let R=full^X,c=0;
 for(;R;){let U=R&-R;R^=U;c++;
  while(U){const z=U&-U;U^=z;const v=31-Math.clz32(z),nr=G[v]&R;R^=nr;U|=nr;}
 }
 if(c>=2)assert(cnt(X)>=T*c,{X,c,T});
 cuts++;
}
const P=ar(0,M).filter(v=>![x,y,s].includes(v));
function choose(i,A,cross,R){
 if(i===P.length)return A===10&&cross>=2?R:null;
 const v=P[i],l=eligible(v);
 for(let a=0;a<2;a++)for(let b=a;b<2;b++)if((l>>a&1)&&(l>>b&1)){
  const B=A+Number(a===0)+Number(b===0);
  if(B<=10&&2*(i+1)-B<=10){
   const ans=choose(i+1,B,cross+Number(a!==b),[...R,[v,a,b]]);
   if(ans)return ans;
  }
 }
 return null;
}
const R=choose(0,0,0,[]);
assert(R!==null,{P});
const arcs=[...R,[s,0,1],[-1,0,1]],seen=new Set(),walk=[];
function tour(v){for(let i=0;i<arcs.length;i++)if(!seen.has(i)){
 const [p,a,b]=arcs[i];if(v!==a&&v!==b)continue;seen.add(i);
 const w=v===a?b:a;tour(w);walk.push({p,v,w});
}}
tour(0);walk.reverse();
assert(walk.length===12&&walk.every((a,i)=>a.w===walk[(i+1)%walk.length].v),{walk});
const A=[],used=new Set();
for(const {p,v,w} of walk){
 if(p===-1)A.push(...(v===0?[x,y]:[y,x]));else A.push(p);
 if(!used.has(w)){used.add(w);A.push(...ar(M+4*w,M+4*w+4))}
}
assert(new Set(A).size===n&&A.length===n&&A.every((a,i)=>{const b=A[(i+1)%n];return Boolean(G[a]>>b&1)||(a===x&&b===y)||(a===y&&b===x);}),{A,walk});
console.log(JSON.stringify({forestLists,closures,cuts,pinnedPorts:arcs.length,hamiltonPathOrder:A.length}));

let parityCases=0, parityFeasible=0;
for(let seed=0;seed<384;seed++){
 const q=3, p=Array.from({length:q},(_,i)=>(seed>>(i*2))%4),
       A=Array.from({length:3},(_,i)=>((seed*(i*8+1)+i*19)>>i)%7+1);
 let best=Infinity;
 function select(j,D,k){
  if(k>=best)return;
  if(j===A.length){if(D.every((d,i)=>(d&1)===(p[i]&1)))best=k;return;}
  select(j+1,D,k);
  for(let i=0;i<q;i++)for(let l=i+1;l<q;l++)if((A[j]>>i&1)&&(A[j]>>l&1)&&D[i]<p[i]&&D[l]<p[l]){
   D[i]++;D[l]++;select(j+1,D,k+1);D[i]--;D[l]--;
  }
 }
 select(0,Array(q).fill(0),0);
 const V=ar(0,2*A.length).map(v=>({type:0,i:v>>1}));
 for(let i=0;i<q;i++)for(let k=0;k<p[i];k++)V.push({type:1,i});
 const cache=new Map();
 function match(S){
  if(!S)return 0;
  if(cache.has(S))return cache.get(S);
  const bit=S&-S, i=31-Math.clz32(bit), a=V[i];let opt=Infinity;
  for(let j=i+1;j<V.length;j++)if(S>>j&1){
   const b=V[j];
   if(a.type===b.type?a.i===b.i:(A[a.i]>>b.i&1)){
    const cost=match(S^bit^(1<<j))+(a.type===b.type?0:0.5);if(cost<opt)opt=cost;
   }
  }
  cache.set(S,opt);return opt;
 }
 const mm=match((1<<V.length)-1);
 assert(mm===best,{seed,p,A,best,mm});parityCases++;if(best<Infinity)parityFeasible++;
}
console.log(JSON.stringify({parityCases,parityFeasible}));
