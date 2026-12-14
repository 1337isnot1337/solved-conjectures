const assert=(x,c)=>{if(!x)throw Error(JSON.stringify(c));};
let regimes=0;
for(let d=3;d<=16;d++)for(let v=1;v<=2*d-6;v++)for(let k0=1;k0<=v;k0++)
for(let s=2;s<=2*d-v-k0-3;s++)for(let r=1;r<=s;r++)for(let a=0;a<=s-r;a++)
for(let beta=0;beta<=s-r-a;beta++){
 const u=v-k0,H=s+u-beta-1;
 assert(H>=0,{d,v,k0,s,r,a,beta,H});
 const g=Math.max(0,Math.floor((H-1)/2));
 const kMinWithoutT=a-r+1-g;
 const oMax=d-v-kMinWithoutT;
 const oEdgesWithoutT=s-a-r-u;
 const maxT=2*oMax-3-oEdgesWithoutT;
 assert(maxT<=8*d-24,{d,v,k0,s,r,a,beta,H,g,oMax,maxT});
 regimes++;
}
const ar=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
const bits=A=>A.reduce((s,v)=>s|(1<<v),0);
const cycle=A=>A.map((v,i)=>[v,A[(i+1)%A.length]]);
function query(G,Z){
 const R=new Set(Z), Q=[...R];
 for(let j=0;j<Q.length;j++)for(const y of G[Q[j]])if(!R.has(y)){R.add(y);Q.push(y);}
 return R;
}
let fixtures=0, cuts=0, counts=0, releasedPairs=0;
for(let t=4;t<=6;t++)for(let ext of [1,3,4])for(let missing=0;missing<=1;missing++){
 const k=t-2,o=t+missing,n=k+o+ext;
 if(k<3||n>18)continue;
 const K=ar(0,k),O=ar(k,k+o),Z=ar(k+o,n),KP=bits(K),OP=bits(O),ZP=bits(Z),all=(1<<n)-1,L=2*t;
 const slots=[],P=new Set(),out=[],host=[];
 const add=(x,y,s,m=1)=>{slots.push({x,y,s,m});return slots.length-1};
 for(const [x,y] of cycle(K)){const i=add(x,y,OP|(1<<x)|(1<<y));P.add(i);host.push(i);}
 for(let idx=0;idx<o;idx++){
  const x=O[idx],y=O[(idx+1)%o],i=add(x,y,OP|(idx<missing?0:ZP));
  P.add(i);host.push(i);if(idx>=missing)out.push(i);
 }
 for(const [x,y] of [[K[0],O[0]],[O[0],K[1]],[K[1],O[1]],[O[1],K[0]]]){
  const i=add(x,y,OP|(1<<x)|(1<<y));P.add(i);host.push(i);
 }
 if(ext>1)cycle(Z).forEach(([x,y],i)=>{const f=add(x,y,ZP|KP);if(i<ext-1)P.add(f);});
 for(const x of K)add(x,x,KP,L);
 for(const x of O)add(x,x,OP,L);
 for(const x of Z)add(x,x,ZP|KP,L);
 const p=Array(n).fill(0);for(const {x,y,m} of slots){p[x]+=m/2;p[y]+=m/2;}
 for(let I=1;I<all;I++){
  let demand=0,N=0;
  for(let v=0;v<n;v++)if(I>>v&1)demand+=p[v];
  for(const {s,m} of slots)if(s&I)N+=m;
  assert(N-demand>=t,{t,ext,missing,I,N,demand});cuts++;
 }
 function graph(P,reverse=false){
  const G=Array.from({length:n},()=>[]);
  for(let i=0;i<slots.length;i++){
   if(P.has(i))continue;const {x,y,s}=slots[i];
   for(const v of new Set([x,y]))for(let w=0;w<n;w++)if(w!==v&&(s>>w&1))G[reverse?w:v].push(reverse?v:w);
  }return G;
 }
 const RG=graph(P,true), W=query(RG,Z),visW=bits([...W]);
 assert(W.size===ext&&Z.every(v=>W.has(v)),{t,ext,missing,W:[...W]});
 const A=new Set(),dP=S=>Array.from(P,i=>slots[i]).reduce((d,{x,y})=>d+Number(S.has(x))+Number(S.has(y)),0);
 const see=S=>Array.from(P,i=>slots[i]).filter(a=>a.s&S).length;
 for(const i of host){const {x,y,s}=slots[i];if((s&visW)&&(OP>>x&1)&&(OP>>y&1)){A.add(x);A.add(y);}}
 const u=ext-1,beta=Math.ceil(dP(W)/2);
 assert(see(visW)>=t+beta&&dP(A)/2>=t-u+beta+1,{t,ext,missing,A:[...A],u,beta});
 const WA=query(RG,[...A]);
 assert(see(bits([...WA]))>=t+dP(A)/2,{t,ext,missing,WA:[...WA]});counts++;
 const f=host.find(i=>{const {x,y,s}=slots[i];return (KP>>x&1)&&(KP>>y&1)&&(s&bits([...WA]));});
 const e=out[0];assert(f!==undefined&&f!==e,{t,ext,missing,f,e});
 const R=new Set(P);R.delete(f);R.delete(e);
 const Q=Array.from({length:k+o},()=>[]);
 for(const i of host)if(R.has(i)){const {x,y}=slots[i];Q[x].push(y);Q[y].push(x);}
 const G=graph(R);
 assert(query(Q,[K[0]]).size===k+o&&query(G,[K[0]]).has(Z[0])&&query(G,[Z[0]]).has(K[0]),{t,ext,missing,f,e});
 fixtures++;releasedPairs++;
}
console.log(JSON.stringify({regimes,fixtures,cuts,counts,releasedPairs}));
