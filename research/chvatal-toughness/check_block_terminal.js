
const assert=(ok,x)=>{if(!ok)throw Error(JSON.stringify(x));};
const ar=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
const bits=A=>A.reduce((m,x)=>m|1<<x,0);
function graph(n,E,D=new Set){
 const G=Array.from({length:n},()=>[]);
 for(let i=0;i<E.length;i++)if(!D.has(i)){const [a,b]=E[i];G[a].push({x:a,y:b,i});G[b].push({x:b,y:a,i});}
 return G;
}
function reach(G,Z){
 let P=new Set(Z),queue=[...P];for(let i=0;i<queue.length;i++)for(const {y} of G[queue[i]])if(!P.has(y)){P.add(y);queue.push(y);}return P;
}
function pathSafe(n,E,u,v,e=null){
 const D=new Set(e===null?[]:[e]),G=graph(n,E,D);
 function dfs(a,W){
  if(a===v)return reach(graph(n,E,D),[0]).size===n;
  for(const {y,i} of G[a])if(!(W>>y&1)){
   D.add(i);if(dfs(y,W|1<<y))return true;D.delete(i);
  }return false;
 }
 return dfs(u,1<<u);
}
function make(spec){
 const E=[], types=[], ranges=[];let n=1;
 for(let i=0;i<spec.length;i++){
  const m=spec[i].m,a=spec[i].base%n,b=n++;let ids=[];
  ids.push(E.length);E.push([a,b]);
  for(let j=0;j<m;j++){const v=n++;ids.push(E.length,E.length+1);E.push([a,v],[b,v]);}
  ranges.push(ids);types.push(m);
 }return {n,E,types,ranges};
}
let pair=0,dep=0,shape=0,worst=0;
for(const spec of [
 [{m:1,base:0}],[{m:2,base:0}],[{m:3,base:0}],
 [{m:1,base:0},{m:1,base:1}],[{m:1,base:0},{m:3,base:2}],
 [{m:2,base:0},{m:1,base:1},{m:2,base:4}],
 [{m:1,base:0},{m:1,base:1},{m:1,base:2},{m:1,base:3}],
 [{m:5,base:0},{m:1,base:2},{m:1,base:7}]
]){
 const {n,E,types}=make(spec), cap=types.filter(x=>x===1).length;
 for(let u=0;u<n;u++){
  for(let v=u+1;v<n;v++){assert(pathSafe(n,E,u,v),{n,E,u,v});pair++;}
  let no=0;
  for(let e=0;e<E.length;e++){
   const [x,y]=E[e];if(!pathSafe(n,E,u,x,e)&&!pathSafe(n,E,u,y,e))no++;
   dep++;
  }
  assert(no<=cap,{n,E,u,no,cap});worst=Math.max(worst,no);
 }shape++;
}
let instances=0, cuts=0, twoTerm=0, threeTerm=0, safe=0;
for(let t=5;t<=7;t++)for(const type of ['tri','book']){
 let spec;
 if(type==='tri')spec=ar(0,t-1).map((_,i)=>({m:1,base:i%2}));
 else spec=[{m:2*t-3,base:0}];
 const built=make(spec),C=built.n,E=built.E,n=C+2,z=C,w=C+1, full=(1<<n)-1,OR=(1<<z)|(1<<w),CM=(1<<C)-1,L=2*t;
 const groups=type==='tri'?[ar(0,C-t),ar(C-t,C)]:[[0,2],[1,3],ar(4,C)];
 const mask=groups.map(bits), slot=[],d=Array(n).fill(0);
 for(const [a,b] of E){slot.push({a,b,s:CM|OR,m:1});d[a]++;d[b]++;}
 for(let i=0;i<groups.length;i++)for(const v of groups[i])slot.push({a:v,b:v,s:mask[i],m:L});
 slot.push({a:z,b:z,s:(1<<z)|mask[0],m:L},{a:w,b:w,s:(1<<w)|mask[1],m:L});
 const p=Array(n).fill(0);
 for(const {a,b,m} of slot){p[a]+=m/2;p[b]+=m/2;}
 assert(p.every(Number.isInteger)&&n<=2*t+1,{t,type,n,p});
 // Count exact reserve in each concrete slot instance, not just its 2-section.
 for(let I=1;I<full;I++){
  let P=0,N=0;
  for(let i=0;i<n;i++)if(I>>i&1)P+=p[i];
  for(const e of slot)if(e.s&I)N+=e.m;
  assert(N-P>=t,{t,type,I,P,N,groups});cuts++;
 }
 const H=Array.from({length:n},()=>[]);
 slot.slice(E.length).forEach(({a,s})=>{for(let y=0;y<n;y++)if(y!==a&&(s>>y&1))H[a].push({y});});
 for(let i=0;i<groups.length;i++){
  const accept=reach(H,[groups[i][0]]);
  assert(accept.size===groups[i].length&&groups[i].reduce((a,v)=>a+d[v],0)>=2*t,{t,type,i,groups,d,accept:[...accept]});
 }
 for(const ext of [z,w]){
  const forward=[...reach(H,[ext])].filter(x=>x<C), returnable=E.some(([u,v],i)=>forward.some(x=>pathSafe(C,E,x,u,i)||pathSafe(C,E,x,v,i)));
  assert(forward.length>0&&returnable,{t,type,ext,forward,E});safe++;
 }
 if(groups.length===2)twoTerm++;else threeTerm++;
 instances++;
}
console.log(JSON.stringify({pair,dep,shape,worst,instances,cuts,twoTerm,threeTerm,safe}));

let longShapes=0,longPairs=0,longDepartures=0;
for(let m=3;m<=6;m++)for(let l=0;l<=m;l++){
 const E=[[0,1]];let n=2;
 for(let i=0;i<m;i++){
  const a=n++;E.push([0,a]);if(i<l){const b=n++;E.push([a,b],[b,1]);}else E.push([a,1]);
 }
 for(let u=0;u<n;u++){
  let bad=0;
  for(let v=u+1;v<n;v++){assert(pathSafe(n,E,u,v),{m,l,E,u,v});longPairs++;}
  for(let e=0;e<E.length;e++){const [a,b]=E[e];if(!pathSafe(n,E,u,a,e)&&!pathSafe(n,E,u,b,e))bad++;longDepartures++;}
  assert(bad===l,{m,l,E,u,bad});
 }
 longShapes++;
}
console.log(JSON.stringify({longShapes,longPairs,longDepartures}));

let bagEntries=0,bagDepartures=0,bagWorst=0;
for(let k=2;k<=4;k++)for(let same=0;same<=1;same++){
 const n=3*k,E=[],cross=[];
 for(let i=0;i<k;i++){const z=3*i;E.push([z,z+1],[z+1,z+2],[z+2,z]);}
 for(let i=0;i<k-1;i++){
  const x=3*i,y=x+3;
  cross.push(E.length,E.length+1);
  E.push([x,y],[x+(same?0:1),y+1]);
 }
 for(let u=0;u<n;u++){
  let bad=0;
  for(let e=0;e<E.length;e++){
   const [a,b]=E[e],ok=pathSafe(n,E,u,a,e)||pathSafe(n,E,u,b,e);
   if(cross.includes(e))assert(ok,{k,same,E,u,e});
   if(!ok)bad++;
   bagDepartures++;
  }
  assert(bad<=(same?k:1),{k,same,E,u,bad});bagWorst=Math.max(bagWorst,bad);bagEntries++;
 }
}
console.log(JSON.stringify({bagEntries,bagDepartures,bagWorst}));

let fptCases=0,fptTrue=0,fptFalse=0;
for(let seed=0;seed<576;seed++){
 const size=seed%2?3:4,n=size*2, E=[];
 const side=x=>Math.floor(x/size);
 for(let c=0;c<2;c++)for(let i=0;i<size;i++)E.push([c*size+i,c*size+(i+1)%size]);
 const P=[],g=2,cols=[];
 for(let i=0;i<E.length;i++){
  const c=Math.floor(i/size),unprotect=(seed>>c&1)&&i%size===0;
  if(!unprotect)P.push(i);
  cols[i]=(seed>>c&1)?0:1<<c;
 }
 for(let i=0;i<n;i++)E.push([i,i]);
 const A=Array.from({length:n},()=>[]), marked=new Set(P);
 let r=(seed+183)*2654435761>>>0;
 const rnd=()=>{r=(r*1664525+1013904223)>>>0;return r>>>24;};
 E.forEach(([a,b],i)=>{
  let S=(1<<a)|(1<<b);
  for(let x=0;x<n;x++)if(rnd()<((seed%3)*22+14))S|=1<<x;
  if(seed%5===0) S&=((1<<size)-1)<<(side(a)*size);
  for(const u of new Set([a,b]))for(let v=0;v<n;v++)if(u!==v&&(S>>v&1))A[u].push({u,v,i});
 });
 const cross=A.flat().filter(({u,v})=>side(u)!==side(v));
 function brute(){
  for(let D=0;D<1<<P.length;D++){
   const removed=new Set(P.filter((_,i)=>D>>i&1));
   const S=Array.from({length:n},()=>[]);
   for(const i of P)if(!removed.has(i)){const [u,v]=E[i];S[u].push(v);S[v].push(u);}
   function reach(G,st){
    const Q=[st],V=new Set(Q);
    for(let q=0;q<Q.length;q++)for(const y of G[Q[q]])if(!V.has(y)){V.add(y);Q.push(y);}
    return V;
   }
   if(reach(S,0).size!==size||reach(S,size).size!==size)continue;
   const G=A.map(aa=>aa.filter(a=>!marked.has(a.i)||removed.has(a.i)).map(a=>a.v));
   if(cross.some(({u,v,i})=>(!marked.has(i)||removed.has(i))&&reach(G,v).has(u)))return true;
  }
  return false;
 }
 function wedge(w,col){
  let z=0;
  for(let mask=0;mask<1<<g;mask++)if(w>>mask&1)for(let j=0;j<g;j++)if((col>>j&1)&&!(mask>>j&1))z^=1<<(mask|(1<<j));
  return z;
 }
 function compressed(){
  for(const a of cross){
   const rows=Array.from({length:n},()=>Array(1<<g).fill(0)),queue=[];
   const add=(v,w)=>{
    const raw=w;
    for(let i=(1<<g)-1;i>=0;i--)if(w>>i&1){if(rows[v][i])w^=rows[v][i];else{rows[v][i]=w;queue.push([v,raw]);return;}}
   };
   add(a.v,marked.has(a.i)?wedge(1,cols[a.i]):1);
   for(let t=0;t<queue.length;t++){const [v,w]=queue[t];if(v===a.u)return true;
    for(const x of A[v])add(x.v,marked.has(x.i)?wedge(w,cols[x.i]):w);
   }
  }
  return false;
 }
 const b=brute(),c=compressed();
 assert(b===c,{seed,n,A,P,b,c});fptCases++;if(c)fptTrue++;else fptFalse++;
}
console.log(JSON.stringify({fptCases,fptTrue,fptFalse}));
