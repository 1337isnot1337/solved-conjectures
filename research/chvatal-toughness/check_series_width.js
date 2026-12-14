const assert=(ok,x)=>{if(!ok)throw Error(JSON.stringify(x));};
const ar=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
const pc=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
let shapes=0;
for(let d=5;d<=16;d++)for(let v=1;v<=2*d-6;v++)for(let k0=1;k0<=v;k0++)
for(let s=2;s<=2*d-v-k0-3;s++)for(let r=1;r<=s;r++)for(let a=0;a<=s-r;a++){
 const h=s-a-r,u=v-k0;
 for(let beta=0;beta<=h;beta++)for(let j=0;j<=h-beta;j++){
  const H=s+u-beta-1;
  const gk=Math.max(0,Math.floor((H-1)/2));
  const gh=Math.max(0,Math.floor((H+j-1)/2));
  const BK=a-r+1-gk;
  const last=Number(h>=1);
  const JdegreeUpper=2*d-2*k0-BK+3*j-last;
  const tH=Math.floor((JdegreeUpper-1+gh-a-r-j)/2);
  const tO=2*(d-v-BK)-3-s+a+r+u;
  let t=Math.min(tH,tO);
  if(H===0)t=Math.min(t,2*d-6);
  assert(17*t<=64*d-192,{d,v,k0,s,r,a,h,beta,j,H,gk,gh,tH,tO,t});
  shapes++;
 }
}
let graphs=0, bridgePairs=0, patterns=0, active=0, cyclePairs=0, safeCutReturns=0, tripleChecks=0;
let rng=17263282;
const next=()=>{rng=(1664525*rng+1013904223)>>>0;return rng>>>12;};
function connected(n,E,D=0, S=(1<<n)-1){
 if(!S)return true;
 let C=S&-S;
 for(let t=0;t<n;t++)for(let i=0;i<E.length;i++)if(!(D>>i&1)){
  const [a,b]=E[i],ab=(1<<a)|(1<<b);if((S&ab)===ab&&(C&ab))C|=ab;
 }
 return C===S;
}
for(let n=3;n<=6;n++){
 const all=ar(0,n).flatMap(a=>ar(a+1,n).map(b=>[a,b]));
 for(let S=0;S<1<<all.length;S++){
  const E=all.filter((_,i)=>S>>i&1),deg=Array(n).fill(0);
  for(const [a,b] of E){deg[a]++;deg[b]++;}
  if(deg.some(d=>d<2||d%2)||!connected(n,E))continue;
  graphs++;
  const conflicts=E.map((_,f)=>E.map((_,e)=>e!==f&&!connected(n,E,(1<<e)|(1<<f))));
  for(let f=0;f<E.length;f++){
   const counts=Array(n).fill(0);
   for(let e=0;e<E.length;e++)if(conflicts[f][e]){
    const [a,b]=E[e];counts[a]++;counts[b]++;bridgePairs++;}
   for(let v=0;v<n;v++)assert(counts[v]<=(E[f].includes(v)?1:2),{n,E,f,v,counts});
  }
  for(let f=0;f<E.length;f++)for(let g=f+1;g<E.length;g++)for(let e=g+1;e<E.length;e++){
   const expect=!conflicts[f][g]&&!conflicts[f][e]&&!conflicts[g][e];
   assert(connected(n,E,(1<<f)|(1<<g)|(1<<e))===expect,{n,E,f,g,e,expect});tripleChecks++;
  }
  for(let rep=0;rep<40;rep++){
   const K=1+next()%((1<<n)-2),O=((1<<n)-1)^K;
   const inside=E.map(([a,b],i)=>((O>>a&1)&&(O>>b&1))?i:-1).filter(i=>i>=0);
   if(!inside.length)continue;
   const good=inside.filter(i=>next()%4!==0);
   if(!good.length)continue;
   const goodDeg=Array(n).fill(0), cutDeg=Array(n).fill(0), cross=E.map(([a,b],i)=>((K>>a&1)!==(K>>b&1))?i:-1).filter(i=>i>=0);
   for(const i of good){const [a,b]=E[i];goodDeg[a]++;goodDeg[b]++;}
   for(const i of cross){const [a,b]=E[i];cutDeg[a]++;cutDeg[b]++;}
   const h=Math.ceil(ar(0,n).filter(v=>goodDeg[v]>=3).reduce((d,v)=>d+deg[v],0)/2),
    j=inside.length-good.length,A=goodDeg.filter(v=>v).length,k=pc(K),B=pc(O)-A;
   const G=good.reduce((m,i)=>m|(1<<i),0), same=E.filter((_,i)=>!(G>>i&1));
   const seen=new Set(same.flat());
   const repair=cross.some(f=>good.some(e=>E[e].some(v=>(O>>v&1)&&E[f].includes(v))&&!conflicts[f][e]));
   if(repair)safeCutReturns++;
   else{
    for(let v=0;v<n;v++)if((O>>v&1)&&goodDeg[v]>0&&cutDeg[v]>0)assert(goodDeg[v]===1&&cutDeg[v]===1,{n,E,K,v,goodDeg,cutDeg});
    assert(seen.size<=n-A+2*A-2*good.length+2*h+j-Number(h>0),{n,E,K,seen,A,h,j,good});
    active++;
   }
   for(let f=0;f<E.length;f++)if(!(G>>f&1)&&!inside.includes(f)){
    const [a,b]=E[f];
    let C=1<<a;
    for(let it=0;it<n;it++)for(let x=0;x<E.length;x++)if(x!==f&&!(G>>x&1)){
     const ab=(1<<E[x][0])|(1<<E[x][1]);if(ab&C)C|=ab;
    }
    if(!(C>>b&1))continue;
    for(const e of good){assert(!conflicts[f][e],{E,f,e,K,G});cyclePairs++;}
   }
   patterns++;
  }
 }
}
console.log(JSON.stringify({shapes,graphs,bridgePairs,patterns,active,cyclePairs,safeCutReturns,tripleChecks}));

let sharperShapes=0;
for(let d=5;d<=16;d++)for(let v=1;v<=2*d-6;v++)for(let k0=1;k0<=v;k0++)
for(let s=2;s<=2*d-v-k0-3;s++)for(let r=1;r<=s;r++)for(let a=0;a<=s-r;a++){
 const h=s-a-r,u=v-k0;
 for(let beta=0;beta<=h;beta++)for(let j=0;j<=h-beta;j++){
  const H=s+u-beta-1;
  const g=Math.max(0,Math.floor((H-1)/2));
  const kMinWithoutT=a-r+1-g;
  const oMax=d-v-kMinWithoutT;
  const tO=2*oMax-3-(s-a-r-u);
  const tH=Math.floor((2*d-2*k0-kMinWithoutT+2*j-Number(h>=1)-1+g+4*j/3-a-r-j)/2+1e-9);
  let t=Math.min(tH,tO);
  if(H===0)t=Math.min(t,2*d-6);
  assert(25*t<=92*d-276,{d,v,k0,s,r,a,h,beta,j,H,g,tH,tO,t});
  sharperShapes++;
 }
}
let rankPatterns=0;
function rankGraph(n,E){
 const p=ar(0,n);function root(x){while(p[x]!==x)x=p[x];return x;}
 for(const [x,y] of E)p[root(x)]=root(y);
 return n-new Set(p.map((_,i)=>root(i))).size;
}
for(let n=3;n<=6;n++)for(let w=0;w<2048;w++){
 const all=ar(0,n).flatMap(a=>ar(a+1,n).map(b=>[a,b]));
 const M=next(),K=1+next()%((1<<n)-2),inc=[],bad=[],deg=Array(n).fill(0),B2=new Set;
 for(let i=0;i<all.length;i++)if(M>>i&1){const [a,b]=all[i];
  if((K>>a&1)||(K>>b&1))inc.push([a,b]);else{bad.push([a,b]);deg[a]++;deg[b]++;}
 }
 const touches=new Set(inc.flat());
 for(let a=0;a<n;a++)if(deg[a]>=2&&!touches.has(a))B2.add(a);
 const rank0=rankGraph(n,inc),rank1=rankGraph(n,[...inc,...bad]);
 assert(rank1-rank0>=2*B2.size/3,{n,inc,bad,B2:[...B2],rank0,rank1});
 rankPatterns++;
}
console.log(JSON.stringify({sharperShapes,rankPatterns}));
