'use strict';
const assert=require('node:assert/strict');
let seed=341920781;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
const matrix=n=>Array.from({length:n},()=>Array(n).fill(0));
const change=(w,i,j,x)=>{w[i][j]+=x;w[j][i]+=x;};
function evenCycle(w){
 const n=w.length;
 function walk(s,L,seen){
  const v=L.at(-1);if(L.length>=4&&L.length%2===0&&w[v][s]>0)return L;
  for(let u=s+1;u<n;u++)if(!(seen&(1<<u))&&w[v][u]>0){
    const p=walk(s,[...L,u],seen|1<<u);if(p)return p;
  }
  return null;
 }
 for(let i=0;i<n;i++){const c=walk(i,[i],1<<i);if(c)return c;}
 return null;
}
function trail(edges,n,start){
 const adj=Array.from({length:n},()=>[]),used=new Set(),rev=[];
 function vertex(h){const e=edges[h>>1];return h%2?e.v:e.u;}
 edges.forEach(({u,v},i)=>{adj[u].push(2*i);adj[v].push(2*i+1);});
 const st=[[start,-1]];
 while(st.length){
  const [v,h]=st.at(-1);
  if(!adj[v].length){st.pop();if(h>=0)rev.push(h);continue;}
  const x=adj[v].pop();if(used.has(x>>1))continue;
  used.add(x>>1);st.push([vertex(x^1),x]);
 }
 return rev.reverse();
}
function orient(residual,n){
 const a=residual.slice();
 const deg=Array(n).fill(0);a.forEach(({u,v})=>{deg[u]++;deg[v]++;});
 const odd=deg.map((x,i)=>x%2===1?i:-1).filter(i=>i>=0);
 for(let k=0;k<odd.length;k+=2)a.push({u:odd[k],v:odd[k+1]});
 const seen=new Set(), out=[], inc=deg.map(()=>[]);
 a.forEach(({u,v},i)=>{inc[u].push(2*i);inc[v].push(2*i+1);});
 for(let i=0;i<n;i++){
  const st=[i];
  while(st.length){
    const v=st.at(-1);
    if(!inc[v].length){st.pop();continue;}
    const h=inc[v].pop();if(seen.has(h>>1))continue;
    seen.add(h>>1);const {u,v:w}=a[h>>1];
    if((h>>1)<residual.length)out[h>>1]=h%2;
    st.push(h%2?u:w);
  }
 }
 assert.equal(out.length,residual.length);return out;
}
function mark(res,n,b,R){
 const orientation=orient(res,n),from=n*2,to=from+1,Q=matrix(to+1),arcs=[];
 const out=b.map(()=>0),into=b.map(()=>0);
 b.forEach((_,v)=>{Q[from][v]=R[v];Q[n+v][to]=Math.ceil(b[v]/4);});
 res.forEach(({u,v},i)=>{
  const side=orientation[i],x=side?v:u,y=side?u:v;
  Q[x][n+y]++;out[x]++;into[y]++;
  arcs.push([i,side,x,y]);
 });
 out.forEach((v,i)=>{assert.ok(v>=4*R[i]&&into[i]<=b[i]&&Math.abs(v-into[i])<=1);});
 let f=0;
 for(;;){
  const prev=Q.map(()=>-1),p=[from];prev[from]=from;
  for(let j=0;j<p.length&&prev[to]<0;j++)for(let v=0;v<=to;v++)
   if(prev[v]<0&&Q[p[j]][v]>0){prev[v]=p[j];p.push(v);}
  if(prev[to]<0)break;
  for(let v=to;v!==from;v=prev[v]){Q[prev[v]][v]--;Q[v][prev[v]]++;}
  f++;
 }
 assert.equal(f,R.reduce((s,x)=>s+x,0));
 const ans=b.map(()=>[]);
 for(const [i,side,x,y] of arcs)if(Q[n+y][x]>0){Q[n+y][x]--;ans[x].push(2*i+side);}
 ans.forEach((q,i)=>assert.equal(q.length,R[i]));
 return ans;
}
let cases=0,cancellations=0,marks=0,splices=0,repairs=0,paths=0,closed=0,odd=0,detours=0,multis=0,shorts=0;
for(let trial=0;trial<30;trial++){
 const n=17,d=1+trial%2,p=trial<18?1:2+trial%3,b=Array.from({length:n},()=>16*d+8+(p>1?16*p:0)+rnd(4));
 const V=b.map((m,v)=>Array.from({length:m},(_,i)=>1000*v+i)),part=x=>Math.floor(x/1000);
 const mode=p>1?1+trial%2:trial%3,mainEnds=mode===0?[]:[V[0][0],mode===1?V[n-1][0]:V[0][1]],extraEnds=[];
 for(let i=0;i<p-1;i++){
   const a=(i*3+1)%n, b0=(a+i)%n;
   extraEnds.push([V[a][2+2*i],V[b0][3+2*i]]);
 }
 const ends=[...mainEnds,...extraEnds.flat()];
 const usedPort=[];
 for(let v=0;v<n;v++){
  const pool=V[v].filter(x=>!ends.includes(x));
  let k=Math.floor(b[v]/8)-(trial%2?0:rnd(3));
  while(k-- >0)usedPort.push(pool.splice(rnd(pool.length),1)[0]);
 }
 if(usedPort.length%2)usedPort.pop();
 for(let i=usedPort.length-1;i>0;i--){const j=rnd(i+1);[usedPort[i],usedPort[j]]=[usedPort[j],usedPort[i]];}
 const red=[];for(let i=0;i<usedPort.length;i+=2)red.push({u:part(usedPort[i]),v:part(usedPort[i+1]),ports:[usedPort[i],usedPort[i+1]]});
 const R=b.map(()=>0);red.forEach(({u,v})=>{R[u]++;R[v]++;});
 const back=[];
 for(let v=1;v<n;v++)for(let i=0;i<(mode===1?3:4);i++)back.push({u:v-1,v});
 const other=[],short=[];
 for(const [x,y] of extraEnds){
   const u=part(x),v=part(y);let labels;
   if(u===v)labels=[u,u===n-1?u-1:u+1,u];
   else if(Math.abs(u-v)===1)labels=[u,v,u,v];
   else labels=Array.from({length:Math.abs(u-v)+1},(_,i)=>u+i*Math.sign(v-u));
   const seq=[];
   for(let i=1;i<labels.length;i++){
      seq.push(2*(back.length+other.length));other.push({u:labels[i-1],v:labels[i]});
   }
   short.push({seq,x,y});
 }
 const reserve=[...back,...other],db=b.map(()=>0),eCnt=b.map(()=>0);
 reserve.forEach(({u,v})=>{db[u]++;db[v]++;});ends.forEach(x=>eCnt[part(x)]++);
 const dd=b.map((z,v)=>2*z-R[v]-db[v]-eCnt[v]);
 assert.ok(dd.every((r,v)=>r>=b[v]&&r<=2*b[v]));
 odd+=dd.filter(x=>x%2).length;
 const D=dd.slice(),w=matrix(n);
 assert.ok(dd.reduce((a,v)=>a+v,0)%2===0,JSON.stringify({dd,ends,mode,p,db,n,trial}));
 while(D.some(Boolean)){
  const o=D.map((_,v)=>v).sort((a,b)=>D[b]-D[a]),[v,u]=o;
  assert.ok(D[u]>0,JSON.stringify({D,dd,ends,trial,mode,p,u,v}));D[v]--;D[u]--;change(w,v,u,1);
 }
 let cyc;
 while((cyc=evenCycle(w))){
  const dec=Math.min(...cyc.filter((_,i)=>i%2===0).map((u,i)=>w[u][cyc[i*2+1]]));
  cyc.forEach((u,i)=>change(w,u,cyc[(i+1)%cyc.length],i%2?dec:-dec));cancellations++;
 }
 assert.deepEqual(w.map(row=>row.reduce((a,x)=>a+x,0)),dd);
 const res=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=0;k<w[i][j];k++)res.push({u:i,v:j});
 const marked=mark(res,n,b,R);marks+=red.length*2;
 const offset=reserve.length,redOffset=offset+res.length,edges=[...reserve,...res,...red];
 const all=Array.from({length:2*edges.length},(_,i)=>i),mate=all.map(()=>-1);
 const vertex=h=>h%2?edges[h>>1].v:edges[h>>1].u;
 const isRed=h=>(h>>1)>=redOffset;
 const link=(i,j)=>{mate[i]=j;mate[j]=i;};
 const skeleton=trail(back,n,0);
 assert.equal(skeleton.length,back.length);
 for(let i=1;i<skeleton.length;i++)link(skeleton[i-1]^1,skeleton[i]);
 if(!mode)link(skeleton.at(-1)^1,skeleton[0]);
 const fixedEnd=mode?[skeleton[0],skeleton.at(-1)^1]:[];
 if(mode)assert.deepEqual(fixedEnd.map(vertex),mainEnds.map(part));
 for(const {seq} of short)for(let i=1;i<seq.length;i++)link(seq[i-1]^1,seq[i]);
 for(let v=0;v<n;v++){
  const selected=marked[v].map(h=>2*offset+h), rr=all.filter(h=>vertex(h)===v&&isRed(h));
  assert.equal(rr.length,selected.length);
  for(let i=0;i<rr.length;i++)link(rr[i],selected[i]);
  const spare=all.filter(h=>vertex(h)===v&&(h>>1)>=offset&&(h>>1)<redOffset&&mate[h]<0);
  assert.equal(spare.length%2,0);
  while(spare.length)link(spare.pop(),spare.pop());
 }
 function comps(){
  const g=all.map(()=>-1);let k=0;
  for(const h of all)if(g[h]<0){const stack=[h];g[h]=k;
    while(stack.length){const x=stack.pop();for(const y of [x^1,mate[x]])if(y>=0&&g[y]<0){g[y]=k;stack.push(y);}}
    k++;
  }
  return {g,k};
 }
 let C=comps();
 while(C.k>1+short.length){
  const core=C.g[skeleton[0]], protectedGroups=new Set(short.map(({seq})=>C.g[seq[0]]));
  const a=all.find(h=>C.g[h]!==core&&!protectedGroups.has(C.g[h])&&mate[h]>=0&&!isRed(h)&&!isRed(mate[h]));
  assert.notEqual(a,undefined);
  const c=all.find(h=>C.g[h]===core&&vertex(a)===vertex(h)&&mate[h]>=0&&!isRed(h)&&!isRed(mate[h]));
  assert.notEqual(c,undefined);
  const b0=mate[a],d0=mate[c];link(a,d0);link(b0,c);splices++;
  const next=comps();assert.equal(next.k,C.k-1);C=next;
 }
 const main=[];let h=skeleton[0];
 do{main.push(h);h=mate[h^1];}while(h>=0&&h!==skeleton[0]);
 if(mode)short.push({seq:main,x:mainEnds[0],y:mainEnds[1]});
 else short.push({seq:main});
 const globalEdges=short.flatMap(x=>x.seq);
 assert.equal(globalEdges.length,edges.length);
 assert.equal(new Set(globalEdges.map(h=>h>>1)).size,edges.length);
 const pos=[],lab=[],nb=[],steps=[];
 const markedPaths=[];
 for(const {seq,x,y} of short){
   const open=x!==undefined,offset=pos.length;
   const occ=seq.map((h,i)=>[i?seq[i-1]^1:open?-1:seq.at(-1)^1,h]);
   if(open)occ.push([seq.at(-1)^1,-1]);
   for(const [i,[a,b0]] of occ.entries()){
     pos.push(vertex(a>=0?a:b0));nb.push([]);
     if(open&&i===0){lab.push(x);continue;}
     if(open&&i===occ.length-1){lab.push(y);continue;}
     const z=[a,b0].filter(h=>h>=0&&isRed(h));assert.ok(z.length<=1);
     lab.push(z.length?edges[z[0]>>1].ports[z[0]%2]:-1);
   }
   if(open)markedPaths.push([offset,offset+occ.length-1,x,y]);
   seq.forEach((h,i)=>{
     const a=offset+i,j=offset+(i+1)%occ.length;
     steps.push([h,a,j]);
     if(!isRed(h)){assert.ok(lab[a]<0||lab[j]<0);nb[a].push(j);nb[j].push(a);}
   });
 }
 for(const {seq} of short.slice(0,-1))assert.ok(seq.every(h=>!isRed(h)));
 const support=b.map(()=>new Set());
 for(const {u,v} of [...reserve,...res]){support[u].add(v);support[v].add(u);}
 const remaining=new Set(b.map((_,v)=>v)),order=[];
 while(remaining.size){
   const v=[...remaining].find(v=>[...support[v]].filter(w=>remaining.has(w)).length<=4);
   assert.notEqual(v,undefined);order.push(v);remaining.delete(v);
 }
 order.reverse();
 const pool=V.flat(),bad=new Map(pool.map(x=>[x,new Set()]));
 const loss=(x,v)=>[...bad.get(x)].filter(y=>part(y)===v).length;
 for(let i=0;i<pool.length*24;i++){
   const x=pool[rnd(pool.length)],y=pool[rnd(pool.length)],u=part(x),v=part(y);
   if(u!==v&&loss(x,v)<d&&loss(y,u)<d){bad.get(x).add(y);bad.get(y).add(x);}
 }
 for(const v of order){
   const pending=pos.flatMap((u,i)=>u===v&&lab[i]<0?[i]:[]);
   const used=new Set(lab.filter(x=>x>=0&&part(x)===v));
   const avail=V[v].filter(x=>!used.has(x));assert.equal(pending.length,avail.length);
   const forbids=(i,u)=>nb[i].some(j=>lab[j]>=0&&bad.get(u).has(lab[j]));
   assert.ok(pending.every(i=>avail.filter(u=>forbids(i,u)).length<=2*d));
   assert.ok(avail.every(u=>pending.filter(i=>forbids(i,u)).length<=8*d+Math.ceil(b[v]/4)+2*p));
   const M=new Map();
   function aug(i,seen){
    for(const u of avail)if(!seen.has(u)&&!forbids(i,u)){
     seen.add(u);
     if(!M.has(u)||aug(M.get(u),seen)){M.set(u,i);return true;}
    }
    return false;
   }
   pending.forEach(i=>assert.ok(aug(i,new Set())));
   for(const [u,i] of M){lab[i]=u;repairs++;}
 }
 assert.equal(new Set(lab).size,pool.length);assert.equal(lab.length,pool.length);
 for(const [h,i,j] of steps){
    if(isRed(h)){const e=edges[h>>1];assert.equal(lab[i],e.ports[h%2]);assert.equal(lab[j],e.ports[1-h%2]);detours++;}
    else assert.ok(part(lab[i])!==part(lab[j])&&!bad.get(lab[i]).has(lab[j]));
 }
 for(const [i,j,x,y] of markedPaths){assert.equal(lab[i],x);assert.equal(lab[j],y);}
 if(mode)paths++;else closed++;
 if(p>1){multis++;shorts+=p-1;}
 cases++;
}
console.log('Oriented blue capacity: '+cases+' complete replays, '+cancellations+' cancellations, '+marks+' marked arcs, '+splices+' protected splices, '+repairs+' clone assignments, '+detours+' detours, '+closed+' cycles and '+paths+' endpoint paths, '+odd+' odd residual vertices, '+multis+' paired linkages and '+shorts+' other reserved paths.');
