/* Run with Node.js. Comparison with direct endpoint-word enumeration. */
"use strict";
const masks=[0,1,2,3], pop=[0,1,1,2], neg=-Infinity;
const ok=(l,a,b)=> l===0 ? !(a|b) : l===1 ? !(a&b) : (a|b)!==3;
function table(word){
  // Anchor reserve masks at both ends. For singleton both sides are virtual.
  return masks.map(a=>masks.map(b=>{
    let x=[neg,neg,neg,neg]; x[a]=0;
    for(let i=0;i<word.length-1;i++){
      const y=Array(4).fill(neg);
      for(const u of masks) for(const w of masks) if(ok(word[i],u,w))
        for(const z of masks) if(!(w&z))
          y[z]=Math.max(y[z],x[u]+pop[w]+pop[z]);
      x=y;
    }
    return Math.max(...masks.map(u=>ok(word.at(-1),u,b)?x[u]:neg));
  }));
}
function exact(V,F,l,r){
  const n=l.length, comp=Array(n).fill(-1), roots=[], links=[], seen=new Set();
  function flood(v,i){comp[v]=i;for(const w of V[v])if(comp[w]<0)flood(w,i);}
  for(let v=0;v<n;v++) if(V[v].length&&comp[v]<0){
    roots.push(v);links.push([]);flood(v,roots.length-1);
  }
  const token=v=>V[v].length%2, unary=l.map(()=>masks.map(popMask=>pop[popMask]));
  let constant=0;
  for(let v=0;v<n;v++)if(F[v].length<2&&!seen.has(v)){
    const chain=[v];seen.add(v);
    while(true){
      const w=F[chain.at(-1)].find(z=>!seen.has(z));
      if(w===undefined)break;
      chain.push(w);seen.add(w);
    }
    const x=chain[0], y=chain.at(-1), t=table(chain.map(i=>l[i]));
    if(x!==y&&token(x)&&token(y)){
      links[comp[x]].push([x,y,t]);
      links[comp[y]].push([y,x,t[0].map((_,j)=>t.map(row=>row[j]))]);
    }else if(token(x))unary[x]=masks.map(a=>pop[a]+t[a][0]);
    else if(token(y))unary[y]=masks.map(a=>pop[a]+t[0][a]);
    else constant+=t[0][0];
  }
  const visited=new Set();
  function network(i,up=-1){
    visited.add(i);
    const rows=new Map();
    for(const [x,y,t] of links[i])if(x!==up){
      if(visited.has(comp[y]))throw Error("unexpected link cycle");
      const incoming=network(comp[y],y);
      rows.set(x,masks.map(a=>pop[a]+Math.max(...masks.map(b=>t[a][b]+incoming[b]))));
    }
    function tree(v,p,pin){
      let states=new Map([["0,0,0,0,0,0,0,0",0]]);
      function merge(row){
        const next=new Map();
        for(const [key,val] of states)for(let j=0;j<8;j++)if(row[j]!==neg){
          const c=key.split(",").map(Number);c[j]++;
          const k=c.join();next.set(k,Math.max(next.get(k)??neg,val+row[j]));
        }
        states=next;
      }
      for(const w of V[v])if(w!==p)merge(tree(w,v,pin));
      if(token(v)){
        const row=Array(8).fill(neg);
        for(const a of masks)if(v!==up||a===pin)row[2*a]=(rows.get(v)??unary[v])[a];
        merge(row);
      }
      const cache=new Map();
      function pair(c,k){
        const key=c.join()+";"+k;if(cache.has(key))return cache.get(key);
        const a=c.findIndex(x=>x);if(a<0)return k?neg:0;
        let z=neg;c[a]--;
        for(let b=a;b<8;b++)if(c[b]){
          c[b]--;
          const lo=(a&1)||(b&1)||!((a>>1)&(b>>1))?0:1;
          for(let j=lo;j<=k;j++)z=Math.max(z,pair(c,k-j));
          c[b]++;
        }
        c[a]++;cache.set(key,z);return z;
      }
      const out=Array(8).fill(neg);let best=neg;
      for(const [key,val] of states){
        const c=key.split(",").map(Number);
        if(p<0)best=Math.max(best,val+pair(c,r[v]));
        else for(let a=0;a<8;a++)if(c[a]){
          c[a]--;
          for(let j=0;j<=r[v];j++){
            const b=a|Number(j>0);out[b]=Math.max(out[b],val+pair(c,r[v]-j));
          }
          c[a]++;
        }
      }
      return p<0?best:out;
    }
    return up<0?tree(roots[i],-1,-1):masks.map(a=>tree(roots[i],-1,a));
  }
  for(let i=0;i<roots.length;i++)if(!visited.has(i))constant+=network(i);
  const edges=F.reduce((s,a)=>s+a.length,0)/2+V.filter(a=>a.length%2).length/2+r.reduce((a,b)=>a+b,0);
  return 2*edges-constant;
}
function direct(V,F,l,r){
  const n=l.length,T=V.map(()=>new Map()), pending=V.map(v=>v.length%2);
  let best=Infinity;
  function pairs(a,move,done){
    if(!a.length){done();return;}
    for(let j=1;j<a.length;j++){
      move.set(a[0],a[j]);move.set(a[j],a[0]);
      pairs(a.slice(1,j).concat(a.slice(j+1)),move,done);
    }
  }
  function visit(v){
    if(v<n){pairs([...V[v],...(pending[v]?[-1]:[])],T[v],()=>visit(v+1));return;}
    const seen=new Set(), paths=[], hosts=V.map(()=>[]);
    for(let x=0;x<n;x++)if(pending[x]&&!seen.has(x)){
      let a=-1,b=x;
      hosts[b].push(paths.length);
      while(T[b].get(a)!==-1){
        [a,b]=[b,T[b].get(a)];hosts[b].push(paths.length);
      }
      seen.add(b);paths.push([x,b]);
    }
    const todo=r.flatMap((k,v)=>Array(k).fill(v)),sizes=paths.map(()=>0);
    function place(i){
      if(i<todo.length){
        for(const j of hosts[todo[i]]){sizes[j]++;place(i+1);sizes[j]--;}
        return;
      }
      const h=F.map(row=>row.slice()),labels=l.slice();
      const edge=(a,b)=>{h[a].push(b);h[b].push(a);};
      for(let j=0;j<paths.length;j++){
        let [a,b]=paths[j];
        for(let k=0;k<sizes[j];k++){
          const u=h.length;h.push([]);labels.push(0);edge(a,u);a=u;
        }
        edge(a,b);
      }
      const done=new Set();let loss=0;
      for(let a=0;a<h.length;a++)if(h[a].length===1&&!done.has(a)){
        const word=[];let p=-1,q=a;
        while(q!==undefined){done.add(q);word.push(labels[q]);[p,q]=[q,h[q].find(z=>z!==p)];}
        const lo=word.indexOf(0),hi=word.lastIndexOf(0);
        if(lo>=0)loss+=2*(word.filter(z=>z===0).length-1)+
          Number(word.slice(0,lo).includes(2))+Number(word.slice(hi+1).includes(2));
      }
      if(h.some((row,i)=>row.length&&!done.has(i)))throw Error("unexpected endpoint cycle");
      best=Math.min(best,loss);
    }
    place(0);
  }
  visit(0);return best;
}
const add=(g,a,b)=>{g[a].push(b);g[b].push(a);};
const graph=n=>Array.from({length:n},()=>[]);
const a=graph(6),b=graph(6);
add(a,0,1);add(b,1,2);add(b,2,3);add(a,3,4);add(b,4,5);
const fixture=[[0,1,2,1,2,0],[0,0,0,1,0,0]];
if(exact(a,b,...fixture)!==direct(a,b,...fixture))throw Error("forced link mismatch");
const one=graph(4),tails=graph(4);
add(one,1,2);add(tails,0,1);add(tails,2,3);
const ex=[[0,1,1,0],[0,1,0,0]];
if(exact(one,tails,...ex)!==4||direct(one,tails,...ex)!==4)
  throw Error("two-tail fixture mismatch");
let seed=113126;
const rnd=d=>(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%d);
let count=0, linked=0;
while(count<2200){
  const n=2+rnd(9), a=graph(n), b=graph(n);
  for(let v=1;v<n;v++)add(rnd(3)?a:b,v,rnd(v));
  if(b.some((row,i)=>row.length+a[i].length%2>2))continue;
  const labels=a.map(()=>rnd(3)), marks=a.map(row=>row.length?rnd(3):0);
  if(marks.reduce((x,y)=>x+y,0)>6)continue;
  const x=exact(a,b,labels,marks),y=direct(a,b,labels,marks);
  if(x!==y)throw Error(JSON.stringify({a,b,labels,marks,x,y}));
  const seen=new Set();
  for(let v=0;v<n;v++)if(a[v].length%2&&b[v].length){
    let p=-1,q=v;
    while(q!==undefined&&!seen.has(q)){seen.add(q);[p,q]=[q,b[q].find(z=>z!==p)];}
    if(q===undefined&&p!==v&&a[p].length%2){linked++;break;}
  }
  count++;
}
console.log(count+" forest profiles agreed; "+linked+" had a two-token fixed link.");
