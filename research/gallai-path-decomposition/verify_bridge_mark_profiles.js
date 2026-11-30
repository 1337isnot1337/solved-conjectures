/* Run with Node.js. Comparison with direct endpoint-word enumeration. */
"use strict";
const {reduced,append,close,words,local,joinRows,quadraticJoinRows} = require("./bridge_mark_shortage");
const masks=[0,1,2,3], pop=[0,1,1,2], neg=-Infinity;
const ok=(l,a,b)=> l===0 ? !(a|b) : l===1 ? !(a&b) : (a|b)!==3;
const profiles=masks.map(i=>masks.map(j=>i===j?0:neg));
const ids=new Map(profiles.map((g,i)=>[g.join(),i]));
const trans=[];
for(let i=0;i<profiles.length;i++){
  const g=profiles[i];
  trans[i]=[0,1,2].map(l=>{
    const h=masks.map(b=>pop[b]+Math.max(...masks.flatMap(c=>
      masks.map(a=>!(c&a)&&ok(l,a,b)?g[c]+pop[a]:neg))));
    const shift=Math.max(...h), normalized=h.map(x=>x-shift), key=normalized.join();
    if(!ids.has(key)){ids.set(key,profiles.length);profiles.push(normalized);}
    return [ids.get(key),shift];
  });
}
if(profiles.length!==12)throw Error("unexpected profile count "+profiles.length);
const join=profiles.map(g=>profiles.map(h=>Math.max(...masks.flatMap(b=>
  masks.map(c=>(b&c)?neg:g[b]+h[c])))));
const stock=sets=>Array.from({length:7},(_,i)=>sets.filter(x=>x===i+1).length);
const empty=c=>c.every(x=>x===0);
const minus=(a,b)=>a.map((x,i)=>x-b[i]);
function* parts(c,i=0){
  if(i===c.length){yield [];return;}
  for(const v of parts(c,i+1))for(let j=0;j<=c[i];j++)yield [j,...v];
}
const memoStock=new Map();
function arrange(i,c){
  const k=i+";"+c.join();if(memoStock.has(k))return memoStock.get(k);
  const out=Array(12).fill(neg);
  if(empty(c))out[i]=0;
  else for(let s=0;s<7;s++)if(c[s]){
    c[s]--;
    for(let l=0;l<3;l++)if((s+1)&(1<<l)){
      const [j,w]=trans[i][l], tail=arrange(j,c);
      for(let f=0;f<12;f++)out[f]=Math.max(out[f],tail[f]+w);
    }
    c[s]++;
  }
  memoStock.set(k,out);return out;
}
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
  const stocks=r.map(stock);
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
      let states=new Map([[Array(12).fill(0).join(),0]]);
      function merge(row){
        const next=new Map();
        for(const [key,val] of states)for(let j=0;j<12;j++)if(row[j]!==neg){
          const c=key.split(",").map(Number);c[j]++;
          const k=c.join();next.set(k,Math.max(next.get(k)??neg,val+row[j]));
        }
        states=next;
      }
      for(const w of V[v])if(w!==p)merge(tree(w,v,pin));
      if(token(v)){
        const row=Array(12).fill(neg);
        for(const a of masks)if(v!==up||a===pin)row[a]=(rows.get(v)??unary[v])[a];
        merge(row);
      }
      const cache=new Map();
      function pair(c,k){
        const key=c.join()+";"+k.join();if(cache.has(key))return cache.get(key);
        const a=c.findIndex(x=>x);if(a<0)return empty(k)?0:neg;
        let z=neg;c[a]--;
        for(let b=a;b<12;b++)if(c[b]){
          c[b]--;
          for(const j of parts(k)){
            const tail=pair(c,minus(k,j));
            if(tail===neg)continue;
            const q=arrange(a,j);
            for(let f=0;f<12;f++)z=Math.max(z,q[f]+join[f][b]+tail);
          }
          c[b]++;
        }
        c[a]++;cache.set(key,z);return z;
      }
      const out=Array(12).fill(neg);let best=neg;
      for(const [key,val] of states){
        const c=key.split(",").map(Number);
        if(p<0)best=Math.max(best,val+pair(c,stocks[v]));
        else for(let a=0;a<12;a++)if(c[a]){
          c[a]--;
          for(const j of parts(stocks[v])){
            const tail=pair(c,minus(stocks[v],j));
            if(tail===neg)continue;
            const q=arrange(a,j);
            for(let f=0;f<12;f++)out[f]=Math.max(out[f],val+q[f]+tail);
          }
          c[a]++;
        }
      }
      return p<0?best:out;
    }
    return up<0?tree(roots[i],-1,-1):masks.map(a=>tree(roots[i],-1,a));
  }
  for(let i=0;i<roots.length;i++)if(!visited.has(i))constant+=network(i);
  const edges=F.reduce((s,a)=>s+a.length,0)/2+V.filter(a=>a.length%2).length/2+r.reduce((a,b)=>a+b.length,0);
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
      const word=[[]];
      hosts[b].push(word[0]);
      while(T[b].get(a)!==-1){
        [a,b]=[b,T[b].get(a)];
        const at=[];hosts[b].push(at);word.push(at);
      }
      seen.add(b);paths.push([x,b,word]);
    }
    const todo=r.flatMap((list,v)=>list.map(set=>[v,set]));
    function place(i){
      if(i<todo.length){
        const [v,set]=todo[i];
        for(const list of hosts[v])for(let j=0;j<=list.length;j++)for(let l=0;l<3;l++)
          if(set&(1<<l)){
            list.splice(j,0,l);place(i+1);list.splice(j,1);
          }
        return;
      }
      const h=F.map(row=>row.slice()),labels=l.slice();
      const edge=(a,b)=>{h[a].push(b);h[b].push(a);};
      for(let j=0;j<paths.length;j++){
        let [a,b,word]=paths[j];
        for(const l of word.flat()){
          const u=h.length;h.push([]);labels.push(l);edge(a,u);a=u;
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
const fixture=[[0,1,2,1,2,0],[[],[],[],[7],[],[]]];
if(exact(a,b,...fixture)!==direct(a,b,...fixture))throw Error("forced link mismatch");
const one=graph(4),tails=graph(4);
add(one,1,2);add(tails,0,1);add(tails,2,3);
const ex=[[0,1,1,0],[[],[1],[],[]]];
if(exact(one,tails,...ex)!==4||direct(one,tails,...ex)!==4)
  throw Error("two-tail fixture mismatch");
const two=graph(2),nil=graph(2);add(two,0,1);
if(exact(two,nil,[1,2],[[4,1],[]])!==1||
   direct(two,nil,[1,2],[[4,1],[]])!==1)throw Error("order fixture mismatch");
const countWord=word=>2*(word.length-1)-table(word)[0][0];
if(countWord([1,0,2,2])!==1||countWord([1,2,0,2])!==2)
  throw Error("forced label words mismatch");
for (const [v,f,l,r,w] of [[a,b,...fixture,direct(a,b,...fixture)],[one,tails,...ex,4],[two,nil,[1,2],[[4,1],[]],1]])if(reduced(v,f,l,r)!==w)throw Error("reduced fixture");
let seed=6137583;
const rnd=d=>(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%d);
let count=0, linked=0, selectable=0, multi=0;
while(count<2200){
  const n=2+rnd(9), a=graph(n), b=graph(n);
  for(let v=1;v<n;v++)add(rnd(3)?a:b,v,rnd(v));
  if(b.some((row,i)=>row.length+a[i].length%2>2))continue;
  const labels=a.map(()=>rnd(3)), marks=a.map(row=>Array.from({length:row.length?rnd(3):0},()=>1+rnd(7)));
  if(marks.reduce((x,y)=>x+y.length,0)>4)continue;
  const x=exact(a,b,labels,marks),y=direct(a,b,labels,marks);
  const z=reduced(a,b,labels,marks);
  if(x!==y||y!==z)throw Error(JSON.stringify({a,b,labels,marks,x,y,z}));
  const seen=new Set();
  for(let v=0;v<n;v++)if(a[v].length%2&&b[v].length){
    let p=-1,q=v;
    while(q!==undefined&&!seen.has(q)){seen.add(q);[p,q]=[q,b[q].find(z=>z!==p)];}
    if(q===undefined&&p!==v&&a[p].length%2){linked++;break;}
  }
  if(marks.some(m=>m.some(k=>k&(k-1))))selectable++;
  if(marks.some(m=>m.length>1))multi++;
  count++;
}
console.log(count+" forest profiles agreed; "+linked+" had a two-token fixed link, "+selectable+" had choices, "+multi+" had colocated marks.");

function all(n){
  const out=[[]];
  for(let i=0;i<n;i++)for(const w of out.filter(x=>x.length===i))
    for(let j=0;j<3;j++)out.push([...w,j]);
  return out;
}
const pathCost=w=>{
  const lo=w.indexOf(0),hi=w.lastIndexOf(0);
  return lo<0?0:2*(w.filter(x=>x===0).length-1)+
    Number(w.slice(0,lo).includes(2))+Number(w.slice(hi+1).includes(2));
};
let joins=0,canon=0;
for(const a of all(5))for(const b of all(5)){
  const [sa,ca]=append(0,a),[sb,cb]=append(0,b);
  if(ca+cb+close(sa,sb)!==pathCost(a.concat(b.slice().reverse())))
    throw Error("three-state word join mismatch");
  joins++;
}
function orders(u,e,w,out){
  if(!u&&!e)out.push(w);
  if(u)orders(u-1,e,[...w,0],out);
  if(e)orders(u,e-1,[...w,2],out);
}
for(let u=0;u<=3;u++)for(let e=0;e<=3;e++){
  const allOrders=[];orders(u,e,[],allOrders);
  for(const a of all(3))for(const b of all(3)){
    const loss=W=>Math.min(...W.map(w=>pathCost(a.concat(w,b))));
    if(loss(allOrders)!==loss(words(u,e)))throw Error("canonical order mismatch");
    canon++;
  }
}
console.log(joins+" word joins and "+canon+" canonical-order checks passed.");

const pairMemo=new Map();
function refPair(c,u,e){
  const key=[...c,u,e].join();
  if(pairMemo.has(key))return pairMemo.get(key);
  const a=c.findIndex(x=>x);
  if(a<0)return u||e?Infinity:0;
  c[a]--;let best=Infinity;
  for(let b=a;b<3;b++)if(c[b]){
    c[b]--;
    for(let j=0;j<=u;j++)for(let k=0;k<=e;k++)for(const w of words(j,k)){
      const [p,z]=append(a,w);
      best=Math.min(best,z+close(p,b)+refPair(c,u-j,e-k));
    }
    c[b]++;
  }
  c[a]++;pairMemo.set(key,best);return best;
}
let paired=0,opening=0;
for(let c0=0;c0<=9;c0++)for(let c1=0;c1<=9;c1++)for(let c2=0;c2<=9;c2++)
  for(let u=0;u<=9;u++)for(let e=0;e<=1;e++){
    const c=[c0,c1,c2];
    if((c0+c1+c2)%2===0){
      if(local(c,u,e,false)!==refPair(c,u,e))throw Error("local paired mismatch");
      paired++;
    }else{
      const expected=Array(3).fill(Infinity);
      for(let a=0;a<3;a++)if(c[a]){
        c[a]--;
        for(let j=0;j<=u;j++)for(let k=0;k<=e;k++)for(const w of words(j,k)){
          const [p,z]=append(a,w);
          expected[p]=Math.min(expected[p],z+refPair(c,u-j,e-k));
        }
        c[a]++;
      }
      if(local(c,u,e,true).join()!==expected.join())throw Error("local outgoing mismatch");
      opening++;
    }
  }
console.log(paired+" local closed and "+opening+" local outgoing profiles passed.");

function vectorJoin(rows,u,e,out,label){
  let counts=new Map([["0,0,0",0]]);
  for(const row of rows){
    const next=new Map();
    for(const [key,base] of counts)for(let j=0;j<3;j++)if(row[j]!==Infinity){
      const c=key.split(",").map(Number);c[j]++;
      const k=c.join();
      next.set(k,Math.min(next.get(k)??Infinity,base+row[j]));
    }
    counts=next;
  }
  let best=Infinity;const ans=[Infinity,Infinity,Infinity];
  for(const [key,base] of counts){
    const z=local(key.split(",").map(Number),u,e,out,label);
    if(out)for(let j=0;j<3;j++)ans[j]=Math.min(ans[j],base+z[j]);
    else best=Math.min(best,base+z);
  }
  return out?ans:best;
}
for(let i=0;i<4500;i++){
  const n=rnd(19),u=rnd(23),e=rnd(2),out=Boolean(n%2),
    label=rnd(4), rows=Array.from({length:n},()=>Array.from({length:3},()=>{
      const x=rnd(18);return x>=13?Infinity:x;
    }));
  const tail=label<3?label:undefined;
  if(String(joinRows(rows,u,e,out,tail))!==String(vectorJoin(rows,u,e,out,tail)))
    throw Error("weighted row mismatch");
}
console.log("4500 weighted row profiles passed.");

for(let i=0;i<9000;i++){
  const n=rnd(31), u=rnd(41), e=rnd(2), out=Boolean(n%2),
    label=rnd(4), rows=Array.from({length:n},()=>{
      const x=rnd(24)-6;
      switch(rnd(6)){
        case 0:return [x+1,Infinity,x];
        case 1:return [x+1,x+2,x];
        case 2:return [x,Infinity,Infinity];
        case 3:return [Infinity,x,Infinity];
        case 4:return [Infinity,Infinity,x];
        default:return [x+rnd(8),x+rnd(8),x+rnd(8)];
      }
    });
  const tail=label<3?label:undefined;
  if(String(joinRows(rows,u,e,out,tail))!==String(quadraticJoinRows(rows,u,e,out,tail)))
    throw Error("linear join mismatch");
}
const fractional=[[1.2,2,0.6],[0,1,2]];
if(joinRows(fractional,1,1,false)!==quadraticJoinRows(fractional,1,1,false))
  throw Error("fractional fallback mismatch");
console.log("9000 additional linear vs quadratic join checks passed.");
