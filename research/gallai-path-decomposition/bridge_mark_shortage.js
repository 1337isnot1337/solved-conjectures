// Optimized shortage recurrence; direct checks live in verify_bridge_mark_profiles.js.
"use strict";
const inf=Infinity;
// Three states: no U/E (0), pending E (1), and U with no pending E (2).
const addLabel=(s,l)=>l===1?[s,0]:l===2?[1,Number(s===2)]:[2,s];
function append(s,word){
  let c=0;
  for(const l of word){const [t,w]=addLabel(s,l);s=t;c+=w;}
  return [s,c];
}
const close=(a,b)=>[[0,0,0],[0,0,1],[0,1,2]][a][b];
function words(u,e){
  const E=Array(e).fill(2),U=Array(u).fill(0);
  if(!u)return [E];
  if(!e)return [U];
  return u===1?[[0,...E],[...E,0]]:[[0,...E,...U.slice(1)]];
}
function reduced(V,F,l,r){
  const n=l.length, comp=Array(n).fill(-1), roots=[], links=[], seen=new Set();
  function flood(v,i){comp[v]=i;for(const w of V[v])if(comp[w]<0)flood(w,i);}
  for(let v=0;v<n;v++)if(V[v].length&&comp[v]<0){
    roots.push(v);links.push([]);flood(v,roots.length-1);
  }
  const token=v=>V[v].length%2, unary=l.map(()=>Array(3).fill(inf));
  const stocks=r.map(x=>[x.filter(k=>!(k&6)).length,x.filter(k=>!(k&2)&&(k&4)).length]);
  let constant=0;
  for(let v=0;v<n;v++)if(F[v].length<2&&!seen.has(v)){
    const chain=[v];seen.add(v);
    while(true){
      const w=F[chain.at(-1)].find(z=>!seen.has(z));
      if(w===undefined)break;
      chain.push(w);seen.add(w);
    }
    const x=chain[0], y=chain.at(-1), w=chain.map(i=>l[i]);
    if(x!==y&&token(x)&&token(y)){
      links[comp[x]].push([x,y,w.slice(0,-1).reverse()]);
      links[comp[y]].push([y,x,w.slice(1)]);
    }else if(token(x)){const [s,c]=append(0,w.reverse());unary[x][s]=c;}
    else if(token(y)){const [s,c]=append(0,w);unary[y][s]=c;}
    else {const [s,c]=append(0,w);constant+=c+close(s,0);}
  }
  const visited=new Set();
  function network(i,up=-1){
    visited.add(i);
    const rows=new Map();
    for(const [x,y,w] of links[i])if(x!==up){
      if(visited.has(comp[y]))throw Error("unexpected link cycle");
      const child=network(comp[y],y);
      const row=Array(3).fill(inf);
      for(let a=0;a<3;a++){
        const [s,c]=append(a,w);row[s]=Math.min(row[s],child[a]+c);
      }
      rows.set(x,row);
    }
    function tree(v,p){
      let states=new Map([["0,0,0",0]]);
      function merge(row){
        const next=new Map();
        for(const [key,val] of states)for(let j=0;j<3;j++)if(row[j]!==inf){
          const c=key.split(",").map(Number);c[j]++;
          const k=c.join();next.set(k,Math.min(next.get(k)??inf,val+row[j]));
        }
        states=next;
      }
      for(const w of V[v])if(w!==p)merge(tree(w,v));
      if(token(v)&&v!==up)merge(rows.get(v)??unary[v]);
      const cache=new Map();
      function pair(c,u,e){
        const key=[...c,u,e].join();if(cache.has(key))return cache.get(key);
        const a=c.findIndex(x=>x);if(a<0)return u||e?inf:0;
        c[a]--;let z=inf;
        for(let b=a;b<3;b++)if(c[b]){
          c[b]--;
          for(let j=0;j<=u;j++)for(let k=0;k<=e;k++){
            const rem=pair(c,u-j,e-k);
            if(rem!==inf)for(const w of words(j,k)){
              const [s,x]=append(a,w);z=Math.min(z,x+close(s,b)+rem);
            }
          }
          c[b]++;
        }
        c[a]++;cache.set(key,z);return z;
      }
      const [u,e]=stocks[v], out=Array(3).fill(inf);let best=inf;
      for(const [key,val] of states){
        const c=key.split(",").map(Number);
        if(p<0&&up<0)best=Math.min(best,val+pair(c,u,e));
        else for(let a=0;a<3;a++)if(c[a]){
          c[a]--;
          for(let j=0;j<=u;j++)for(let k=0;k<=e;k++){
            const rem=pair(c,u-j,e-k);
            if(rem!==inf)for(const w of words(j,k)){
              const [s,x]=append(a,p<0?[...w,l[v]]:w);
              out[s]=Math.min(out[s],val+x+rem);
            }
          }
          c[a]++;
        }
      }
      return p<0&&up<0?best:out;
    }
    return tree(up<0?roots[i]:up,-1);
  }
  for(let i=0;i<roots.length;i++)if(!visited.has(i))constant+=network(i);
  return constant;
}
if(typeof module!=="undefined")module.exports={reduced,append,close,words};
