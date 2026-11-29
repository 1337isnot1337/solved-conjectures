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

// Each of at most two special arms takes 0, 1, or >=2 U marks.
// With ordinary pairs, pick the regime minimum. With none, force total stock.
function stocksFor(u,k,ordinary,visit) {
  function rec(a){
    if(a.length<k){for(let i=0;i<=2;i++)rec([...a,i]);return;}
    const spent=a.reduce((s,x)=>s+x,0);
    if(spent>u)return;
    if(!ordinary&&spent<u){
      const d=a.indexOf(2);
      if(d<0)return;
      a=a.slice();a[d]+=u-spent;
    }
    visit(a,ordinary?u-spent:0);
  }
  rec([]);
}
function transfers(s,u,e){
  const U=(a,n)=>n?[2,a+2*(n-1)]:[a,0];
  if(!e)return [U(s,u)];
  if(!u)return [addLabel(s,2)];
  const [m,x]=U(s,1), [t,y]=addLabel(m,2),[b,z]=U(t,u-1);
  if(u>1)return [[b,x+y+z]];
  const [p,h]=addLabel(s,2),[q,j]=U(p,1);
  return [[b,x+y],[q,h+j]];
}
function local(c,u,e,out,label){
  const size=c.reduce((a,b)=>a+b,0);
  const ans=Array(3).fill(inf);let best=inf;
  for(const a of out?[0,1,2]:[-1]){
    if(a>=0&&!c[a])continue;
    if(a>=0)c[a]--;
    const exceptional=e?[...(out?["out"]:[]),"pair"]:["none"];
    for(const kind of exceptional){
      const types=kind==="pair"?[[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]]:[[]];
      for(const [x,y] of types){
        if(x!==undefined){
          if(!c[x]||c[y]<=Number(x===y))continue;
          c[x]--;c[y]--;
        }
        const ordinary=size-Number(out)-2*Number(kind==="pair")>0;
        stocksFor(u,Number(out)+Number(kind==="pair"),ordinary,(allocation,remain)=>{
          const normal=Math.max(0,c[2]+2*remain-c[0]);
          const extra=kind==="pair"?transfers(x,allocation.at(-1),1):[[0,0]];
          for(const [t,yCost] of extra){
            const cost=normal+yCost+(kind==="pair"?close(t,y):0);
            if(out){
              for(const [p,z] of transfers(a,allocation[0],Number(kind==="out"))){
                const [q,w]=label===undefined?[p,0]:addLabel(p,label);
                ans[q]=Math.min(ans[q],cost+z+w);
              }
            }else best=Math.min(best,cost);
          }
        });
        if(x!==undefined){c[x]++;c[y]++;}
      }
    }
    if(a>=0)c[a]++;
  }
  return out?ans:best;
}

function reduced(V,F,l,r){
  const n=l.length, comp=Array(n).fill(-1), roots=[], links=[], seen=new Set();
  function flood(v,i){comp[v]=i;for(const w of V[v])if(comp[w]<0)flood(w,i);}
  for(let v=0;v<n;v++)if(V[v].length&&comp[v]<0){
    roots.push(v);links.push([]);flood(v,roots.length-1);
  }
  const token=v=>V[v].length%2, unary=l.map(()=>Array(3).fill(inf));
  const stocks=r.map(x=>[x.filter(k=>!(k&6)).length,Number(x.some(k=>!(k&2)&&(k&4)))]);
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
      const [u,e]=stocks[v], out=Array(3).fill(inf);let best=inf;
      for(const [key,val] of states){
        const c=key.split(",").map(Number), opening=p>=0||up>=0;
        const scores=local(c,u,e,opening,p<0?l[v]:undefined);
        if(opening)for(let j=0;j<3;j++)out[j]=Math.min(out[j],val+scores[j]);
        else best=Math.min(best,val+scores);
      }
      return p<0&&up<0?best:out;
    }
    return tree(up<0?roots[i]:up,-1);
  }
  for(let i=0;i<roots.length;i++)if(!visited.has(i))constant+=network(i);
  return constant;
}
if(typeof module!=="undefined")module.exports={reduced,append,close,words,local};
