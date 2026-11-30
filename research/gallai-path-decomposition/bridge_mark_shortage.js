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


function evaluate(normalCount,d,a,x,y,kind,u,label,accept){
  const out=a>=0, specialPair=kind==="pair";
  stocksFor(u,Number(out)+Number(specialPair),normalCount>0,(allocation,remain)=>{
    const normal=Math.max(0,d+2*remain);
    const extra=specialPair?transfers(x,allocation.at(-1),1):[[0,0]];
    for(const [t,yCost] of extra){
      const cost=normal+yCost+(specialPair?close(t,y):0);
      if(out){
        for(const [p,z] of transfers(a,allocation[0],Number(kind==="out"))){
          const [q,w]=label===undefined?[p,0]:addLabel(p,label);
          accept(q,cost+z+w);
        }
      }else accept(-1,cost);
    }
  });
}
function quadraticJoinRows(rows,u,e,out,label){
  const ans=Array(3).fill(inf);let best=inf;
  const accept=(p,c)=>{if(p<0)best=Math.min(best,c);else ans[p]=Math.min(ans[p],c);};
  for(const kind of e?[...(out?["out"]:[]),"pair"]:["none"]){
    const roleCount=Number(out)+2*Number(kind==="pair");
    const ordinary=rows.length-roleCount;
    if(ordinary<0||ordinary%2)continue;
    // Base four role digits, 3 meaning unset; ordinary imbalance in [-i,i].
    const space=4**roleCount, open=space-1, n=rows.length;
    let cur=new Float64Array((2*n+1)*space).fill(inf);
    cur[n*space+open]=0;
    for(let i=0;i<n;i++){
      const next=new Float64Array((2*n+1)*space).fill(inf);
      for(let d=-i;d<=i;d++)for(let code=0;code<space;code++){
        const val=cur[(n+d)*space+code];
        if(val===inf)continue;
        for(let j=0;j<3;j++)if(rows[i][j]!==inf){
          const w=val+rows[i][j], ordinaryKey=(n+d+j-1)*space+code;
          next[ordinaryKey]=Math.min(next[ordinaryKey],w);
          for(let k=0;k<roleCount;k++)if(((code>>(2*k))&3)===3){
            const key=(n+d)*space+code-((3-j)<<(2*k));
            next[key]=Math.min(next[key],w);
          }
        }
      }
      cur=next;
    }
    for(let d=-ordinary;d<=ordinary;d++)for(let code=0;code<space;code++){
      const base=cur[(n+d)*space+code];
      if(base===inf)continue;
      const types=Array.from({length:roleCount},(_,i)=>(code>>(2*i))&3);
      if(types.includes(3))continue;
      const a=out?types.shift():-1, [x,y]=types;
      evaluate(ordinary,d,a,x,y,kind,u,label,(p,c)=>accept(p,base+c));
    }
  }
  return out?ans:best;
}

function joinRows(rows,u,e,out,label){
  const answer=Array(3).fill(inf);
  let best=inf, baselineCost=0, baselineSurplus=0, flexibleCount=0;
  if(rows.some(row=>row.some(x=>x!==inf&&!Number.isSafeInteger(x))))
    return quadraticJoinRows(rows,u,e,out,label);
  function classify(costs){
    const feasible=[0,1,2].filter(s=>costs[s]!==inf);
    if(!feasible.length)return null;
    const survivors=feasible.filter(s=>!feasible.some(t=>
      t<s?costs[t]<=costs[s]:t>s&&costs[t]+t-s<=costs[s]));
    const s=survivors[0], flexible=Number(survivors.length===2);
    return {s,flexible};
  }
  for(const costs of rows){
    const choice=classify(costs);
    if(!choice)return out?answer:best;
    const {s,flexible}=choice;
    baselineCost+=costs[s];
    baselineSurplus+=s-1;
    flexibleCount+=flexible;
  }
  for(const kind of e?[...(out?["out"]:[]),"pair"]:["none"]){
    const pair=kind==="pair", roleCount=Number(out)+2*Number(pair);
    const ordinary=rows.length-roleCount;
    if(ordinary<0||ordinary%2)continue;
    const roleSpace=4**roleCount, open=roleSpace-1;
    let states=new Map([[((3*4)*roleSpace+open),{code:open,removed:0,flex:0,cost:0}]]);
    for(const row of rows){
      const {s,flexible}=classify(row);
      const next=new Map(states);
      for(const state of states.values()){
        for(let role=0;role<roleCount;role++){
          if(((state.code>>(2*role))&3)!==3)continue;
          for(let type=0;type<3;type++){
            if(row[type]===inf)continue;
            const code=state.code-((3-type)<<(2*role));
            const removed=state.removed+s-1;
            const flex=state.flex+flexible;
            const cost=state.cost+row[type]-row[s];
            const key=((removed+3)*4+flex)*roleSpace+code;
            if(!next.has(key)||cost<next.get(key).cost){
              next.set(key,{code,removed,flex,cost});
            }
          }
        }
      }
      states=next;
    }
    for(const {code,removed,flex,cost} of states.values()){
      const types=Array.from({length:roleCount},(_,i)=>(code>>(2*i))&3);
      if(types.includes(3))continue;
      const a=out?types.shift():-1,[x,y]=types;
      const available=flexibleCount-flex;
      stocksFor(u,Number(out)+Number(pair),ordinary>0,(allocation,remain)=>{
        const deficit=baselineSurplus-removed+2*remain;
        const below=Math.max(0,Math.min(available,Math.floor(-deficit/2)));
        const above=Math.min(available,below+1);
        const ordinaryCost=Math.min(
          Math.max(0,deficit+2*below)-below,
          Math.max(0,deficit+2*above)-above);
        const base=baselineCost+cost+ordinaryCost;
        const special=pair?transfers(x,allocation.at(-1),1):[[0,0]];
        for(const [state,specialCost] of special){
          const score=base+specialCost+(pair?close(state,y):0);
          if(!out)best=Math.min(best,score);
          else for(const [p,z] of transfers(a,allocation[0],Number(kind==="out"))){
            const [q,w]=label===undefined?[p,0]:addLabel(p,label);
            answer[q]=Math.min(answer[q],score+z+w);
          }
        }
      });
    }
  }
  return out?answer:best;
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
      const arms=[];
      for(const w of V[v])if(w!==p)arms.push(tree(w,v));
      if(token(v)&&v!==up)arms.push(rows.get(v)??unary[v]);
      const [u,e]=stocks[v];
      return joinRows(arms,u,e,p>=0||up>=0,p<0?l[v]:undefined);
    }
    return tree(up<0?roots[i]:up,-1);
  }
  for(let i=0;i<roots.length;i++)if(!visited.has(i))constant+=network(i);
  return constant;
}
if(typeof module!=="undefined")module.exports={reduced,append,close,words,local,joinRows,quadraticJoinRows};
