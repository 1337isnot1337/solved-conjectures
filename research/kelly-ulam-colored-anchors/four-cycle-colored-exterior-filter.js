function exteriorRegular(raw,profiles){
 const pre=raw.slice(0,raw.indexOf("let lr=")),post=raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="));
 const f=new Function(pre+post+"return {actionGeneral,quarterPerms,invariantGraphs,colConstraints,feasible,degreeD};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],ac=f.actionGeneral(rows,16,[[4,0],[0,4]]),
 ps=f.quarterPerms(rows,16,[[4,0],[0,4]])[0].pass,gs=f.invariantGraphs(rows,ps),edges=[];
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)edges.push([i,j]);
 const actMap=new Map();for(let graphs of ac.byMat.values())for(let gr of graphs)for(let a of gr)actMap.set(a.p.join(","),a);
 let cols=[],cnt=new Map();
 for(let j of [0,1])for(let s of [1,-1]){
  let delta=[s,j===0?s:-s],v=rows.reduce((a,r,i)=>a+(1-r[0]*delta[0]-r[1]*delta[1])/2*2**i,0);
  cols.push({j,s,delta,v});cnt.set(v,2);
 }
 let groups=[],joint=0;
 for(let [mask,g] of gs){
  let graph=g.ps.map(p=>actMap.get(p.join(","))),opts=[];
  for(let t of cols){
   let os=[];
   for(let act of graph){
    let cs=f.colConstraints(act,ac.extset,cnt,t.v);
    if(!cs||!f.feasible(ac.ext,[cs]))continue;
    let d=f.degreeD(rows,act.p,t.v,t.delta);
    if(d.size)os.push({cs,d,act});
   }
   if(!os.length)break;opts.push(os)
  }
  if(opts.length!==4)continue;
  let degree=Array(8).fill(0);edges.forEach(([i,j],k)=>{if(mask>>k&1){degree[i]++;degree[j]++}});
  let regular=degree.every(x=>x===degree[0]),patterns=new Map();
  function dfs(i,cs,d,M){
   if(i===4){
    joint++;
    let images=M.map(o=>cols.map(c=>o.act.q[c.v]));
    if(images.some(v=>new Set(v).size!==4||v.some(x=>!ac.extset.has(x))))throw Error("Expected four distinct neutral images");
    let sets=images.map(v=>v.slice().sort((a,b)=>a-b).join());
    if(new Set(sets).size!==1)throw Error("Different exterior sets");
    let deficit=images.map((v,i)=>v[i]);
    if(new Set(deficit).size!==1)throw Error("Different deficit word");
    let w=deficit[0],dstar=w;
    for(let o of M){let fixes=new Map(o.cs.fix);for(let c of images[0])if(fixes.get(c)!==(c===w?1:2))throw Error("Exterior count failure")}
    for(let str of d){let q=str.split(",").map(Number);for(let j=0;j<2;j++){
     let z=q.slice(j*4,j*4+4),lo=Math.min(...z),hi=Math.max(...z);
     if(lo===hi||z.filter(x=>x===lo).length!==2||z.some((x,i)=>Boolean(dstar>>(j*4+i)&1)!==(x===lo)))throw Error("Lower degree word failure");
    }}
    if(regular){
     let labels=sets[0].split(",").map(Number),key=[...labels,w].join(),rec=patterns.get(key)||{labels,deficit:w,acts:Array.from({length:4},()=>new Set())};
     images.forEach((v,i)=>rec.acts[i].add(v.map(c=>labels.indexOf(c)).join(",")));
     patterns.set(key,rec);
    }
    return;
   }
   for(let o of opts[i]){
    let nd=d?[...d].filter(v=>o.d.has(v)):[...o.d];
    if(nd.length&&f.feasible(ac.ext,[...cs,o.cs]))dfs(i+1,[...cs,o.cs],nd,[...M,o]);
   }
  }
  dfs(0,[],null,[]);
  if(patterns.size)groups.push({mask,mat:g.mat,patterns:[...patterns.values()].map(v=>({...v,acts:v.acts.map(s=>[...s].map(x=>x.split(",").map(Number)))}))});
 }
 if(joint!==5120)throw Error("Unexpected simultaneous action count");
 const mats=[...new Set(groups.map(g=>g.mat))];if(mats.length!==6)throw Error("Regular role profile count");
 let allfour=profiles.filter(x=>x.m===4&&x.n===4&&x.p===4&&x.q===4),regular=allfour.filter(x=>mats.includes(x.L.join(","))&&mats.includes(x.R.join(",")));
 if(regular.length!==36)throw Error("Regular coefficient count");
 // In a fixed target R local graph, choose the common seven exterior vertices.
 // An omission on L maps L minus the omitted site bijectively to them; check
 // the same induced graph can be transported for all eight omissions.
 const E7=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)E7.push([i,j]);let index=new Map(E7.map(([i,j],k)=>[i+","+j,k]));
 function compat(L,pat){
  let offset=0,labels=pat.labels.map(v=>{let n=v===pat.deficit?1:2;let a=Array.from({length:n},(_,i)=>offset+i);offset+=n;return a});
  let possible=null;
  for(let u=0;u<8;u++){
   let g=Math.floor(u/2),set=new Set();
   for(let act of pat.acts[g]){
    let dest=Array(8).fill(-1);
    function assign(k){
     if(k===4){
      let mask=0;edges.forEach(([i,j],idx)=>{if(i!==u&&j!==u&&(L.mask>>idx&1)){
       let a=dest[i],b=dest[j];if(a>b)[a,b]=[b,a];mask+=2**index.get(a+","+b);
      }});set.add(mask);return
     }
     let v=[2*k,2*k+1].filter(i=>i!==u),w=labels[act[k]];
     if(v.length!==w.length)return;
     dest[v[0]]=w[0];if(v.length===2)dest[v[1]]=w[1];assign(k+1);
     if(v.length===2){dest[v[0]]=w[1];dest[v[1]]=w[0];assign(k+1)}
    }
    assign(0)
   }
   possible=possible?new Set([...possible].filter(v=>set.has(v))):set;
   if(!possible.size)return false
  }
  return true
 }
 let cache=new Map();
 function check(L,R){
  let key=L.mask+"|"+R.mask;
  if(!cache.has(key))cache.set(key,R.patterns.some(p=>compat(L,p)));
  return cache.get(key)
 }
 let colored=regular.filter(x=>groups.some(L=>L.mat===x.L.join(",")&&groups.some(R=>R.mat===x.R.join(",")&&check(L,R)&&check(R,L))));
 return {joint,regularGraphs:groups.length,mats,regular:regular.length,colored:colored.length,coloredProfiles:colored};
}

if(typeof module!=="undefined")module.exports=exteriorRegular;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path"),raw=fs.readFileSync(path.join(__dirname,"fivec-paired-column-count-filter.js"),"utf8");
 const profiles=require("./four-cycle-paired-profile-filter.js")(raw).survivors;
 let result=exteriorRegular(raw,profiles);
 if(result.colored!==4||result.coloredProfiles.some(x=>x.roots!==2))throw Error("Expected scalar-only remainder");
 console.log(JSON.stringify(result,null,2));
}
