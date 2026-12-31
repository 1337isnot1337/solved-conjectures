function run(raw){
 const F=new Function(raw.slice(0,raw.indexOf("let lr="))+raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="))+"return {actionGeneral,degreeD,quarterPerms,invariantGraphs};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],ac=F.actionGeneral(rows,16,[[4,0],[0,4]]),words=[12,12,3,3,192,192,48,48],ps=F.quarterPerms(rows,16,[[4,0],[0,4]])[0].pass,gs=F.invariantGraphs(rows,ps),actions=[...new Map([...ac.byMat.values()].flat(2).map(a=>[a.p.join(","),a])).values()],actId=new Map(actions.map(a=>[a.p.join(","),a])),edge=Array.from({length:8},()=>Array(8).fill(0));let e=0;
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)edge[i][j]=edge[j][i]=e++;
 let degree=new Map();for(let [mask,g] of gs){let opts=words.map((v,i)=>g.ps.flatMap(p=>[...F.degreeD(rows,p,v,rows[i])]));let ds=[...new Set(opts[0])].filter(d=>opts.every(o=>o.includes(d)));if(ds.some(d=>d.split(",").filter(x=>x==="0").length!==2||d.split(",").filter(x=>x==="1").length!==6))throw Error("unexpected degree order");degree.set(mask,ds)}
 let records=new Map(),bad=0,checks=0,wordSets=new Set();
 for(let [mask,g] of gs){if(g.mat.split(",")[1]==="0")continue;
  for(let d of degree.get(mask)){let opts=words.map((v,i)=>g.ps.map(p=>actId.get(p.join(","))).filter(a=>F.degreeD(rows,a.p,v,rows[i]).has(d)));
   let sets=opts.flatMap((os,i)=>os.map(a=>words.filter((_,j)=>j!==i).map(w=>a.q[w]).sort((a,b)=>a-b).join(",")));
   if(new Set(sets).size!==1){bad++;continue}
   let ws=sets[0].split(",").map(Number);if(ws.length!==7||!ws.every(x=>ac.extset.has(x)))throw Error("nonneutral");
   let key=opts.map(os=>os.map(a=>a.p.join(",")).sort().join(";")).join("|")+"#"+ws.join(",");
   if(!records.has(key))records.set(key,{opts,ws,mats:new Set()});records.get(key).mats.add(g.mat);wordSets.add(ws.join(","));
  }
 }
 function variants(rec,omit){const {opts,ws}=rec;let out=[];
  for(let a of opts[omit]){let p=Array(8).fill(-1),rest=words.map((w,i)=>i).filter(i=>i!==omit);
   function dfs(t,used){if(t===rest.length){let edges=[],slot=Array(7);for(let i of rest)slot[p[i]]=i;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)edges.push(edge[slot[i]][slot[j]]);out.push({slot,edges});return}
     let i=rest[t];for(let k=0;k<7;k++)if(!(used>>k&1)&&ws[k]===a.q[words[i]]){p[i]=k;dfs(t+1,used|1<<k)}
   }dfs(0,0)
  }return [...new Map(out.map(o=>[o.slot.join(","),o])).values()]
 }
 // With both inactive blocks zero, every common degree pattern is binary and its distinct levels differ by exactly one.
 // There are exactly two lower-degree sites; a length-four cycle cannot preserve that level set. The card-degree recurrence forces the gap to be one.
 function pair(dom0,dom1,dom2,dom3){
  let pos=new Map(),out=[];
  for(let a of dom0)for(let b of dom1){let key=a.c.map((v,i)=>v+b.c[i]).join(","),l=a.l|b.l,h=a.h|b.h;if(l&h)continue;let s=pos.get(key)||[];s.push({ab:[a,b],l,h});pos.set(key,s)}
  for(let a of dom2)for(let b of dom3){let key=a.c.map((v,i)=>v+b.c[i]).join(","),l=a.l|b.l,h=a.h|b.h;if(l&h)continue;for(let z of pos.get(key)||[]){let L=l|z.l,H=h|z.h;if(!(L&H))out.push({rs:[...z.ab,a,b],l:L,h:H})}}return out
 }
 // Card degrees for dL in {0,1} lie in {-1,0,1}. Common exterior slot requires range <=1.
 // Exact source-degree recurrence gives unit gap for the pure config, see check below.
 let profile=new Set(),kept=0,rawMask=0,passed=0;
 for(let rec of records.values()){let va=words.map((_,i)=>variants(rec,i));
   for(let [mask,g] of gs){let ds=degree.get(mask);if(!ds.length)continue;rawMask++;
    // Same common exterior induced graph: encode all transported 21 edges.
    let om=va.map(os=>{let map=new Map();for(let o of os){let z=o.edges.reduce((s,e,i)=>s+((mask>>e&1)*2**i),0);(map.get(z)||map.set(z,[]).get(z)).push(o.slot)}return map});
    let ks=[...om[0].keys()].filter(k=>om.every(m=>m.has(k)));if(!ks.length)continue;kept++;
    let success=false;
    for(let d of ds){let deg=d.split(",").map(Number);if(Math.max(...deg)!==1)throw Error("not binary");
     for(let k of ks){let sets=om.map((mp,omit)=>{let z=new Map();for(let slot of mp.get(k)){let c=slot.map(i=>deg[i]-(mask>>edge[i][omit]&1)),l=c.reduce((s,v,i)=>s+(v===-1)*2**i,0),h=c.reduce((s,v,i)=>s+(v===1)*2**i,0),key=c.join(","),a=z.get(key)||{c,l,h,slots:[]};a.slots.push(slot);z.set(key,a)}return [...z.values()]});checks++;
       let x=pair(...sets.slice(0,4)),y=pair(...sets.slice(4));
       outer:for(let a of x)for(let b of y){if((a.l|b.l)&(a.h|b.h))continue;
         let rs=[...a.rs,...b.rs],ranges=Array.from({length:7},(_,i)=>{let vals=rs.map(r=>r.c[i]),lo=Math.max(...vals),hi=Math.min(...vals)+1;return lo===hi?[lo]:[lo,hi]});
         function verify(ds){
           let adj=rs.map(r=>r.c.map((v,i)=>ds[i]-v));
           return rs.every((r,v)=>r.slots.some(slot=>slot.every((i,e)=>slot.every((j,f)=>adj[i][f]===adj[j][e]))))
         }
         function dfs(i,ds){if(i===7)return verify(ds);return ranges[i].some(v=>dfs(i+1,[...ds,v]))}
         if(dfs(0,[])){success=true;break outer}
       }if(success)break
     }if(success)break
    }
    if(success){passed++;for(let m of rec.mats)profile.add(g.mat+"|"+m)}
   }
 }
 if(records.size!==32||bad!==0||wordSets.size!==16||rawMask!==4736||kept!==4736||passed!==4736||checks!==4736||profile.size!==24)throw Error('unexpected pure seven table');return {records:records.size,bad,wordSets:wordSets.size,rawMask,kept,passed,checks,profiles:[...profile].sort()};
}
if(typeof module!=='undefined')module.exports=run;
if(typeof require!=='undefined'&&require.main===module){const fs=require('node:fs'),path=require('node:path');console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,'fivec-paired-column-count-filter.js'),'utf8')),null,2))}
