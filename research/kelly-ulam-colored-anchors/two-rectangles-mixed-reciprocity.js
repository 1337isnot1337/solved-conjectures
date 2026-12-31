function run(raw){
 const F=new Function(raw.slice(0,raw.indexOf("let lr="))+raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="))+"return {actionGeneral,degreeD,colConstraints,feasible};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],ac=F.actionGeneral(rows,16,[[4,0],[0,4]]),words=[172,92,163,83,202,197,58,53],cnt=new Map(words.map(v=>[v,1]));
 const acts=[...new Map([...ac.byMat.values()].flat(2).map(a=>[a.p.join(","),a])).values()],index=new Map(acts.map((a,i)=>[a.p.join(","),i]));
 const opts=words.map((word,v)=>acts.map((a,k)=>{
   const cs=F.colConstraints(a,ac.extset,cnt,word);if(!cs||!F.feasible(ac.ext,[cs]))return null;
   const d=F.degreeD(rows,a.p,word,rows[v]);if(!d.size)return null;
   const p=words.map((w,i)=>{
     if(i===v)return -1;let x=a.q[w];if(x<0)throw Error("nonbinary surviving image");
     if(ac.extset.has(x))return -1;let j=words.indexOf(x);if(j<0||j===v)throw Error("absent nonneutral target");return j;
   });
   if(p.some((j,i)=>j>=0&&p[j]!==i))throw Error("not a partial involution");
   return {k,cs,d,p};
 }));
 const records=new Map();let masks=0,maskOrders=0;
 for(let [mat,graphs] of ac.byMat)for(let graph of graphs){
   masks++;let ids=graph.map(a=>index.get(a.p.join(","))),os=opts.map(v=>ids.map(k=>v[k]).filter(Boolean));
   if(os.some(x=>!x.length))continue;
   const dset=[...new Set(os[0].flatMap(o=>[...o.d]))].filter(d=>os.every(x=>x.some(o=>o.d.has(d))));
   for(let d of dset){maskOrders++;let choices=os.map(x=>x.filter(o=>o.d.has(d))),key=choices.map(a=>a.map(o=>o.k).sort((a,b)=>a-b).join(",")).join("|");records.set(key,choices)}
 }
 function reciprocal(sel){
   for(let i=0;i<8;i++)if(sel[i])for(let j=i+1;j<8;j++)if(sel[j]){
     for(let x=0;x<8;x++){let y=sel[i].p[x];if(y<=x||i===x||i===y||j===x||j===y||!sel[x]||!sel[y])continue;
       if(sel[j].p[x]===y&&sel[x].p[i]===j&&sel[y].p[i]===j)return true
     }
   }return false
 }
 let nodes=0,reject=0,pass=0,baseline=0;
 for(let choices of records.values()){
   const order=[...Array(8).keys()].sort((a,b)=>choices[a].length-choices[b].length),sel=Array(8);
   function dfs(t,cs,cut){if(t===8)return true;if(cut)nodes++;
     let i=order[t];for(let o of choices[i]){if(!F.feasible(ac.ext,[...cs,o.cs]))continue;sel[i]=o;
       const bad=cut&&reciprocal(sel);if(bad)reject++;
       const ok=!bad&&dfs(t+1,[...cs,o.cs],cut);sel[i]=undefined;if(ok)return true
     }return false
   }
   baseline+=+dfs(0,[],false);pass+=+dfs(0,[],true)
 }
 if(masks!==1336||maskOrders!==752||records.size!==22||baseline!==22||pass!==0||nodes!==666||reject!==802)throw Error('unexpected mixed reciprocity table');return {masks,maskOrders,records:records.size,baseline,pass,nodes,reject};
}
if(typeof module!=='undefined')module.exports=run;
if(typeof require!=='undefined'&&require.main===module){const fs=require('node:fs'),path=require('node:path');console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,'fivec-paired-column-count-filter.js'),'utf8')),null,2))}
