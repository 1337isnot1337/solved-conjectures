// Exact all-four coupled two-rectangle full-row coefficient profile filter.
function run(raw){
 const pre=raw.slice(0,raw.indexOf("let lr=")),post=raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="));
 const F=new Function(pre+post+"return {actionGeneral,feasibleSide,orderedLeafCols,feasible,degreeD,rank,mul,mv,eye};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],ac=F.actionGeneral(rows,16,[[4,0],[0,4]]);
 const lists=[0,1].map(j=>F.orderedLeafCols(rows,j,4)),key=cols=>cols.map(c=>c.v).sort((a,b)=>a-b).join(",");
 if(lists.some(a=>a.length!==90))throw Error("unexpected inactive incidence domain");
 const cfgmap=new Map(),pairs=new Set();
 for(const a of lists[0])for(const b of lists[1]){
   const rc=[...a,...b],lc=rows.map((r,i)=>({v:rc.reduce((s,c,j)=>s+((c.v>>i&1)*2**j),0),j:i<4?0:1,delta:r}));
   const k=key(rc),l=key(lc);cfgmap.set(k,rc);cfgmap.set(l,lc);pairs.add(k+"|"+l);
 }
 const matrices=[...ac.byMat.keys()],acts=new Map();
 for(const mat of matrices){
   const gs=ac.byMat.get(mat),a=[...new Map(gs.flat().map(q=>[q.p.join(","),q])).values()];acts.set(mat,a);
 }
 function fastConstraint(act,cnt,omit){
   const eq=[],fix=[],q=act.q,known=c=>(cnt.get(c)||0)-(c===omit?1:0);
   // Every source word is nonneutral because it has one active axis.
   for(const [a,n] of cnt){
     if(known(a)===0)continue;
     const b=q[a];if(b<0)return null;
     if(!ac.extset.has(b)&&known(b)!==known(a))return null;
   }
   // The word action is an involution on the words where it stays binary.
   // All remaining constraints are the neutral-variable equalities/fixes.
   for(const a of ac.ext){
      const b=q[a];if(b<0){fix.push([a,0]);continue}
      if(ac.extset.has(b)){if(b>=a)eq.push([a,b])}
      else fix.push([a,known(b)])
   }
   return {eq,fix};
 }
 function fast(mat,cols){
   const cnt=new Map();for(const c of cols)cnt.set(c.v,(cnt.get(c.v)||0)+1);
   const targets=[...new Map(cols.map(c=>[c.v,c])).values()],opts=[];
   for(const t of targets){
     const os=new Map();
     for(const act of acts.get(mat)){
       const cs=fastConstraint(act,cnt,t.v);if(!cs||!F.feasible(ac.ext,[cs]))continue;
       const pk=act.p.join(","),dk=[pk,t.v,t.delta.join(",")].join("|");
       let d=ac.dp.get(dk);if(!d){d=F.degreeD(rows,act.p,t.v,t.delta);ac.dp.set(dk,d)}
       if(d.size)os.set(pk,{cs,d});
     }
     if(!os.size)return false;opts.push(os)
   }
   for(const graph of ac.byMat.get(mat)||[]){
     const choices=opts.map(os=>graph.map(act=>os.get(act.p.join(","))).filter(Boolean));
     if(choices.some(a=>!a.length))continue;choices.sort((a,b)=>a.length-b.length);
     const dfs=(i,cs,d)=>{if(i===choices.length)return true;for(const o of choices[i]){
       const nd=d?[...d].filter(v=>o.d.has(v)):[...o.d];
       if(nd.length&&F.feasible(ac.ext,[...cs,o.cs])&&dfs(i+1,[...cs,o.cs],nd))return true;
     }return false};
     if(dfs(0,[],null))return true;
   }return false;
 }
 const allowed={};let tests=0,checked=0;
 for(const mat of matrices){
   const a=[];
   for(const [k,cols] of cfgmap){
     const b=fast(mat,cols);tests++;if(b)a.push(k);
     if(checked<24&&tests%37===1){const orig=F.feasibleSide(ac,mat,cols,[true,true]);if(orig!==b)throw Error("fast/old mismatch");checked++}
   }
   allowed[mat]=a;
 }
 const inv={};for(const [m,a] of Object.entries(allowed))for(const k of a)(inv[k]??=[]).push(m);
 const joint=new Set();
 for(const p of pairs){const [k,l]=p.split("|");for(const R of inv[k]||[])for(const L of inv[l]||[])joint.add(L+"|"+R)}
 const blocks=[];for(let a=-2;a<2;a++)for(let d=-2;d<2;d++)for(let b=-2;b<=2;b++)blocks.push([a,b,b,d]);
 let total=0,fullCount=0,survivors=[];
 for(const L of blocks)for(const R of blocks){
   if(L[1]===0&&R[1]===0)continue;total++;
   const [a,b,c,d]=L,[e,f,g,k]=R,A=[[a,b,-2,0],[c,d,0,-2],[-2,0,e,f],[0,-2,g,k]];
   let X=F.eye(4);const powers=[];for(let i=0;i<4;i++){powers.push(X);X=F.mul(A,X)}
   const roots=F.rank(powers.map(x=>x.flat())),vis=F.eye(4).map(v=>F.rank(powers.map(X=>F.mv(X,v)))),miss=vis.map(v=>roots-v);
   const full=[0,1,2,3].map(i=>[i<2?2:0,i<2?3:1].every(j=>powers.some(X=>X[j][i]!==0)));
   if(!full.every(Boolean))continue;fullCount++;
   if(miss.some(x=>x<0||x>1))throw Error("unexpected high full row");
   if(joint.has(L.join(",")+"|"+R.join(",")))survivors.push({L,R,roots,miss,full});
 }
 if(cfgmap.size!==729||pairs.size!==4356||tests!==17496||checked!==24||joint.size!==324||
    total!==6144||fullCount!==5696||survivors.length!==260)throw Error("unexpected coupled full-row table");
 return {keys:cfgmap.size,pairs:pairs.size,tests,checked,total,fullCount,sideCounts:Object.fromEntries(Object.entries(allowed).map(([k,a])=>[k,a.length])),joint:joint.size,remaining:survivors.length,allowed,profiles:survivors};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,"fivec-paired-column-count-filter.js"),"utf8")),null,2));
}
