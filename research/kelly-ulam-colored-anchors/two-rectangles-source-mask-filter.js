// Exact necessary source-mask compatibility table for coupled all-four rectangles.
function run(raw){
 const F=new Function(raw.slice(0,raw.indexOf("let lr="))+raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="))+"return {actionGeneral,orderedLeafCols,invariantGraphs,quarterPerms,degreeD,feasible,rank,mul,mv,eye};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],ac=F.actionGeneral(rows,16,[[4,0],[0,4]]);
 const ps=F.quarterPerms(rows,16,[[4,0],[0,4]])[0].pass,gs=F.invariantGraphs(rows,ps),all=[...gs],ALL=(1n<<BigInt(all.length))-1n;
 const acts=[...new Map([...ac.byMat.values()].flat(2).map(a=>[a.p.join(","),a])).values()],actId=new Map(acts.map((a,i)=>[a.p.join(","),i]));
 const groups=new Map(),byMat=new Map(),edge=Array.from({length:8},()=>Array(8).fill(-1));let ne=0;
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)edge[i][j]=edge[j][i]=ne++;
 all.forEach(([m,g],i)=>{let ids=g.ps.map(p=>actId.get(p.join(","))).sort((a,b)=>a-b),k=ids.join(","),reg=groups.get(k)||{ids,bits:0n,mats:new Map()};let bit=1n<<BigInt(i);reg.bits|=bit;reg.mats.set(g.mat,(reg.mats.get(g.mat)||0n)|bit);groups.set(k,reg);byMat.set(g.mat,(byMat.get(g.mat)||0n)|bit)});
 const list=[...groups.values()];
 function canonical(a,j){let idx=j===0?[4,5,6,7]:[0,1,2,3],min=Infinity;
  for(let f=0;f<16;f++){let q=[0,1,2,3];if(f&1)[q[0],q[1]]=[q[1],q[0]];if(f&2)[q[2],q[3]]=[q[3],q[2]];let t=idx.slice();if(f&4)[t[0],t[1]]=[t[1],t[0]];if(f&8)[t[2],t[3]]=[t[3],t[2]];let z=0;for(let i=0;i<4;i++)for(let k=0;k<4;k++)z+=((a[q[i]].v>>t[k])&1)*2**(4*i+k);min=Math.min(min,z)}
  let own=0;for(let i=0;i<4;i++)for(let k=0;k<4;k++)own+=((a[i].v>>idx[k])&1)*2**(4*i+k);return min===own;
 }
 const A=F.orderedLeafCols(rows,0,4).filter(a=>canonical(a,0)),B=F.orderedLeafCols(rows,1,4).filter(a=>canonical(a,1));if(A.length!==12||B.length!==12)throw Error("orbit count");
 function maskFor(cols,omit,act){
  let ids=cols.map((c,i)=>i).filter(i=>i!==omit&&!ac.extset.has(act.q[cols[i].v]));
  let used=new Set(),p=Array(8).fill(-1),maps=[];
  function dfs(){const i=ids.find(v=>!used.has(v));if(i===undefined){maps.push(p.slice());return}
   used.add(i);for(let j of ids){if(j!==i&&used.has(j))continue;if(act.q[cols[i].v]!==cols[j].v||act.q[cols[j].v]!==cols[i].v)continue;used.add(j);p[i]=j;p[j]=i;dfs();p[i]=p[j]=-1;if(j!==i)used.delete(j)}used.delete(i)
  }dfs();
  if(!maps.length)return 0n;
  if(ids.length<=1)return ALL;
  let pairs=maps.map(p=>ids.flatMap((i,a)=>ids.slice(a+1).map(j=>[edge[i][j],edge[p[i]][p[j]]]).filter(([a,b])=>a!==b)));
  if(pairs.some(a=>!a.length))return ALL;
  let bs=0n;all.forEach(([m],i)=>{if(pairs.some(a=>a.every(([x,y])=>(m>>x&1)===(m>>y&1))))bs|=1n<<BigInt(i)});return bs;
 }
 function side(cols){
   const cnt=new Map();for(let c of cols)cnt.set(c.v,(cnt.get(c.v)||0)+1);
   let opts=cols.map((t,omit)=>acts.map(act=>{
     const known=a=>(cnt.get(a)||0)-(a===t.v?1:0),q=act.q,eq=[],fix=[];
     for(let [a] of cnt){if(!known(a))continue;let b=q[a];if(b<0||!ac.extset.has(b)&&known(a)!==known(b))return null}
     for(let a of ac.ext){let b=q[a];if(b<0)fix.push([a,0]);else if(ac.extset.has(b)){if(b>=a)eq.push([a,b])}else fix.push([a,known(b)])}
     let cs={eq,fix};if(!F.feasible(ac.ext,[cs]))return null;
     let dk=[act.p.join(","),t.v,t.delta.join(",")].join("|"),d=ac.dp.get(dk);if(!d){d=F.degreeD(rows,act.p,t.v,t.delta);ac.dp.set(dk,d)}if(!d.size)return null;
     let bits=maskFor(cols,omit,act);return bits?{cs,d,bits}:null
   }));
   let result=[];
   for(let g of list){let choices=opts.map(os=>g.ids.map(i=>os[i]).filter(Boolean));if(choices.some(a=>!a.length)){result.push(0n);continue}choices.sort((a,b)=>a.length-b.length);
    let found=0n;
    function visit(i,cs,d,bits){bits&=~found;if(!bits)return;if(i===choices.length){found|=bits;return}
      for(let o of choices[i]){let b=bits&o.bits;if(!b)continue;let nd=d?[...d].filter(v=>o.d.has(v)):[...o.d];if(nd.length&&F.feasible(ac.ext,[...cs,o.cs]))visit(i+1,[...cs,o.cs],nd,b)}
    }visit(0,[],null,ALL);result.push(found)
   }return result
 }
 let passed=[],profiles=new Set(),configs=0,jointGraphs=0,configPass=0;
 for(let a of A)for(let b of B){configs++;let rc=[...a,...b],lc=rows.map((r,i)=>({v:rc.reduce((s,c,j)=>s+((c.v>>i&1)*2**j),0),j:i<4?0:1,delta:r}));let R=side(rc);if(!R.some(Boolean))continue;let L=side(lc);if(!L.some(Boolean))continue;let any=false;
  for(let i=0;i<list.length;i++)if(R[i])for(let j=0;j<list.length;j++)if(L[j]){
   if(!(R[i]&list[j].bits)||!(L[j]&list[i].bits))continue;
   for(let [r,rb] of list[i].mats)if(L[j]&rb)for(let [l,lb] of list[j].mats)if(R[i]&lb){profiles.add(l+"|"+r);any=true;jointGraphs++}
  }configPass+=+any;if(any)passed.push(rc.map(c=>c.v));
 }
 let rem=[];for(let key of profiles){let [L,R]=key.split("|").map(v=>v.split(",").map(Number));if(!L[1]&&!R[1])continue;let [a,b,c,d]=L,[e,f,g,k]=R,M=[[a,b,-2,0],[c,d,0,-2],[-2,0,e,f],[0,-2,g,k]],X=F.eye(4),powers=[];for(let i=0;i<4;i++){powers.push(X);X=F.mul(M,X)}
 if([0,1,2,3].every(i=>[i<2?2:0,i<2?3:1].every(j=>powers.some(X=>X[j][i]!==0))))rem.push(key)
 }if(configs!==144||configPass!==3||jointGraphs!==12232||list.length!==62||profiles.size!==36||rem.length!==28)throw Error('unexpected source-mask table');return {configs,configPass,passed,jointGraphs,groups:list.length,profiles:profiles.size,remaining:rem.length,rem:rem.sort()};
}

if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){const fs=require('node:fs'),path=require('node:path');console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,'fivec-paired-column-count-filter.js'),'utf8')),null,2))}
