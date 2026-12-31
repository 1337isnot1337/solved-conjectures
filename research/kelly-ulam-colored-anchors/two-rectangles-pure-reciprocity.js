function run(raw){
 const F=new Function(raw.slice(0,raw.indexOf("let lr="))+raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="))+"return {actionGeneral,degreeD};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],ac=F.actionGeneral(rows,16,[[4,0],[0,4]]),ws=[12,12,3,3,192,192,48,48],acts=[...new Map([...ac.byMat.values()].flat(2).map(a=>[a.p.join(","),a])).values()];
 const ctr={records:0,optionChecks:0,commonD:0,pureCalls:0,pureGood:0,mixedGood:0};
 const dsets=ws.map((v,i)=>new Set(acts.flatMap(a=>[...F.degreeD(rows,a.p,v,rows[i])]))),ds=[...dsets[0]].filter(d=>dsets.every(s=>s.has(d)));ctr.commonD=ds.length;
 const pure=p=>p.every((j,i)=>(i<4)===(j<4)),cross=p=>p.every((j,i)=>(i<4)!==(j<4)),inv=p=>p.map((_,i)=>p.indexOf(i)),cycles=p=>{let out=[],seen=new Set();for(let i=0;i<8;i++)if(!seen.has(i)){let c=[];for(let j=i;!seen.has(j);j=p[j]){seen.add(j);c.push(j)}out.push(c)}return out};
 for(let d of ds){let vv=d.split(",").map(Number),lo=vv.map((x,i)=>x===0?i:-1).filter(i=>i>=0);
   if(lo.length!==2||vv.filter(x=>x===1).length!==6||lo.some(i=>i>>2!==lo[0]>>2))throw Error("degree pattern");
   let type=lo[0]>>2;for(let i=0;i<8;i++)for(let a of acts)if(F.degreeD(rows,a.p,ws[i],rows[i]).has(d)){
     ctr.pureCalls++;let own=(i>>2)===type;if(own){if(!pure(a.p))throw Error("pure");ctr.pureGood++}else {if(!cross(a.p))throw Error("mixed");ctr.mixedGood++}
     for(let c of cycles(a.p)){if(c.length!==4)throw Error("cycle length");
       if(pure(a.p)){let axis=c[0]>>2;if(!c.every((j,k)=>rows[j][axis]===-rows[c[(k+2)%4]][axis]))throw Error("opposite signs")}
       else if(c.filter(j=>j<4).length!==2)throw Error("mixed cycle");
     }
   }
 }
 const records=new Map();for(let [mat,graphs] of ac.byMat)if(mat.split(",")[1]!=="0")for(let g of graphs){
   let opts=ws.map((v,i)=>g.flatMap(a=>[...F.degreeD(rows,a.p,v,rows[i])].map(d=>[a,d]))),ds=[...new Set(opts[0].map(([a,d])=>d))].filter(d=>opts.every(o=>o.some(([a,k])=>k===d)));
   for(let d of ds){let os=opts.map(o=>o.filter(([a,k])=>k===d).map(([a])=>a)),k=os.map(a=>a.map(o=>o.p.join(",")).sort().join(";")).join("|");records.set(k,os)}
 }
 for(let os of records.values()){
   ctr.records++;let p=os.map(x=>{if(x.length!==1)throw Error("nonunique action");return x[0].p});
   for(let j of [0,2,4,6]){if(p[j].join()!==p[j+1].join())throw Error("same sign");if(j%4===0&&inv(p[j]).join()!==p[j+2].join())throw Error("opposite sign inverse")}
   if(pure(p[0])===pure(p[4])||!(pure(p[0])||cross(p[0]))||!(pure(p[4])||cross(p[4])))throw Error("pure/mixed types");
   let e0=os[0][0].q[ws[0]],e1=os[0][0].q[ws[2]],eA=os[0][0].q[ws[4]],eB=os[0][0].q[ws[6]];
   if(new Set([e0,e1,eA,eB]).size!==4||![e0,e1,eA,eB].every(w=>ac.extset.has(w)))throw Error("neutral labels");
   for(let v=0;v<8;v++)for(let i=0;i<8;i++)if(i!==v){
     let expected=(i>>2)===(v>>2)?((i>>1)===(v>>1)?e0:e1):(((i>>1)%2)==((v>>1)%2)?eA:eB);
     if(os[v][0].q[ws[i]]!==expected)throw Error("word pattern");ctr.optionChecks++
   }
 }
 if(ctr.records!==32||ctr.optionChecks!==1792||ctr.commonD!==8||ctr.pureCalls!==256||ctr.pureGood!==128||ctr.mixedGood!==128)throw Error("unexpected pure reciprocity certificate");
 return ctr;
}
if(typeof module!=='undefined')module.exports=run;
if(typeof require!=='undefined'&&require.main===module){const fs=require('node:fs'),path=require('node:path');console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,'fivec-paired-column-count-filter.js'),'utf8')),null,2))}
