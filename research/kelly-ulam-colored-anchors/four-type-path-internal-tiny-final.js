// Final two full-row internal-tiny path profiles.
// Reuses the exact 3+4+4 motion domain and the qualified eight-site table.
function run(raw,lowRaw){
 const low=new Function(lowRaw.slice(0,lowRaw.indexOf("function run(profiles)"))+"return low6();")();
 if(low.total!==480||low.motions.length!==192)throw Error("unexpected local motion domain");
 const pre=raw.slice(0,raw.indexOf("let lr=")),post=raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="));
 const F=new Function(pre+post+"return {actionGeneral,feasibleSide,orderedLeafCols};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]];
 const ac=F.actionGeneral(rows,16,[[4,0],[0,4]]);
 const internal=[204,51].map((v,i)=>({j:0,delta:i===0?[1,1]:[-1,-1],v}));
 const result=[];
 for(const [eps,mat] of [[1,"0,1,1,-2"],[-1,"-1,-1,-1,1"]]){
   // In local order z4,w4,y2,passive, the original unseen line is y+eps*w.
   const phi=[0,0,0,0,eps,eps,-eps,-eps,1,-1,0];
   const squareSurvivors=low.motions.filter(m=>low.passes(m.K,phi)).length;
   const configs=F.orderedLeafCols(rows,0,4);
   let pairedSurvivors=0;
   for(const e of configs){
     const rc=[...internal,...e.map(c=>({...c,j:1}))];
     if(F.feasibleSide(ac,mat,rc,[true,true]))pairedSurvivors++;
   }
   result.push({eps,mat,motions:low.total,rankAtMostTwo:low.motions.length,squareSurvivors,configs:configs.length,pairedSurvivors});
 }
 if(result.some(x=>x.squareSurvivors||x.configs!==90||x.pairedSurvivors))throw Error("unexpected internal-tiny remainder");
 return result;
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const read=f=>fs.readFileSync(path.join(__dirname,f),"utf8");
 console.log(JSON.stringify(run(read("fivec-paired-column-count-filter.js"),read("four-cycle-mixed-eight-closure.js")),null,2));
}
