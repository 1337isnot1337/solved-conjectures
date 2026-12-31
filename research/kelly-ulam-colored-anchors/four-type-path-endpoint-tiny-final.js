// Final tiny-endpoint versus eight profile exclusion.
// Input: exact reverse filter output (66 profiles including 48 in this orientation).
function run(input,raw,lowRaw){
 const low=new Function(lowRaw.slice(0,lowRaw.indexOf("function run(profiles)"))+"return low6();")();
 if(low.total!==480||low.motions.length!==192)throw Error("unexpected local motion domain");
 const pre=raw.slice(0,raw.indexOf("let lr=")),post=raw.slice(raw.indexOf("function leafConfigs"),raw.indexOf("let acR="));
 const F=new Function(pre+post+"return {actionGeneral,feasibleSide,orderedLeafCols,mul,dot};")();
 const rows=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]];
 const ac=F.actionGeneral(rows,16,[[4,0],[0,4]]);
 const internal=[204,204,51,51].map((v,i)=>({j:0,delta:i<2?[1,1]:[-1,-1],v}));
 const profiles=input.survivors.filter(x=>x.m===4&&x.n===2&&x.p===4&&x.q===4),high=[],lowRows=[];
 if(profiles.length!==48)throw Error("unexpected endpoint-tiny tuples");
 for(const t of profiles){
   const [a,b,c,d]=t.L,[e,f,g,k]=t.R;
   if(!t.full.every(Boolean))throw Error("unexpected partial row");
   if(t.miss[0]===2){
     if(Math.abs(b)!==1||c!==2*b||t.miss.join("")!=="2000"||t.roots!==4)
       throw Error("unexpected high geometry");
     high.push(t);continue;
   }
   if(t.miss[0]!==1||t.miss[1]>1)throw Error("unqualified source visibility");
   const A=[[a,b,-2,-2],[c,d,-2,0],[-2,-1,e,f],[-2,0,g,k]];
   let P=A,rr=[];
   for(let j=1;j<=3;j++){rr.push(P[0].slice(1));P=F.mul(P,A)}
   let vv;
   for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
     const [a,b,c]=rr[i],[d,e,f]=rr[j],v=[b*f-c*e,c*d-a*f,a*e-b*d];
     if(v.some(Boolean))vv=v;
   }
   if(!vv||rr.some(z=>F.dot(z,vv)))throw Error("unseen kernel");
   const [x,z,w]=vv,phi=[z,z,-z,-z,w,w,-w,-w,x,-x,0];
   if(!x||(!z&&!w))throw Error("missing source or target projection");
   const squareSurvivors=low.motions.filter(m=>low.passes(m.K,phi)).length;
   const configs=F.orderedLeafCols(rows,0,2);
   let pairedSurvivors=0;
   for(const e of configs){
     const rc=[...internal,...e.map(c=>({...c,j:1}))];
     if(F.feasibleSide(ac,t.R.join(","),rc,[true,true]))pairedSurvivors++;
   }
   lowRows.push({L:t.L,R:t.R,miss:t.miss,unseen:vv,squareSurvivors,configs:configs.length,pairedSurvivors});
 }
 if(high.length!==4||lowRows.length!==44||lowRows.some(x=>x.squareSurvivors||x.configs!==6||x.pairedSurvivors))throw Error("unexpected final profile count");
 return {total:profiles.length,lowCount:lowRows.length,highCount:high.length,localMotions:low.total,rankAtMostTwo:low.motions.length,lowRows,high};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const read=f=>fs.readFileSync(path.join(__dirname,f),"utf8");
 const raw=read("fivec-paired-column-count-filter.js");
 const prior=require("./four-type-path-paired-profile-filter.js")(raw);
 const reverse=require("./four-type-path-reverse-profile-filter.js")(prior);
 console.log(JSON.stringify(run(reverse,raw,read("four-cycle-mixed-eight-closure.js")),null,2));
}
