// Exact coefficient-domain reduction after the qualified eight-site filter.
function reduce(input){
 const mixed=input.survivors.filter(x=>x.m!==x.n),flags=[],out=[];
 if(mixed.length!==196)throw Error("unexpected input profile count");
 for(const x of mixed){
   // z is incident to the large type in either profile. w is incident
   // if internal is large, or its 'full' rational row is nonzero on both.
   if(!(x.miss[2]<=1 || (x.miss[3]<=1&&(x.m===4||x.full[3]))))
     throw Error("no verified reverse low changed-row omission");
   if(![0,-1].includes(x.m===2?x.L[3]:x.L[0]))continue;
   flags.push(x);
   // Large endpoint, tiny internal: two low reverse omissions of both
   // R directions with nonzero rational row on the large endpoint fail
   // the common neutral partner multiplicity bound.
   if(x.m===2&&x.full[3]&&x.miss[2]<=1&&x.miss[3]<=1)continue;
   out.push(x);
 }
 const count=arr=>[2,4].map(m=>arr.filter(x=>x.m===m).length);
 if(count(flags).join()!=="48,48"||count(out).join()!=="18,48")
   throw Error("unexpected reverse profile counts");
 return {before:count(mixed),flags:count(flags),after:count(out),survivors:out};
}
if(typeof module!=="undefined")module.exports=reduce;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const run=require("./four-type-path-paired-profile-filter.js");
 const result=run(fs.readFileSync(path.join(__dirname,"fivec-paired-column-count-filter.js"),"utf8"));
 console.log(JSON.stringify(reduce(result),null,2));
}
