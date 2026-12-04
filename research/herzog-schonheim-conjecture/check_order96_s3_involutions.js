// Replay: gap -q -b classify_order96_s3.g | node check_order96_s3_involutions.js
const raw=require("node:fs").readFileSync(0,"utf8");
const data=[...raw.matchAll(/P396\s*([\s\S]*?)(?=P396|COUNT)/g)].map(m=>JSON.parse(m[1]));
if(data.length!==161||data.some(g=>g[2].length!==1))throw Error("incomplete GAP stream");
const report=console.log;
function catalog(M){
 const n=M.length, bs=Array.from({length:n},(_,j)=>1n<<BigInt(j));
 const H=new Map([[1n,[[0],[]]]]);
 for(const [h,g] of H.values()){
  const hm=new Set(h);
  for(let x=1;x<n;x++)if(!hm.has(x)){
   const gs=[...g,x],list=[0];let set=1n;
   for(const a of list)for(const b of gs){const z=M[a][b];
    if(!(set&bs[z])){set|=bs[z];list.push(z);}
   }
   if(!H.has(set))H.set(set,[list,gs]);
  }
 }
 const cs={};
 for(const [h] of H.values()){
   const bucket=cs[n/h.length]??=new Set();
   for(let x=0;x<n;x++)bucket.add(h.reduce((s,y)=>s|bs[M[x][y]],0n));
 }
 return {n,H,cs,bs};
}


function table(perms){
 const n=perms[0].length,words=[[]],Q=[0];
 for(const h of Q)for(let j=0;j<perms.length;j++){
   const k=perms[j][h];
   if(!words[k]){words[k]=[...words[h],j];Q.push(k);}
 }
 if(Q.length!==n)throw Error("generators do not cover");
 return words.map((_,i)=>words.map(w=>w.reduce((h,j)=>perms[j][h],i)));
}
function geom(M){
 const {cs,bs}=catalog(M);
 const bits=m=>bs.map((b,i)=>m&b?i:-1).filter(i=>i>=0);
 const opts=Object.fromEntries(Object.keys(cs).map(h=>[h,[...cs[h]].map(m=>({m,at:bits(m),h:Number(h)}))]));
 return {opts,bs,bits};
}


const survives=[],excluded=[];
for(const [id,p,classes,anchors] of data){
 const M=table(p);
 for(let j=0;j<classes.length;j++){
 const C=classes[j], a=anchors[j];
 // A is the preimage of a subgroup of order 2. An involution above its
 // nonidentity point exists iff one exists above any transposition.
 const yes=C.some((c,i)=>c!==C[0]&&a[i]&&M[i][i]===0);
 (yes?survives:excluded).push([id,j]);
 }
}
report({survives,excluded});