// Run: gap -q -b classify_order96_s4.g | node check_order96_s4_thirds.js
const raw=require("node:fs").readFileSync(0,"utf8");
const data=[...raw.matchAll(/HS96\s*([\s\S]*?)(?=HS96|COUNT)/g)].map(m=>JSON.parse(m[1]));
if(data.length!==17||data.reduce((a,g)=>a+g[2].length,0)!==19)throw Error("incomplete GAP stream");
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


const isolation={};
const signatures={without:new Set(),with:new Set()};
for(const [id,p,classes,A0] of data){
 const M=table(p),{opts,bs,bits}=geom(M);
 for(let i=0;i<classes.length;i++){
 const C=classes[i], A=A0[i].reduce((s,b,j)=>s|(b?bs[j]:0n),0n);
 const o=(h,F)=>(opts[h]??[]).filter(c=>!(c.m&F));
 const maps=bits(A).flatMap(i=>bits(A).map(j=>bs.map((_,k)=>bs[M[M[i][k]][j]])));
 const rank=(m,x)=>x.at.reduce((s,k)=>s|m[k],0n);
 const choose=(h,F,S)=>o(h,F).filter(x=>S.every(m=>rank(m,x)>=x.m)).map(x=>[x,S.filter(m=>rank(m,x)===x.m)]);
 const r={4:new Map(),8:new Map()};
 for(const [E,s1] of choose(6,A,maps))for(const [F,s2] of choose(8,A|E.m,s1)){
  const h=24/new Set(F.at.map(a=>C[a])).size;
  if(h!==4&&h!==8)continue;
  const U=A|E.m|F.m;
  for(const [G,s3] of choose(16,U,s2))for(const [J,s4] of choose(32,U|G.m,s3)){
   const P=U|G.m|J.m;
   for(const [X,s5] of choose(6,P,s4)) // 18 is not universal; record but do not occupy its mask.
    for(const [Y,s6] of choose(12,P|X.m,s5))for(const [Z,s7] of choose(24,P|X.m|Y.m,s6)){
     const Q=P|Y.m|Z.m;
     const S=[...(h===4?[0n]:[]),...choose(48,Q|X.m,s7).map(x=>x[0].m)];
     for(const R of S){
       const os=[6,12,24,32,48,96].map(d=>{
         const a=o(d,Q|R);return a.length>0?(a.some(c=>!(c.m&X.m))?1:3):0;
       });
       const s=os.join("");
       if(o(6,Q|R).length!==1||o(6,Q|R)[0].m!==X.m)throw Error("index-six projection not unique");
       if(!(R?["333111","333011","333311"]:["331111"]).includes(s))throw Error("unexpected index signature "+s);
       signatures[R?"with":"without"].add(s);
       const avail=[6,12,24,32,48].flatMap(d=>o(d,Q|R));
       const isolated=bs.filter(b=>!(b&(Q|R|X.m))&&!avail.some(c=>c.m&b)).length;
       const k=[R?"48":"no48",s,isolated].join("/");
       isolation[k]=(isolation[k]??0)+1;
       r[h].set(s,(r[h].get(s)??0)+1);
     }
   }
  }
 }
 // Exhaust all quotient kernels, even if a group yields no anchor placements.
 }
}
report({without:[...signatures.without].sort(),with:[...signatures.with].sort(),isolation});
