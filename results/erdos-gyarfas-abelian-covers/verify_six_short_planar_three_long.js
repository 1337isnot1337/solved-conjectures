
const C=(A,k)=>k===0?[[]]:A.flatMap((v,i)=>C(A.slice(i+1),k-1).map(x=>[v,...x]));
const P=A=>A.length===0?[[]]:A.flatMap((v,i)=>P(A.filter((w,j)=>j!==i)).map(q=>[v,...q]));
const es=f=>f.map((v,i)=>[v,f[(i+1)%f.length]]);
const ek=(u,v)=>u<v?u+":"+v:v+":"+u;
const sums=[];
for(const z of [0,1]){
 const roots=[0,1,2,3,4,5],inter=new Set([...roots.slice(0,z),...roots.slice(3,6-z)]);
 const tri=C(roots,3).filter(T=>T.some(v=>v<3)&&T.some(v=>v>=3));
 const combos=C(tri,3).filter(T=>roots.every(u=>T.filter(t=>t.includes(u)).length===1+inter.has(u)));
 const ct={};let samples=[];const add=k=>ct[k]=(ct[k]??0)+1;
 for(const T of combos){
  const F=[];
  function emit(k,occ){
   if(k<3){
    const t=T[k],c=+(t.filter(u=>u>=3).length===1);
    const addOrd=6+k*2+c;
    const opts=[...roots.filter(u=>!t.includes(u)&&!inter.has(u)&&+(u>=3)===c),...occ.filter(u=>u%2===c),addOrd];
    for(const x of opts)for(const f of P([t[1],t[2],x]).map(o=>[t[0],...o])){
      const color=u=>u<6?+(u>=3):u%2;
      if(es(f).some(([u,v])=>color(u)===color(v)))continue;
      let ok=true;
      for(const g of F){
       const p=f.filter(v=>g.includes(v));
       if(p.length>2){ok=false;break;}
       if(p.length===2){
        const [a,b]=p;
        if(!es(f).some(([u,v])=>u===a&&v===b&&es(g).some(([s,t])=>s===b&&t===a))
          &&!es(f).some(([u,v])=>u===b&&v===a&&es(g).some(([s,t])=>s===a&&t===b))){ok=false;break;}
       }
      }
      if(!ok)continue;
      F.push(f);emit(k+1,x===addOrd?[...occ,x]:occ);F.pop();
    }
    return;
   }
   add('proper');
   const E=[...new Set(F.flatMap(es).map(([u,v])=>ek(u,v)))];
   const D={};for(const e of E){const[u,v]=e.split(":").map(Number);(D[u]??=[]).push(v);(D[v]??=[]).push(u);}
   if(Object.entries(D).some(([u,v])=>v.length>(u<6?4:3)))return;
   const opt=[];
   for(const u of roots){
    const turns=[];for(let j=0;j<3;j++){const f=F[j],i=f.indexOf(u);if(i>=0)turns.push([f[(i+3)%4],f[(i+1)%4],+T[j].includes(u)]);}
    if(inter.has(u)&&!turns[0].slice(0,2).some(w=>turns[1].slice(0,2).includes(w)))return;
    const N=D[u],full=[...N,...Array.from({length:4-N.length},(_,i)=>-1-i)];
    let L=new Map();
    for(const rot of P(full.slice(1)).map(p=>[full[0],...p])){
     if(turns.some(([v,w])=>rot[(rot.indexOf(v)+1)%4]!==w))continue;
     for(let h=0;h<4;h++){
      const b=inter.has(u)?[0,1,0,1]:[0,0,1,1];
      const m=Object.fromEntries(rot.map((v,j)=>[v,b[(j+h)%4]]));
      if(turns.some(([v,w,s])=>(m[v]^m[w])!==s))continue;
      L.set(JSON.stringify(N.map(v=>m[v])),m);
     }
    }
    if(!L.size)return;
    opt.push([...L.values()]);
   }
   add('rotation');
   let B=E.filter(e=>F.filter(f=>es(f).some(([u,v])=>ek(u,v)===e)).length===1);
   if(z===0){
     const o=Object.keys(D).filter(u=>u>=6).map(Number);
     if(o.length!==1 || D[o[0]].length!==3 || !D[o[0]].every(u=>inter.has(u)) || B.length!==6 || !B.every(e=>{const [u,v]=e.split(':').map(Number);return u<6&&v<6&&inter.has(u)!==inter.has(v);})){
        add('other-same');samples.push(F.map(x=>x.slice()));
     }else add('central-star');
   }else{
     if(B.some(e=>e.split(':').map(Number).every(u=>inter.has(u))))add('rim-two-interleavers');else{add('other-mixed');samples.push(F.map(x=>x.slice()));}
   }
  }
  emit(0,[]);
 }
 sums.push({z,ct,num:combos.length,samples});
}
const assert=require('node:assert/strict');
assert.deepEqual(sums,[
 {z:0,ct:{proper:456,rotation:12,'central-star':12},num:6,samples:[]},
 {z:1,ct:{proper:288,rotation:24,'rim-two-interleavers':24},num:12,samples:[]},
]);
for(const y of sums)console.log(JSON.stringify(y));
