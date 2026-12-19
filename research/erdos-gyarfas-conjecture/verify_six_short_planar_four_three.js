
const C=(A,k)=>k===0?[[]]:A.flatMap((v,i)=>C(A.slice(i+1),k-1).map(x=>[v,...x]));
const P=A=>A.length===0?[[]]:A.flatMap((v,i)=>P(A.filter((w,j)=>j!==i)).map(q=>[v,...q]));
const es=f=>f.map((v,i)=>[v,f[(i+1)%f.length]]);
const ek=(u,v)=>u<v?u+":"+v:v+":"+u;
const R=[0,1,2,3,4,5],color=u=>u<6?+(u>=3):u%2;
for(const z of [1,2]){
 const I=new Set([...R.slice(0,z),...R.slice(3,7-z)]);
 const faces=[];let stats={};const add=k=>stats[k]=(stats[k]??0)+1;
 const samples={};
 const triples=C(R,3),quads=C(R,4);
 for(const A of quads)for(const [B,C] of (()=>{let L=[];for(let i=0;i<triples.length;i++)for(let j=i+1;j<triples.length;j++)L.push([triples[i],triples[j]]);return L;})()){
  const Ts=[A,B,C]; if(!R.every(u=>Ts.filter(t=>t.includes(u)).length===1+I.has(u)))continue;
  if(Ts.some((t,i)=>Ts.some((s,j)=>i<j&&t.filter(v=>s.includes(v)).length>2)))continue;
  add('multiplicities');
  function setup(fno,known){
   if(fno<3){
    const t=Ts[fno],l=fno===0?6:4;
    const free=Array.from({length:l-t.length},(_,j)=>j);
    const known0=known.slice();
    function append(i,found,used){
     if(i!==free.length){
      for(const x of [...R.filter(u=>!I.has(u)),...used,20+fno*4+2*i,21+fno*4+2*i])if(!t.includes(x)&&!found.includes(x)){
       append(i+1,[...found,x],!used.includes(x)&&x>=20?[...used,x]:used);
      }
      return;
     }
     if([...t,...found].filter(v=>color(v)).length!==l/2)return;
     // Canonical naming: equal colors in two fresh positions have their first occurrence by index.
     // Duplicates of the resulting oriented face do not affect coverage.
     const seen=new Set();
     for(const q of P([...t.slice(1),...found])){
      const f=[t[0],...q],key=f.join(',');if(seen.has(key))continue;seen.add(key);
      const ee=es(f);if(ee.some(([u,v])=>color(u)===color(v)))continue;
      if(faces.some(g=>{
       const p=f.filter(v=>g.includes(v));
       return p.length>2||(p.length===2&&!ee.some(([u,v])=>p.includes(u)&&p.includes(v)&&es(g).some(([a,b])=>a===v&&b===u)));
      }))continue;
      faces.push(f);setup(fno+1,used);faces.pop();
     }
    }
    append(0,[],known0);return;
   }
   add('proper');const E=[...new Set(faces.flatMap(es).map(([u,v])=>ek(u,v)))];
   const D={};for(const e of E){const[u,v]=e.split(":").map(Number);(D[u]??=[]).push(v);(D[v]??=[]).push(u);}
   if(Object.entries(D).some(([u,v])=>v.length>(u<6?4:3)))return;
   const all=[];
   for(const u of R){
    const turn=[];for(let j=0;j<3;j++){const f=faces[j],i=f.indexOf(u);if(i>=0)turn.push([f[(i+f.length-1)%f.length],f[(i+1)%f.length],+Ts[j].includes(u)]);}
    if(I.has(u)&&!turn[0].slice(0,2).some(w=>turn[1].slice(0,2).includes(w)))return;
    const N=D[u],full=[...N,...Array.from({length:4-N.length},(_,i)=>-1-i)];
    const L=new Map();
    for(const rot of P(full.slice(1)).map(p=>[full[0],...p])){
     if(turn.some(([v,w])=>rot[(rot.indexOf(v)+1)%4]!==w))continue;
     for(let h=0;h<4;h++){
      const b=I.has(u)?[0,1,0,1]:[0,0,1,1];
      const m=Object.fromEntries(rot.map((v,j)=>[v,b[(j+h)%4]]));
      if(turn.some(([v,w,s])=>(m[v]^m[w])!==s))continue;
      if(m[N[0]]!==0)continue; // the leaves may be swapped independently at every root
      L.set(JSON.stringify(N.map(v=>m[v])),m);
     }
    }
    if(!L.size)return;all.push([...L.values()]);
   }
   add('rotation');
   const intBad=E.some(e=>e.split(':').map(Number).every(u=>I.has(u))&&faces.filter(f=>es(f).some(([u,v])=>ek(u,v)===e)).length===1);
   if(intBad){add('unpaired-edge');return;}
   let M=[];
   function test(k){
     if(k<6){for(const a of all[k]){M.push(a);test(k+1);M.pop();}return;}
     const a={};const link=(u,v)=>{(a[u]??=[]).push(v);(a[v]??=[]).push(u)};
     for(let u=0;u<6;u++){link(100+3*u,101+3*u);link(101+3*u,102+3*u);}
     for(const e of E){const[u,v]=e.split(':').map(Number);link(u<6?100+3*u+2*M[u][v]:u,v<6?100+3*v+2*M[v][u]:v);}
     function go(p){for(const w of a[p.at(-1)]){if(w===p[0]&&[4,8,16].includes(p.length))return true;if(w>p[0]&&!p.includes(w)&&p.length<16&&go([...p,w]))return true;}return false;}
     add('exact-signs');
     if(Object.keys(a).some(u=>go([+u]))){add('cycle');return;}
     add('residual');

     const F0=[[0,3,6,4,1,7],[0,8,2,3],[1,4,9,5]], col0=[0,0,0,1,1,1,0,1,1,0];
     const Q0=[{3:0,8:1,7:1},{4:0,7:1,5:1},{8:0,3:1},{0:0,6:1,2:1},{6:0,1:1,9:0},{9:0,1:1}];
     const J0=new Set([0,1,3,4]);const ord=Object.keys(D).filter(x=>x>=6).map(Number);
     const cyc=f=>f.map((_,i)=>f.slice(i).concat(f.slice(0,i)).join(',')).sort()[0];
     const target=F0.map(cyc).sort().join(';');
     let iso=false;
     for(const p of P(R)) {
       if(R.some(x=>I.has(x)!==J0.has(p[x])))continue;
       const s=+(color(0)!==col0[p[0]]);
       if(R.some(x=>(color(x)^s)!==col0[p[x]]))continue;
       for(const q of P([6,7,8,9])){
        if(ord.length!==4||ord.some((x,i)=>(color(x)^s)!==col0[q[i]]))continue;
        const pmap=Object.fromEntries([...R.map(x=>[x,p[x]]),...ord.map((x,i)=>[x,q[i]])]);
        const fm=faces.map(f=>f.map(u=>pmap[u]));
        if(fm.map(cyc).sort().join(';')!==target&&fm.map(g=>cyc(g.slice().reverse())).sort().join(';')!==target)continue;
        if(R.some(u=>new Set(D[u].map(v=>M[u][v]^Q0[pmap[u]][pmap[v]])).size!==1))continue;
        iso=true;break;
       }
       if(iso)break;
     }
     if(!iso)throw Error('noncanonical survivor '+JSON.stringify([faces,Ts,M,D]));
     add('canonical');

     const kind=faces.map(f=>f.map(v=>v<6?(I.has(v)?'I':'N'):'o').join('')).join(';');
     samples[kind]??=[faces.map(v=>v.slice()),Ts,M.slice()];
   }test(0);
  }setup(0,[]);
 }
 const exp=z===1?{multiplicities:36,proper:1848,rotation:216,'unpaired-edge':216}:{multiplicities:36,proper:1632,rotation:224,'unpaired-edge':192,'exact-signs':32,cycle:16,residual:16,canonical:16};
 require('node:assert/strict').deepEqual(stats,exp);console.log(JSON.stringify({z,stats}));
}
