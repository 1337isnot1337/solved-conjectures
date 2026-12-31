// Exact local necessary conditions for two opposite-endpoint neutral partners.
// Usage: node mixed-endpoint-neutral-partner-filter.js
// Uses only two actual tiny-omission matchings on their six forced survivor
// sites, not a search of parent graph orders or a sufficient extension test.
const sign = [1,-1,1,-1]; // y+,y-,z+,z-
const ps = [1,1,-1]; // fixed neutral column signs under z+ rotation
const permutations = a => a.length ? a.flatMap((v,i) =>
  permutations(a.filter((_,j)=>j!==i)).map(p=>[v,...p])) : [[]];
const perms = permutations([0,1,2]);
const cases=[];
for(const eps of [-1,1]) for(const edge of [0,1])
for(const r0 of [-1,0,1]) for(const r1 of [-1,0,1]) for(const r2 of [-1,0,1]) {
  const r=[r0,r1,r2]; // zero=outside core, otherwise w sign
  if(r.filter(Boolean).length!==2 || r.reduce((s,t,i)=>s+t*ps[i],0)!==0) continue;
  // exterior vertex has equal adjacency on each tiny signed pair;
  // its two bits are indexed by y and z.
  const external=r.indexOf(0);
  for(let bits=0;bits<4;bits++) for(let graph=0;graph<8;graph++) {
    const within=(i,j)=>i===j?0:(i<2)===(j<2)?edge:+(sign[i]!==sign[j]);
    const cross=(i,j)=>r[j] ? +(sign[i]*r[j]===(i<2?-1:-eps)) :
      (bits>>(i<2?0:1))&1;
    const onS=(i,j)=>i===j?0:(graph>>(i+j-1))&1;
    const T=[[0,1,3],[0,1,2]];
    const choices=T.map((t,h)=>perms.filter(p=>t.every((v,i)=>
      ps[p[i]]===(h===0?1:-1)*(v<2?eps*sign[v]:-sign[v])
    ) && t.every((v,i)=>t.every((u,j)=>
      within(v,u)===onS(p[i],p[j]) &&
      cross(v,p[j])===cross(u,p[i])
    ))));
    for(const p of choices[0]) for(const q of choices[1]) {
      // Relative full degree of partner s_j, measured from deg(y):
      // coefficient of delta=deg(z)-deg(y), plus degree correction.
      const rel=[p,q].map((m,h)=>{
        const v=h+2, a=[];
        T[h].forEach((u,i)=>{a[m[i]]=[+(u>=2),cross(v,m[i])-within(u,v)];});
        return a;
      });
      let delta=null,ok=true;
      for(let i=0;i<3;i++){
        const c=rel[0][i][0]-rel[1][i][0], d=rel[1][i][1]-rel[0][i][1];
        if(c===0){if(d!==0)ok=false;}
        else if(delta===null)delta=d/c;
        else if(delta!==d/c)ok=false;
      }
      const w=[0,1,2].filter(i=>r[i]!==0);
      if(!ok) continue;
      const eq=delta===null ?
        (rel[0][w[0]][0]===rel[0][w[1]][0] && rel[0][w[0]][1]===rel[0][w[1]][1]) :
        (rel[0][w[0]][0]*delta+rel[0][w[0]][1]===rel[0][w[1]][0]*delta+rel[0][w[1]][1]);
      cases.push({eps,edge,r,bits,graph,p,q,delta,equalOppositeDegrees:eq});
    }
  }
}
if(cases.length!==8 || cases.some(c=>c.r[2]!==0 || !c.equalOppositeDegrees ||
  c.edge!==(c.eps===-1?1:0))) throw new Error("unexpected necessary profile");
console.log(JSON.stringify(cases,null,2));
