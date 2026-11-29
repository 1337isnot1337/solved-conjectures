/* Run: node verify_bridge_pairings.js. Tests, not a substitute for the proof. */
"use strict";
const check = (a,b) => { if (a!==b) throw Error(JSON.stringify([a,b])); };
const memo = new Map();
// Cost of an isolated endpoint word, evaluated directly.
function cost(a,b,j) {
  const u = j + (a===0) + (b===0);
  return u ? 2*(u-1) + (a===2) + (b===2) : 0;
}
function star(cs,r,b) {
  const key = [cs.join(),r,b].join(";");
  if (memo.has(key)) return memo.get(key);
  const i=cs.findIndex(x=>x);
  if(i<0) return r ? Infinity : 0;
  const c=cs.slice(); c[i]--;
  let z=Infinity;
  for(let j=i;j<3;j++) if(c[j]){
    c[j]--;
    for(let t=0;t<=Math.min(b,r);t++)
      z=Math.min(z,cost(i,j,t)+star(c,r-t,b));
    c[j]++;
  }
  memo.set(key,z); return z;
}
let stars=0;
for(let n=2;n<=20;n+=2) for(let u=0;u<=n;u++)
  for(let o=0;o<=n-u;o++) for(let b=1;b<=3;b++)
    for(let r=0;r<=n*b/2;r++) {
      check(star([u,o,n-u-o],r,b),Math.max(0,u+2*r-o));
      stars++;
    }
const reward=(a,b,active)=>active*(((a>>1)===1)+((b>>1)===1));
/* States t = 2*label + mark-bit. U=0, O=1, E=2. */
function solve(g,label,m) {
  function rec(v,p){
    let states=new Map([["0,0,0,0,0,0",0]]);
    const merge = row => {
      const next=new Map();
      for(const [key,val] of states) for(let i=0;i<6;i++) if(isFinite(row[i])){
        const c=key.split(",").map(Number); c[i]++;
        const k=c.join(), n=val+row[i];
        next.set(k,Math.max(next.get(k)??-Infinity,n));
      }
      states=next;
    };
    for(const w of g[v]) if(w!==p) merge(rec(w,v));
    if(g[v].length%2) {
      const t=Array(6).fill(-Infinity); t[2*label[v]]=0; merge(t);
    }
    const pm=new Map();
    const pair=(c,r)=>{
      const k=[c.join(),r].join(";");
      if(pm.has(k)) return pm.get(k);
      const i=c.findIndex(x=>x);
      if(i<0) return r ? -Infinity : 0;
      let z=-Infinity; c[i]--;
      for(let j=i;j<6;j++) if(c[j]){
        c[j]--;
        for(let s=0;s<=r;s++)
          z=Math.max(z,reward(i,j,Boolean(i<2||j<2||(i&1)||(j&1)||s))+pair(c,r-s));
        c[j]++;
      }
      c[i]++; pm.set(k,z); return z;
    };
    const ans=Array(6).fill(-Infinity);
    let root=-Infinity;
    for(const [k,val] of states) {
      const c=k.split(",").map(Number);
      if(p===-1) root=Math.max(root,val+pair(c,m[v]));
      else for(let i=0;i<6;i++) if(c[i]){
        c[i]--;
        for(let s=0;s<=m[v];s++){
          const j=i|Number(s>0);
          ans[j]=Math.max(ans[j],val+pair(c,m[v]-s));
        }
        c[i]++;
      }
    }
    return p===-1 ? root:ans;
  }
  return m.reduce((a,b)=>a+2*b,0)+
    g.reduce((a,edges,v)=>a+Number(edges.length%2&&label[v]===0),0)-rec(0,-1);
}
// Independent exhaustive enumeration, tracing all finalized paths before allocating marks.
function brute(g,labels,marks){
  const n=g.length, move=g.map(()=>new Map()), pend=g.map(a=>a.length%2);
  let best=Infinity;
  const matching=(a,fn,doit)=>{
    if(!a.length){doit();return;}
    for(let j=1;j<a.length;j++) {
      fn(a[0],a[j]);
      matching(a.slice(1,j).concat(a.slice(j+1)),fn,doit);
    }
  };
  function rec(v){
    if(v<n){
      matching([...g[v],...(pend[v]?[-1]:[])],(a,b)=>{
        move[v].set(a,b);move[v].set(b,a);
      },()=>rec(v+1));
      return;
    }
    const seen=new Set(), paths=[], hosts=g.map(()=>[]);
    for(let t=0;t<n;t++) if(pend[t]&&!seen.has(t)){
      seen.add(t);
      let a=-1,b=t;
      const route=[b];
      while(move[b].get(a)!==-1){
        [a,b]=[b,move[b].get(a)];
        route.push(b);
      }
      seen.add(b);
      for(const x of route) hosts[x].push(paths.length);
      paths.push([labels[t],labels[b]]);
    }
    const todo=marks.flatMap((k,v)=>Array(k).fill(v));
    const sizes=paths.map(()=>0);
    function place(i){
      if(i===todo.length){
        best=Math.min(best,paths.reduce((s,[a,b],j)=>s+cost(a,b,sizes[j]),0));
      } else for(const h of hosts[todo[i]]){
        sizes[h]++;place(i+1);sizes[h]--;
      }
    }
    place(0);
  }
  rec(0);return best;
}
let seed=2601131;
const rnd=d=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%d;
for(let test=0;test<1600;test++){
  const n=2+rnd(9),g=Array.from({length:n},()=>[]);
  for(let v=1;v<n;v++){const p=rnd(v);g[p].push(v);g[v].push(p);}
  const labels=g.map(()=>rnd(3)),marks=g.map(()=>0);
  for(let i=rnd(6);i>0;i--) marks[rnd(n)]++;
  check(solve(g,labels,marks),brute(g,labels,marks));
}
const cutTree=[[1,2,3],[0,4,5],[0],[0],[1],[1]];
const cutLabels=[1,2,1,1,2,2], cutMarks=[0,2,0,0,0,0];
check(solve(cutTree,cutLabels,cutMarks),3);
check(brute(cutTree,cutLabels,cutMarks),3);
console.log(stars+" star profiles with uniform capacities and 1600 marked-tree profiles passed.");
