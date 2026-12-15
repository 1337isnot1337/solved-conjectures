"use strict";
const assert = require("node:assert/strict");
let checked = 0, unique = 0, merges = 0;
for (let p = 1; p <= 3; ++p) {
  const n = 2*p, optional = [];
  for(let a=0;a<n;++a) for(let b=a+1;b<n;++b)
    if((a^b)!==1) optional.push([a,b]);
  for(let bits=0;bits<(1<<optional.length);++bits) {
    const adj = Array(n).fill(0);
    const mark = (a,b) => { adj[a] |= 1<<b; adj[b] |= 1<<a; };
    for(let a=0;a<n;a+=2) mark(a,a+1);
    optional.forEach(([a,b],i)=>{if(bits&(1<<i)) mark(a,b);});
    const fixed = Array.from({length:n},(_,i)=>i^1);
    const full = (1<<n)-1;
    function find(mask,mate,changed) {
      if(!mask) return changed ? mate : null;
      const a=31-Math.clz32(mask&-mask);
      for(let b=a+1;b<n;++b) if((mask&(1<<b))&&(adj[a]&(1<<b))) {
        const next=[...mate]; next[a]=b; next[b]=a;
        const found=find(mask^((1<<a)|(1<<b)),next,changed||(b!==fixed[a]));
        if(found) return found;
      }
      return null;
    }
    const other=find(full,Array(n).fill(-1),false);
    if(!other) {
      let alpha=0;
      for(let s=0;s<=full;++s) {
        let independent=true,k=0;
        for(let a=0;a<n;++a) if(s&(1<<a)) { ++k; if(adj[a]&s) independent=false; }
        if(independent) alpha=Math.max(alpha,k);
      }
      assert(2*alpha>=p+1);
      ++unique;
    } else {
      const seen=new Set();
      for(let a=0;a<n;++a) if(other[a]!==fixed[a]&&!seen.has(a)) {
        let b=a,len=0;
        do {
          assert(!seen.has(b)); seen.add(b); seen.add(fixed[b]);
          const next=other[fixed[b]];
          assert(next!==b); b=next; ++len;
        } while(b!==a);
        assert(len>=2 && len<=p);
        const walk=[];
        // Each parity vertex has two physical vertices. Choose asymmetric real
        // endpoints across each visited square and use the 3-edge square path.
        let even=a;
        do {
          const block=Math.floor(even/2), inParity=even%2, outParity=1-inParity;
          const base=4*block;
          walk.push(base+inParity,base+outParity,base+inParity+2,base+outParity+2);
          even=other[fixed[even]];
        } while(even!==a);
        assert(walk.length===4*len && new Set(walk).size===walk.length);
        for(let i=0;i<walk.length;++i) {
          const u=walk[i],v=walk[(i+1)%walk.length];
          if(Math.floor(u/4)===Math.floor(v/4)) assert((u%2)!==(v%2));
          else assert((adj[2*Math.floor(u/4)+(u%2)] & (1<<(2*Math.floor(v/4)+(v%2))))!==0);
        }
        ++merges;
      }
    }
    ++checked;
  }
}
console.log("Alternating factor quotients: "+checked+" exact quotients, "+
  unique+" unique matchings, "+merges+" reconstructed square splices.");
