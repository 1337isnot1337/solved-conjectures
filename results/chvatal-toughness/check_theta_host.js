'use strict';
const assert = require('node:assert/strict');
let profiles=0, releasePairs=0, masks=0, neither=0, one=0, both=0,
    bothNoPole=0, shapes=0, oneGroup=0, twoGroup=0;
function* sortedParts(min,n,budget) {
  if (!n) {yield []; return;}
  for(let j=min;j<=Math.min(5,Math.floor(budget/n));++j)
    for(const tail of sortedParts(j,n-1,budget-j)) yield [j,...tail];
}
for(let d=0;d<=1;++d) for(let m=3;m<=6;++m)
for(const channels of sortedParts(1,m-d,11)) {
  if(d) channels.unshift(0);
  let n=2;
  const edges=[], paths=[];
  channels.forEach((len,c)=>{
    const q=[0]; for(let j=0;j<len;++j) q.push(n++); q.push(1); paths.push(q);
    for(let j=1;j<q.length;++j) edges.push([q[j-1],q[j],c]);
  });
  const J=n-2,p=m-d;
  const mid=edges.filter(([a,b])=>a>=2&&b>=2);
  assert.equal(mid.length,J-p);
  ++profiles;
  for(let i=0;i<edges.length;++i) for(let j=i+1;j<edges.length;++j) {
    let reached=1, old;
    do { old=reached;
      for(let f=0;f<edges.length;++f) if(f!==i&&f!==j) {
        const [x,y]=edges[f], bits=(1<<x)|(1<<y);
        if(reached&bits) reached|=bits;
      }
    } while(old!==reached);
    assert.equal(reached===(1<<n)-1,edges[i][2]!==edges[j][2]);
    ++releasePairs;
  }
  for(let mask=1;mask<(1<<n)-1;++mask) {
    const has=v=>!!(mask&(1<<v));
    const r=Number(has(0))+Number(has(1));
    let k=0,s=0,rho=0;
    for(const q of paths) {
      let touched=false, inside=false;
      for(const v of q.slice(1,-1)) {
        if(has(v)) {++k; touched=true; inside=false;}
        else if(!inside) {++rho; inside=true;}
      }
      if(touched) ++s;
    }
    const dK=2*k+r*m;
    const minT=Math.ceil((J+2)/2), maxT=Math.floor(dK/2);
    if(minT>maxT) continue;
    const covers=[0,1].map(a=>has(a)||edges.some(([x,y])=>(x===a&&has(y))||(y===a&&has(x))));
    const away=edges.filter(([x,y])=>!has(x)&&!has(y));
    const freeMid=away.filter(([x,y])=>x>=2&&y>=2).length;
    assert.equal(freeMid,J-k-rho); ++masks;
    if(!covers[0]&&!covers[1]) {
      ++neither; assert(k>=maxT); assert(rho>=p+s); assert(edges.length-away.length>=k+s);
      assert(minT-(J-k-p-s)>=p+s+2);
    } else if(covers[0]!==covers[1]) {
      ++one; assert(rho>=p);
      if(r===0) assert(p+freeMid<minT);
      else {assert(edges.length-away.length>=m+k); assert(1+freeMid<minT);}
    } else {
      ++both;
      if(r===0) {++bothNoPole;assert(freeMid<minT);}
    }
  }
}
for(let t=1;t<=80;++t) for(let u=0;u<=t-1;++u)
for(let d=0;d<=1;++d) for(let m=3;m-d<=2*t-u-2;++m) {
  const Jmax=2*t-u-2;
  const maxProtected=Jmax+m+u;
  ++shapes;
  // One group: give the union of marked paths as many channels as possible.
  const q=t, r=Math.min(m-d,q);
  assert(maxProtected-(t+q+r)<m-r); ++oneGroup;
  // Two groups: k1+k2 >= 2t-m; common middle slots must avoid both.
  if(Jmax>=2*t-m) {
    assert((Jmax-(m-d))+(Jmax-2*t+m)<2*t-u); ++twoGroup;
  }
}
assert(neither&&one&&both&&bothNoPole&&twoGroup);
console.log(JSON.stringify({profiles,releasePairs,masks,neither,one,both,bothNoPole,shapes,oneGroup,twoGroup}));
