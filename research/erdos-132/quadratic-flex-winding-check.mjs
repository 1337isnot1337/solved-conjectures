import assert from "node:assert/strict";
// #132. Exact finite checks of reciprocal-root profiles. Not a proof of #132.
// A root orbit m/n (inside) <-> n/m (outside), including 0 <-> infinity.
const orbits=[[0,1],[1,5],[1,4],[-1,3],[2,3],[-3,4],[3,5],[1,2]];
const polyMul=([a,b],[c,d])=>[a*c,a*d+b*c,b*d];
const autocorr=([a,b,c])=>[a*a+b*b+c*c,b*(a+c),a*c];
const diff=(a,b,s)=>a.map((x,i)=>x-s*b[i]);
const rationalLine=([a,b,c],[d,e,f])=>a*e===b*d && a*f===c*d && b*f===c*e;
function unitRoot([a,b,c]){
  if(a+b+c===0||a-b+c===0)return true;
  // A nonreal unit root needs its conjugate too; their product is 1.
  return c!==0 && a===c && b*b<4*c*c;
}
let comparisons=0, differentWinding=0, ambiguousSameWinding=0, sameWindingAvoidsCollision=0;
for(let i=0;i<orbits.length;i++)for(let j=i;j<orbits.length;j++){
  const branches=[];
  for(let m=0;m<4;m++){
    const factors=[orbits[i],orbits[j]].map(([a,b],idx)=>
      m&(1<<idx)?[-a,b]:[b,-a]);
    branches.push({p:polyMul(...factors),w:(m&1)+((m>>1)&1),mask:m});
  }
  for(const {p,w,mask} of branches)for(const {p:q,w:v,mask:other} of branches){
    assert(String(autocorr(p))===String(autocorr(q)));comparisons++;
    if(w!==v) {
      assert(unitRoot(diff(p,q,1))&&unitRoot(diff(p,q,-1)));
      differentWinding++;
    } else if(!rationalLine(p,q)){
      assert(i!==j && w===1 && (mask^other)===3);
      ambiguousSameWinding++;
      sameWindingAvoidsCollision+=Number(!unitRoot(diff(p,q,1)))+Number(!unitRoot(diff(p,q,-1)));
    }
  }
}
const f=[-5,21,-4], g=[4,-21,5];
assert(String(autocorr(f))===String(autocorr(g)) && !rationalLine(f,g));
assert(!unitRoot(f) && !unitRoot(g) && !unitRoot(diff(f,g,1)));
// Five-point loop with no other ties at phase 1, hence tie-preserving.
// The two far fixed pins cannot collide with a moving point (triangle bound).
const P=[[0,0],[12,0],[-12,0],[100,101],[211,333]];
const labels=new Map();
for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
  const A=(P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2;
  labels.set(A,(labels.get(A)||0)+1);
}
assert(labels.size===9 && labels.get(144)===2);
assert(sameWindingAvoidsCollision>0);
console.log({comparisons,differentWinding,ambiguousSameWinding,sameWindingAvoidsCollision});
