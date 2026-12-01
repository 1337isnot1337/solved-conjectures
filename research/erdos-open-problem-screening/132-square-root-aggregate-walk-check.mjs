// Erdős #132: multibase walks retaining the full unit mesh.
// Run: node 132-square-root-aggregate-walk-check.mjs
import assert from 'node:assert/strict';
const key=(a,b)=>a+','+b;
const dirs=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
let paths=0,starts=0,reached=0;
for(const q of [1,5,25]){
  const P=[];
  for(let a=0;a<54;a++)for(let b=0;b<45;b++)
    if((a*173+b*117)%1231!==0)P.push([a,b]);
  const S=new Set(P.map(p=>key(...p)));
  const steps=[...new Set([1,q,2*q,4*q])];
  const B=new Map(steps.map(r=>[r,new Set(P.filter(([a,b])=>
    dirs.some(([u,v])=>!S.has(key(a+r*u,b+r*v)))).map(p=>key(...p)))]));
  // Sample offsets over all unit residues, plus binary offsets at the q mesh.
  for(let a=0;a<Math.min(8*q,35);a+=q>5?4:1)for(let b=0;b<Math.min(8*q,28);b+=q>5?3:1){
    const W=[];
    for(let j=0;j<a%q;j++)W.push([1,0,1]);
    for(let j=0;j<b%q;j++)W.push([0,1,1]);
    for(let j=0;j<3;j++){
      const r=q*(1<<j);
      if((Math.floor(a/q)>>j)&1)W.push([r,0,r]);
      if((Math.floor(b/q)>>j)&1)W.push([0,r,r]);
    }
    const budget=W.reduce((z,[,,r])=>z+B.get(r).size,0);
    let seen=0;
    for(const [x,y] of P){
      let p=x,h=y, ok=true;
      for(const [dx,dy,r] of W){
        if(B.get(r).has(key(p,h))){ok=false;break;}
        p+=dx;h+=dy;
        assert.ok(S.has(key(p,h)));
      }
      if(ok){
        assert.equal(p,x+a);assert.equal(h,y+b);
        seen++;
      }
    }
    assert.ok(seen>=P.length-budget);
    reached+=seen;starts+=P.length;paths++;
  }
}
assert.ok(reached>0&&starts>reached);
console.log({paths,starts,reached});
