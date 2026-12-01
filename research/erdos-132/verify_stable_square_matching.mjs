// Erdős #132: stable induced matching near r/D=1/sqrt(2).
// Checks the strict limit margins and finite contact budgets in issue #1138.
import assert from "node:assert/strict";
const F=10n**16n, min=a=>a.reduce((x,y)=>x<y?x:y), max=a=>-min(a.map(x=>-x));
const I=(n,d=1)=>{const x=BigInt(n)*F,y=BigInt(d);assert.equal(x%y,0n);return [x/y,x/y]};
const neg=([a,b])=>[-b,-a], add=([a,b],[c,d])=>[a+c,b+d], sub=(a,b)=>add(a,neg(b));
const fl=(a,b)=>a/b-(a<0n&&a%b!==0n?1n:0n), ce=(a,b)=>-fl(-a,b);
const corners=(a,b,f)=>a.flatMap(x=>b.map(y=>f(x,y)));
const mul=(a,b)=>{const p=corners(a,b,(x,y)=>x*y);return [fl(min(p),F),ce(max(p),F)]};
const div=(a,b)=>{assert(b[0]>0n);return [min(corners(a,b,(x,y)=>fl(x*F,y))),max(corners(a,b,(x,y)=>ce(x*F,y)))]};
function root(n){assert(n>=0n);let a=0n,b=n+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=n)a=m;else b=m}return a}
const sqr=a=>mul(a,a), rt=([a,b])=>[root(a*F),root(b*F)+1n];
const lt=(a,b)=>assert(a[1]<b[0],JSON.stringify([a,b],(_,x)=>typeof x==="bigint"?String(x):x));
const pa=(p,q)=>p.map((x,i)=>add(x,q[i])), ps=(p,q)=>pa(p,q.map(neg)), scale=(k,p)=>p.map(x=>mul(k,x));
const norm=p=>add(sqr(p[0]),sqr(p[1])), d2=(p,q)=>norm(ps(p,q)), rot=([x,y])=>[y,neg(x)];
// Signed circle intersection: squared radii a,b and distinct centers p,q.
function cross(p,q,a,b,sign){
  const v=ps(q,p), d=norm(v), l=div(add(sub(a,b),d),mul(I(2),d));
  const H=rt(sub(div(a,d),sqr(l)));
  return pa(p,pa(scale(l,v),scale(sign>0?H:neg(H),rot(v))));
}
const r=rt(I(1,2)), h=sub(r,I(1,2)), T2=add(I(1,4),sqr(h));
const s=div(sub(rt(I(3)),I(1)),I(4)), t=div(sub(rt(I(7)),I(1)),I(4));
const margin=I(13,20);
lt(T2,sqr(margin)); // at most two opposing-cluster groups visible at a near-r length
lt(mul(I(8),sqr(s)),sqr(margin)); // no isolate-pair incidence at a near-r length
lt(mul(I(2),sqr(add(t,h))),I(1)); // the fifth point has no diameter neighbor in K0
lt(r,mul(I(2),t));lt(mul(I(2),t),I(1));lt(I(1),mul(I(8),sqr(t)));
lt(add(sqr(sub(I(1,2),t)),sqr(t)),sqr(margin)); // fifth-point short pin distances
lt(h,I(1,2)); // strict convexity of squared distance to a core leaf along its unit arc
for(const fifth of [0,1]){
  let bound=0;
  for(let k0=4;k0<=10;k0++)for(let z=0;z<=3;z++){
    const k=k0+fifth;
    const active=Math.min(k,6+fifth); // one singleton cluster in each opposite pair
    if(4+active<=k+z) continue; // r is already rare
    const m=k0+2*k+(4+fifth)*z;
    bound=Math.max(bound,m);
  }
  assert.equal(bound,fifth?35:30);
}
console.log("stable-square limit margins and budgets passed (30 without P, 35 with P)");
