// Erdős #132: check the sparse diameter-core selector cutoffs and its obstacle.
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
const r0=rt(I(1,2)), three=rt(div(sub(rt(I(7)),I(1)),I(3)));
const other=div(I(2),rt(I(7))), shrink=rt(div(I(1),sub(I(5),mul(I(2),rt(I(3))))));
lt(r0,three);lt(I(74,100),three);lt(three,other);lt(other,shrink);
const r=I(3,4), A=div(rt(I(5)),I(3)), e=div(I(7),I(12)), a=div(A,I(2));
const core=[[neg(a),div(r,I(2))],[neg(a),neg(div(r,I(2)))],[a,div(e,I(2))],[a,neg(div(e,I(2)))]];
const x=[I(-315,1000),I(0)], y=[I(27,100),I(0)];
for(const c of core) for(const p of [x,y])lt(d2(c,p),sqr(r));
lt(sqr(e),d2(x,y));
console.log("selector cutoffs ordered; certified a triple-equal obstruction at r=3/4");
