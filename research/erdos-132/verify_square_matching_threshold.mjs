// Erdős #132 partial result: induced 2K2 at r/D=1/sqrt(2).
// Exact outward interval certificate for the five-pin square-lens geometry.
// Run: node verify_square_matching_threshold.mjs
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
const r2=I(1,2), r=rt(r2), h=sub(r,I(1,2)), T2=add(I(1,4),sqr(h));
const s=div(sub(rt(I(3)),I(1)),I(4)), t=div(sub(rt(I(7)),I(1)),I(4));
const E=[I(1,2),I(0)], W=[I(-1,2),I(0)], N=[I(0),I(1,2)], S=[I(0),I(-1,2)], P=[neg(t),t];
const NW=[neg(s),s], NE=[s,s], SW=[neg(s),neg(s)], SE=[s,neg(s)];
for(const q of [NW,NE,SW,[neg(h),I(0)],[I(0),h]]) lt(d2(P,q),r2);
for(const q of [SE,[h,I(0)],[I(0),neg(h)]]) lt(r2,d2(P,q));
lt(mul(I(2),sqr(add(t,sqr(h)))),r2); // P-boundary requires a high square-pin label
const Q=cross(W,P,r2,r2,1);
for(const c of [E,N,S]) lt(d2(Q,c),r2);
const A=d2(P,NE), B=d2(S,Q);
lt(T2,B);lt(B,A);lt(A,r2);
lt(d2(P,NW),T2);lt(d2(E,Q),T2);lt(d2(N,Q),T2);
// If A or B is the sole high label, the indicated W-incidence is forbidden:
// its unique signed intersection is in the lens but forces another high label.
// Reflection in y=-x gives a second forbidden incidence at N.
const a=cross(W,S,A,r2,-1);
for(const c of [E,N,P]) lt(d2(a,c),r2);
lt(T2,d2(a,P));lt(d2(a,P),A);
const b=cross(W,P,B,r2,1);
for(const c of [E,N,S]) lt(d2(b,c),r2);
lt(T2,d2(b,N));lt(d2(b,N),B);
console.log("square-lens threshold certificate passed");
