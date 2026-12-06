// Exact arithmetic diagnostics for the conic middle-band draft.
// Run: node check_conic_band.js
const Q=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const cmp=([a,b],[c,d])=>a*d<b*c?-1:a*d>b*c?1:0;
const scale=(a,x)=>mul(Q(a),x);
const min=(x,y)=>cmp(x,y)<0?x:y;
const max=(x,y)=>cmp(x,y)>0?x:y;
const gt=(x,y)=>cmp(x,y)>0;
const f=(h,p)=>add(div(mul(p,sub(Q(1),scale(2,p))),sub(Q(1),h)),Q(1,2000));
const eta=Q(1,4000), k=Q(1,1000000);
function assert(ok){if(!ok)throw new Error('failed exact margin');}
const H=Q(1889,10000), V=sub(Q(1),H), e=Q(1,20000);
const t=(h,p)=>add(div(mul(p,sub(Q(1),scale(2,p))),sub(Q(1),h)),Q(1,10000));
const G=add(Q(9,5),div(Q(2,5),H));
assert(cmp(G,Q(37001,9445))===0);
const cut=Q(2921,10000), inv=Q(35,100);
const dual=Q(127835,100000), hmin=Q(16355,100000);
assert(gt(div(sub(Q(1),scale(2,k)),div(sub(scale(8,G),Q(13)),Q(3))),hmin));
assert(gt(dual,div(sub(scale(2,G),Q(4)),Q(3))));
assert(gt(hmin,add(Q(1,15),mul(Q(8,15),Q(1815,10000)))));
let fixed=0, tail=0, para=0;
for(let i=1888;i<=4057;i++) {
 const p=Q(i,10000), t0=t(H,p);
 assert(gt(sub(H,t0),e));
 if(cmp(p,cut)<=0) {
  assert(gt(V,scale(5,t0))&&gt(scale(7,t0),V));
  const m=sub(sub(add(scale(28,sub(H,e)),V),scale(7,t0)),add(Q(3),scale(7,p)));
  assert(gt(m,Q(5,1000)));
  assert(gt(sub(H,e),div(sub(Q(1),scale(2,p)),Q(4))));
 }
 if(cmp(p,cut)>=0&&cmp(p,inv)<=0){
  assert(gt(V,scale(5,t0)));
  assert(gt(sub(scale(15,sub(H,e)),scale(4,sub(Q(1),p))),Q(1,1000)));
  assert(gt(sub(H,e),div(p,Q(2)))&&gt(Q(1),add(H,scale(2,p))));
 }
 if(cmp(p,inv)>=0){
  assert(gt(V,scale(6,t0)));
  assert(gt(sub(scale(21,sub(H,e)),sub(Q(9),scale(15,p))),Q(21,100)));
 }
 fixed++;
}
for(let hi=1636;hi<=1889;hi++) {
 const h=Q(hi,10000),v=sub(Q(1),h);
 for(let pi=1815;pi<=2420;pi++){
  const p=Q(pi,10000);if(gt(p,add(mul(dual,h),k)))continue;
  const t0=t(h,p), tt=sub(sub(h,t0),e);
  assert(gt(tt,Q(0))&&gt(v,scale(5,t0))&&gt(scale(7,t0),v));
  const w=min(add(scale(42,t0),scale(4,v)),add(scale(48,t0),scale(3,v)));
  assert(gt(sub(add(w,scale(78,tt)),add(Q(5),scale(28,p))),Q(5,1000)));
  assert(gt(Q(1),add(h,scale(3,p)))&&gt(sub(h,e),div(sub(Q(1),scale(2,p)),Q(4))));
  tail++;
 }
}
for(let k=-5;k<=5;k++)for(let a=-5;a<=5;a++)for(let b=-5;b<=5;b++)if(a!==0) {
 const d=a*k*k+b*k+1234, dp=2*a*k+b, dd=2*a;
 const ds=Q(4*a*1234-b*b,4*a);
 assert(cmp(Q(dp*dp),scale(2*dd,sub(Q(d),ds)))===0);
 assert(cmp(Q(3*d*dd-4*dp*dp),scale(dd,sub(Q(3*d),scale(8,sub(Q(d),ds)))))===0);
 para++;
}
if(typeof text==="function")text({fixed,tail,para});else console.log({fixed,tail,para});
