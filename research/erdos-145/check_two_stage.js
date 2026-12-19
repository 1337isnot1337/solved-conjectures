// Exact arithmetic diagnostics for the two-stage strip and moment drafts.
// Run: node check_two_stage.js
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
const h0=Q(24,125), v0=sub(Q(1),h0);
const pmin=Q(1919,10000), pmax=Q(4041,10000);
const critical=Q(1,3);
const tUpper=add(div(Q(1,8),v0),Q(1,2000));
assert(gt(v0,scale(5,tUpper)));
assert(gt(sub(h0,tUpper),eta));
assert(gt(Q(3),div(Q(2),v0))); // sign of direct penalty derivative
const tcrit=f(h0,critical);
const minMargin=sub(sub(sub(scale(21,h0),scale(21,eta)),Q(4)),max(Q(0),sub(scale(6,tcrit),v0)));
assert(gt(minMargin,Q(6,1000)));
let count1=0;
for(let i=1919;i<=4041;i++) {
 const p=Q(i,10000), t=f(h0,p), b=sub(Q(1),scale(2,p)), th=sub(sub(h0,t),eta);
 const c=cmp(p,critical)<=0?add(Q(3),scale(3,p)):sub(Q(9),scale(15,p));
 const w=add(scale(15,t),min(scale(6,t),v0));
 assert(gt(sub(add(w,scale(21,th)),c),Q(6,1000)));
 assert(cmp(sub(mul(t,v0),mul(p,b)),mul(v0,Q(1,2000)))===0);
 if(cmp(p,critical)<=0){
  assert(gt(Q(1),add(h0,scale(2,p))));
  if(gt(p,Q(26,100))){
   assert(gt(scale(4,p),Q(1)));
   assert(gt(scale(6,p),add(Q(1),scale(2,h0))));
  }else assert(gt(Q(1),add(h0,scale(3,p))));
  if(gt(p,Q(22,100)))assert(gt(sub(h0,eta),div(sub(Q(1),scale(2,p)),Q(3))));
  else if(gt(p,Q(201,1000))){
   assert(gt(Q(1),add(h0,scale(3,p))));
   assert(gt(scale(5,p),Q(1)));
   assert(gt(scale(8,p),add(Q(1),scale(3,h0))));
  }else assert(gt(Q(1),add(h0,scale(4,p))));
 }else{
  assert(gt(scale(4,p),add(Q(1),h0)));
  assert(gt(sub(h0,eta),div(p,Q(3))));
  if(gt(p,Q(37,100)))assert(gt(scale(6,p),add(Q(2),h0)));
  else assert(gt(sub(h0,eta),div(p,Q(2))));
 }
 count1++;
}
const A=Q(113,90), B=Q(143,30);
assert(cmp(add(A,B),Q(271,45))===0);
assert(gt(div(sub(Q(1),scale(2,k)),add(A,B)),Q(166,1000)));
const low=Q(166,1000), lim=add(mul(A,low),k);
const mm=sub(sub(sub(sub(scale(74,low),scale(36,f(low,lim))),Q(1)),scale(28,lim)),scale(78,eta));
assert(gt(mm,Q(164,1000)));
assert(gt(sub(sub(Q(74),scale(28,A)),scale(36,Q(60,100))),Q(0)));
assert(cmp(add(Q(9,5),div(Q(2,5),h0)),Q(233,60))===0);
let count2=0;
for(let hi=1660;hi<=1920;hi++) {
 const h=Q(hi,10000), v=sub(Q(1),h);
 for(let pi=1850;pi<=2420;pi++) {
  const p=Q(pi,10000);
  if(gt(p,add(mul(A,h),k)))continue;
  const t=f(h,p), th=sub(sub(h,t),eta);
  assert(gt(th,Q(0)) && gt(v,scale(5,t)) && gt(scale(6,t),v));
  const w=add(scale(42,t),scale(4,v));
  assert(gt(sub(add(w,scale(78,th)),add(Q(5),scale(28,p))),Q(164,1000)));
  assert(gt(sub(h,eta),div(sub(Q(1),scale(2,p)),Q(4))));
  assert(gt(Q(1),add(h,scale(3,p))));
  if(gt(p,Q(201,1000))){
   assert(gt(scale(5,p),Q(1)));
   assert(gt(scale(8,p),add(Q(1),scale(3,h))));
  }else assert(gt(Q(1),add(h,scale(4,p))));
  count2++;
 }
}
if(typeof text==="function")text({fixed_width:count1,moment_region:count2});
else console.log({fixed_width:count1,moment_region:count2});
