// Exact endpoint receipts for narrow-fourth-moment-strips.md. Run with Node.
const assert = (b) => { if (!b) throw Error("failed bound"); };
const Q = (n,d=1n) => [BigInt(n),BigInt(d)];
const add = ([a,b],[c,d]) => [a*d+c*b,b*d];
const neg = ([a,b]) => [-a,b];
const sub = (a,b) => add(a,neg(b));
const mul = ([a,b],[c,d]) => [a*c,b*d];
const div = ([a,b],[c,d]) => [a*d,b*c];
const gt = ([a,b],[c,d]) => a*d>c*b;
const one=Q(1), eta=Q(1,20000), eps=Q(1,10000);
const tau=(h,p)=>add(div(mul(p,sub(one,mul(Q(2),p))),sub(one,h)),eps);
function lower(h,p){return sub(sub(sub(sub(mul(Q(43),h),Q(2)),mul(Q(13),p)),mul(Q(16),tau(h,p))),mul(Q(45),eta));}
function upper(h,p){return sub(sub(sub(sub(mul(Q(27),h),Q(2)),mul(Q(7),p)),mul(Q(7),tau(h,p))),mul(Q(28),eta));}
const hl=Q(343,2000), hu=Q(93,500);
const pl=add(mul(Q(4,3),hl),Q(1,1000000)), pu=add(mul(Q(3,2),hu),Q(3,10000));
assert(gt(lower(hl,pl),Q(15,10000)));
assert(gt(upper(hu,pu),Q(46,10000)));
// Bounds giving 5 < (1-h)/tau < 7 throughout the respective rectangles.
for(const [loH,hiH,minPb,maxPb] of [[hl,Q(176,1000),Q(1178,10000),Q(1,8)],[hu,Q(1889,10000),Q(122688,1000000),Q(1,8)]]){
  assert(gt(sub(one,hiH),mul(Q(5),add(div(maxPb,sub(one,hiH)),eps))));
  assert(gt(mul(Q(7),add(div(minPb,sub(one,loH)),eps)),sub(one,loH)));
}

const beta=Q(3927,1000), off=Q(1,1000000);
const h0=sub(div(Q(3),sub(mul(Q(8),beta),Q(13))),off);
const slope=div(sub(mul(Q(2),beta),Q(4)),Q(3));
const p0=add(mul(slope,h0),off);
const v=sub(one,h0), t=tau(h0,p0);
assert(gt(v,mul(Q(5),t)) && gt(mul(Q(6),t),v));
const gap=sub(sub(sub(sub(mul(Q(52),h0),one),mul(Q(19),p0)),mul(Q(24),t)),mul(Q(55),eta));
assert(gt(gap,Q(7,10000)));
assert(gt(Q(2,5),mul(sub(beta,Q(9,5)),hu)));
assert(gt(Q(24,100),add(mul(slope,hu),off)));
assert(gt(sub(h0,eta),div(sub(one,mul(Q(2),Q(179,1000))),Q(4))));
assert(gt(div(sub(mul(Q(15),h0),one),Q(8)),Q(179,1000)));
console.log("12 exact margin, Taylor-order, and transfer checks passed");
