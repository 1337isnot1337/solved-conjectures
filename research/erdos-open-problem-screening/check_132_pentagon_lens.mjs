import assert from 'node:assert/strict';
// Exact rational certificates for the rigid-pentagon lens in Erdős #132.
const Q=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const sq=x=>mul(x,x);
const lt=([a,b],[c,d])=>a*d<b*c;
const poly=x=>sub(add(sq(x),x),Q(1));
const lo=Q(6180,10000),hi=Q(6181,10000),t=Q(47,80),y=Q(7,64),h=Q(1,2);
assert(lt(poly(lo),Q(0)) && lt(Q(0),poly(hi)));
const t2=sub(Q(1),sq(mul(add(Q(1),hi),h))); assert(lt(sq(t),t2)); // t bound
assert(lt(Q(3,4),sq(Q(8661,10000))));
assert(lt(Q(13,250),sub(t,mul(hi,Q(8661,10000)))));
assert(lt(sub(sq(hi),Q(1,4)),sq(Q(91,250))));
assert(lt(Q(1,9),sub(sq(lo),Q(1,4))));
assert(lt(sub(Q(91,250),Q(13,250)),Q(5,16)));
assert(lt(sub(sq(hi),sq(Q(39,64))),sq(y)));
assert(lt(sq(hi),add(sq(sub(t,y)),sq(add(mul(lo,h),y)))));
assert(lt(add(sq(Q(5,16)),sq(Q(7,32))),sq(sub(Q(1),hi))));
assert(lt(Q(1),add(t,Q(5,6))));
assert(lt(Q(25,36),sub(Q(1),sq(mul(hi,h)))));
assert(lt(Q(25,36),Q(3,4)));
console.log('13 exact golden-ratio enclosure checks passed');
