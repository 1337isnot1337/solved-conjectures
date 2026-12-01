import assert from 'node:assert/strict';
// Exact rational certificates for the uniform lens bounds in the #132 checkpoint.
// Each pair [p,q] is the fraction p/q.
const F=(p,q=1n)=>[BigInt(p),BigInt(q)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const sq=([a,b])=>[a*a,b*b];
const gt=([a,b],[c,d])=>a*d>b*c;
const t=F(123,80), rootUpper=F(13,15);
// t^2+1/4 < (3+sqrt(5))/2; remove the positive square root by squaring.
const rhs=sub(add(add(sq(t),F(1,4)),add(sq(t),F(1,4))),F(3));
assert(gt(rhs,F(0)) && gt(F(5),sq(rhs)));
assert(gt(sq(rootUpper),F(3,4)));
assert(gt(sub(t,rootUpper),F(2,3)));
assert(gt(add(sq(F(2,3)),sq(F(3,4))),F(1)));
assert(gt(sq(F(19,20)),sub(F(1),sq(F(5,16)))));
assert(gt(add(sq(sub(t,F(19,20))),sq(F(13,16))),F(1)));
assert(gt(sq(F(2,3)),add(sq(F(1,3)),sq(F(5,16)))));
assert(gt(F(2,3),F(5,8)));
assert(gt(F(1),add(sq(sub(F(2),t)),sq(F(1,2)))));
console.log('9 exact rational lens inequalities passed');
