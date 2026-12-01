// Erdős #132: audit exponent arithmetic for the two-parameter incidence lemma.
// Columns: m, B, n, D, h, log(2n), E.
import assert from 'node:assert/strict';
const sub=(a,b)=>a.map((x,i)=>x-b[i]);
const mul=(a,k)=>a.map(x=>x*k);
const k=[3,-1,-2,0,0,0,0];
// All exponents here are multiplied by 6 before comparing.
const P=[3,-1,-2,0,0,0,2];
const first=sub(mul([4,0,0,1,0,0,0],6),mul(k,8));
first[5]+=4;
const second=sub(mul([3,0,0,1,0,0,0],6),mul(k,3));
second[4]+=3;second[5]+=3;
assert.deepEqual(sub(first,mul(P,6)),[-18,14,28,6,0,4,-12]);
assert.deepEqual(sub(second,mul(P,6)),[-9,9,18,6,3,3,-12]);
assert.deepEqual(sub(mul(k,5),[3,0,1,0,0,0,0]),[12,-5,-11,0,0,0,0]);
// Integral rational arithmetic for actual exponents.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const f=(a,b=1n)=>{
  const g=gcd(a,b);return [a/g,b/g];
};
const plus=([a,b],[c,d])=>f(a*d+c*b,b*d);
const times=([a,b],[c,d])=>f(a*c,b*d);
const q=f(9n,20n), eta=f(1n,1000n), theta=times(q,eta);
const h=f(31n,32n);
const unit=plus(f(6n,7n),times(h,f(1n,7n)));
assert.deepEqual(unit,f(223n,224n));
const exponents=[
  plus(times(q,f(2n)),theta),
  plus(f(11n,12n),theta),
  plus(f(14n,15n),times(theta,f(4n,5n))),
  plus(unit,times(theta,f(5n,7n))),
  plus(unit,theta),
];
assert.ok(exponents.every(([a,b])=>a<b));
console.log(exponents.map(([a,b])=>a+'/'+b).join(', '));
