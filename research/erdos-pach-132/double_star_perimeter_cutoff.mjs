// Erdős #132: uniform perimeter bound for a two-leaf double-star lens.
// BigInt outward interval arithmetic; mathematical derivation in issue #1138.
import assert from 'node:assert/strict';

const Q = 10n ** 18n;
const floor = (a,b) => a/b - (a%b<0n ? 1n : 0n); // b>0
const ceil = (a,b) => -floor(-a,b);
const rat = (a,b=1n) => [floor(a*Q,b),ceil(a*Q,b)];
const add = (x,y) => [x[0]+y[0],x[1]+y[1]];
const sub = (x,y) => [x[0]-y[1],x[1]-y[0]];
function extrema(s) { return s.reduce(([l,h],z)=>[z<l?z:l,z>h?z:h],[s[0],s[0]]); }
function mul(x,y) {
  const [l,h]=extrema(x.flatMap(a=>y.map(b=>a*b)));
  return [floor(l,Q),ceil(h,Q)];
}
function div(x,y) {
  assert(y[0]>0n);
  const l=x.flatMap(a=>y.map(b=>floor(a*Q,b)));
  const h=x.flatMap(a=>y.map(b=>ceil(a*Q,b)));
  return [extrema(l)[0],extrema(h)[1]];
}
function isqrt(a) {
  assert(a>=0n);
  if (a<2n) return a;
  let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));
  while (true) { const y=(x+a/x)/2n; if(y>=x) return x; x=y; }
}
function sq(x) {
  const z=x.map(a=>a*a);
  const [l,h]=extrema(z);
  return [x[0]<=0n&&x[1]>=0n?0n:floor(l,Q),ceil(h,Q)];
}
function root(x) {
  const l=isqrt(x[0]*Q), h=isqrt(x[1]*Q);
  return [l,h*h===x[1]*Q?h:h+1n];
}
const one=rat(1n), two=rat(2n), three=rat(3n), four=rat(4n);
const half=rat(1n,2n), fourth=rat(1n,4n), rt2=root(two), rt3=root(three);
const strict = (x, name, j) => assert(x[0]>0n,name+' failed on cell '+j);


// Cover [309/500, 2/3], containing the entire nonrigid band [rho,2/3].
assert(309n**2n + 309n*500n < 500n**2n);
const N=512n, denominator=1500n*N;
for (let j=0n;j<N;j++) {
  const r=[rat(927n*N+73n*j,denominator)[0],rat(927n*N+73n*(j+1n),denominator)[1]];
  const r2=sq(r);
  const h=root(sub(r2,fourth));
  const H=root(sub(one,sq(mul(half,add(one,r)))));
  const L=root(sub(one,sq(add(r,mul(half,r2)))));
  const low1=sub(H,r);
  const low2=sub(L,root(sub(r2,sq(mul(half,sub(one,r2))))));
  const low=[low1[0]>low2[0]?low1[0]:low2[0],low1[1]>low2[1]?low1[1]:low2[1]];
  const p=mul(two,add(sub(mul(two,r),one),sub(h,low)));
  const cap=sub(mul(rt3,r),one);
  strict(sub(mul(rat(16n),cap),p),'perimeter < 16 times cap cutoff',j);
}
console.log('Certified the strict perimeter inequality on all 512 rational cells.');
