// Erdős #132: rigorous interval checks for the saturated three-leaf double star.
// All arithmetic is outward-rounded BigInt fixed-point; no floating-point trig.
// Run: node double_star_saturated_three_leaf.mjs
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

// Cover [61/100, 2/3] by a rational mesh; this contains the target [rho, 2/3].
assert(61n**2n + 61n*100n < 100n**2n);
const N=1024n, denominator=300n*N;
for (let j=0n;j<N;j++) {
  const r=[rat(183n*N+17n*j,denominator)[0],rat(183n*N+17n*(j+1n),denominator)[1]];
  const r2=sq(r), h=root(sub(r2,fourth)), c=root(sub(one,mul(fourth,r2)));
  const px=mul(half,r2), py=mul(r,c);
  const b=sub(py,root(sub(r2,sq(mul(half,sub(one,r2))))));
  const sx=mul(r,add(mul(half,mul(rt3,c)),mul(fourth,r)));
  const sy=mul(r,sub(mul(half,c),mul(fourth,mul(rt3,r))));
  const cosMin=add(fourth,div(mul(c,h),r));
  const sinMin=sub(div(mul(half,c),r),mul(half,h));
  const d=root(add(sq(sub(cosMin,sub(one,px))),sq(sub(sinMin,py))));

  // Corner feasibility and ordering.
  strict(sub(r2,add(sq(sub(half,px)),sq(sub(h,py)))),'top in the leaf disks',j);
  strict(sub(r2,add(fourth,sq(b))),'bottom in the center disks',j);
  strict(sub(sy,b),'side above bottom',j);
  strict(sub(h,sy),'top above side',j);
  strict(sub(sx,half),'side right of midpoint',j);
  strict(b,'bottom above baseline',j);

  // Exclude off-arc shortest edges near T and between opposite arcs.
  strict(sub(sub(mul(rt3,h),half),d),'top horizontal spread',j);
  strict(sub(sub(add(sx,sy),add(half,b)),mul(rt2,d)),'opposite arcs',j);

  // eta=3*psi/2+theta-pi/2, F=2*chi-eta-2*pi/3.
  const ep=add(div(three,root(sub(four,r2))),div(one,mul(two,mul(r,h))));
  const cp=div(add(one,r2),mul(r,root(sub(mul(four,r2),sq(sub(one,r2))))));
  const fp=sub(mul(two,cp),ep);
  strict(fp,'F prime positive',j);
  strict(sub(ep,fp),'F prime below eta prime',j);
}
console.log('Certified ten strict inequalities on all 1024 rational cells.');
