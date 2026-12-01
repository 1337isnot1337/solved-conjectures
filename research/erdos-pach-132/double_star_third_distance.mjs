// Erdős #132: all-orders two-leaf double-star, r/D at most 2/3.
// Certifies diameter(K) < e and connected e-circle sections in the two
// saturated models. BigInt outward intervals on an exact rational partition.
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



const sum=(u,v)=>[add(u[0],v[0]),add(u[1],v[1])];
const diff=(u,v)=>[sub(u[0],v[0]),sub(u[1],v[1])];
const scale=(a,v)=>v.map(x=>mul(a,x));
const norm2=v=>add(sq(v[0]),sq(v[1]));
const neg=x=>[-x[1],-x[0]];
const zero=rat(0n);
const N=512n, denominator=1500n*N;
assert(309n**2n+309n*500n<500n**2n);
for(let j=0n;j<N;j++){
  const r=[rat(927n*N+73n*j,denominator)[0],rat(927n*N+73n*(j+1n),denominator)[1]];
  const r2=sq(r), h=root(sub(r2,fourth)), c=root(sub(one,mul(fourth,r2)));
  const maxCos=sub(one,mul(half,r2)),maxSin=mul(r,c);
  for(const asym of [false,true]){
    const minCos=asym?add(fourth,div(mul(c,h),r)):maxCos;
    const minSin=asym?sub(div(mul(half,c),r),mul(half,h)):maxSin;
    const E=[[zero,zero],[one,zero],[sub(one,minCos),minSin],[maxCos,maxSin]];
    const e2=asym?mul(two,sub(one,minCos)):sq(sub(one,r2));
    const corners=[];
    for(let i=0;i<4;i++)for(let k=i+1;k<4;k++){
      const u=diff(E[k],E[i]),d2=norm2(u);
      strict(sub(add(d2,e2),r2),'circle cut shorter than semicircle',j);
      const t=root(sub(div(r2,d2),fourth));
      const mid=scale(half,sum(E[i],E[k])),n=scale(t,[neg(u[1]),u[0]]);
      for(const p of [sum(mid,n),diff(mid,n)]){
        if(E.some((a,index)=>index!==i&&index!==k&&norm2(diff(a,p))[0]>r2[1]))continue;
        corners.push(p);
      }
    }
    for(const p of corners)for(const q of corners)
      strict(sub(e2,norm2(diff(p,q))),'lens corner pairs below exterior length',j);
  }
}
// Too few labels under the pair budget in the two-exterior-r case.
// X is n-4 points: g(1)=3, g(2)=5, g(3)=7.
for(let n=5;n<=12;n++){
  const m=n-4;
  const d=m<2?0:m<=3?1:m<=5?2:m<=7?3:4;
  assert(2+d>Math.floor((n*(n-1)/2-3)/(n+1)));
}
// For n=8 and only one exterior r-edge, r occurs at most 9 times;
// two non-diameter labels would force the other to occur at least 16 times,
// but Harborth's upper bound is less than 15.
assert(28-3-9===16 && 9**2<12*8-3);
console.log('Both continuous saturated models certified on 512 cells; small-order pair budgets passed.');
