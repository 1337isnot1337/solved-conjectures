// Erdős #132: saturated two/three-leaf double stars in [2/3,1/sqrt(2)].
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

const N=2048n,den=420n*N;
for(let j=0n;j<N;j++){
  const r=[rat(280n*N+17n*j,den)[0],rat(280n*N+17n*(j+1n),den)[1]];
  const r2=sq(r), h=root(sub(r2,fourth)), c=root(sub(one,mul(fourth,r2)));
  const mcos=sub(one,mul(half,r2)), msin=mul(r,c);
  for(const asym of [false,true]){
    const C=asym?add(fourth,div(mul(c,h),r)):mcos;
    const S=asym?sub(div(mul(half,c),r),mul(half,h)):msin;
    const E=[[zero,zero],[one,zero],[sub(one,C),S],[mcos,msin]];
    const ij=[[0,1,true],[0,2,false],[1,3,true],[2,3,false]];
    const K=ij.map(([i,k,plus])=>{
      const u=diff(E[k],E[i]), d2=norm2(u);
      const t=root(sub(div(r2,d2),fourth));
      const mid=scale(half,sum(E[i],E[k])),n=scale(t,[neg(u[1]),u[0]]);
      const p=plus?sum(mid,n):diff(mid,n);
      for(let l=0;l<4;l++)if(l!==i&&l!==k)
        strict(sub(r2,norm2(diff(p,E[l]))),'corner strictly feasible',j);
      return p;
    });
    const d=(i,j)=>norm2(diff(K[i],K[j]));
    const lensD=d(0,3);
    for(const [i,k] of [[0,1],[0,2],[1,2],[1,3],[2,3]])
       strict(sub(lensD,d(i,k)),'unique top-bottom diameter',j);
    const order=asym?[d(1,3),d(2,3),d(1,2),lensD]:[d(1,3),d(1,2),d(0,1),lensD];
    for(let i=1;i<4;i++)strict(sub(order[i],order[i-1]),'four distinct corner distances',j);
    strict(order[0],'distinct positive corner distances',j);
    if(!asym) {
      const w=diff(K[1],K[3]), step=diff(K[0],K[1]), short=root(d(1,3));
      strict(w[1],'R above B',j);
      strict(sub(w[0],w[1]),'R-B has slope below one',j);
      strict(add(mul(w[0],step[0]),mul(w[1],step[1])),'opposite-arc projection at T greater than at R',j);
      strict(sub(sub(mul(rt3,h),half),short),'top split wider than short distance',j);
      strict(sub(sub(one,r),short),'short corner distance below all mixed distances',j);
    }
  }
}
// Radius 1/sqrt(2) lens truncated at y=-3/25.
// asin(3 sqrt(2)/25)<43/250: sin x>=x−x³/6 at x=43/250,
// and 3sqrt(2)/25 < 3*(99/70)/25.
const A=43n,B=250n;
assert((6n*A*B**2n-A**3n)*25n*70n > 3n*99n*6n*B**3n);
assert(4856n*100n<697n**2n); // sqrt(.4856)<.697
// Perimeter < (99/70)*(11/14+43/250)+394/1000 < 7/4.
const den2=70n*14n*250n*1000n;
const pnum=99n*(11n*250n+43n*14n)*1000n+394n*70n*14n*250n;
assert(4n*pnum<7n*den2);
assert(7n*140n<4n*6n*(140n-99n));
for(let n=5;n<=12;n++)assert(5>Math.floor((n*(n-1)/2-3)/(n+1)));
console.log('Both saturated models and the uniform perimeter bound passed exact checks.');
