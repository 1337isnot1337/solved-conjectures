// Erdős #132: exact field-core palette checks over Q(sqrt(2)).
import assert from "node:assert/strict";
const square=([a,b])=>[a*a+2*b*b,2*a*b];
function d(P,Q){
  const x=square([P[0]-Q[0],P[1]-Q[1]]),y=square([P[2]-Q[2],P[3]-Q[3]]);
  return [x[0]+y[0],x[1]+y[1]];
}
function cmp([a,b],[c,d]){
  const x=a-c,y=b-d;
  return !x||!y||Math.sign(x)===Math.sign(y)?Math.sign(x+y):Math.sign(x)*Math.sign(x*x-2*y*y);
}
function lineCap(Q){
  let m=1;
  for(const [x,,y] of Q)for(const [a,,b] of Q)if(a!==x||b!==y)
    m=Math.max(m,Q.filter(([u,,v])=>(a-x)*(v-y)===(b-y)*(u-x)).length);
  return m;
}
let screens=0,pairs=0,certified=0;
for(let M=3;M<=14;M++)for(let U=1;U<=8;U++)for(let mode=0;mode<4;mode++){
  const P=Array.from({length:M},(_,j)=>[j-5,0,mode===0?j*j:mode===1?0:mode===2?j%3:j*j%11,0]);
  const n=M+U;
  for(let j=0;j<U;j++)P.push([j-5,mode===1?0:1,j*j%5,1]);
  const t=lineCap(P.slice(0,M)),f=new Map(),B=new Set(),L=new Set();let D=[0,0];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const z=d(P[i],P[j]),k=z.join(",");pairs++;
    f.set(k,(f.get(k)??0)+1);
    if(cmp(z,D)>0)D=z;
    if(j<M)B.add(k);
    if(i<M&&j===M&&z[1])L.add(k);
  }
  const h=Math.ceil((M-t)/2);
  assert(L.size>=h);
  if(n>=5 && (B.size+h>Math.floor(n/2)||(h-1)*(n+1)>n*(n-1)/2-M*(M-1)/2)){
    assert([...f].some(([k,c])=>k!==D.join(",")&&c<=n));
    certified++;
  }
  screens++;
}
console.log({screens,pairs,certified});
