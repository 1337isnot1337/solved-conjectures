// Erdős dot 2, #132: checks for a rich first-nonlattice distance.
// The trigonometric proof is in tracking issue #1138. This runs exact
// polynomial, integer-bound and combinatorial count checks only.
import assert from 'node:assert/strict';

// Element [a,b] represents a+b*sqrt(3), with common denominators kept outside.
const qadd=([a,b],[c,d])=>[a+c,b+d];
const qmul=([a,b],[c,d])=>[a*c+3n*b*d,a*d+b*c];
const qscale=([a,b],c)=>[a*c,b*c];
let identities=0;
for(let t=2n;t<=140n;t++)for(let j=1n;j<t;j++){
  // Rational sine S/D and cosine C/D on the unit circle.
  const S=2n*t*j,C=t*t-j*j,D=t*t+j*j;
  assert.equal(S*S+C*C,D*D);
  const X=[C,-S]; // x*D = C - sqrt(3)*S
  const lhs=qadd(qadd(qmul(X,X),qscale(X,-2n*C)),[D*D,0n]);
  assert.deepEqual(lhs,[4n*S*S,0n]); // (1+x^2-2xc)*D^2
  identities++;
}

let coreEdges=0, boundChecks=0, instances=0;
for(let side=20;side<=180;side+=2){
  const s=BigInt(side),k=s*s+1n,n=3n*k-1n;
  // 0<theta<4/k, hence x>1-8/k. This gives r^2<ell+1.
  const g=k-8n;
  assert.ok(400n<k&&9n*4n<4n*k);
  assert.ok(k-8n*(s-1n)>16n); // rho-rho_core > 2 for either ell
  assert.ok(2n*(k*k-8n)*g>k*k*k); // 2cos(theta)*x >1, cos>1-8/k^2
  for(const ell of [1n,3n]){
    assert.ok(ell*k*k<(ell+1n)*g*g);
    assert.ok(3n*k>n&&(k-1n)*3n<n);
    let unit=0;
    for(let a=0;a<side;a++)for(let b=0;b<side;b++)
      for(const [da,db] of [[1,0],[0,1],[1,-1]]) {
        assert.equal(da*da+da*db+db*db,1);
        const x=a+da,y=b+db;
        if(x>=0&&x<side&&y>=0&&y<side)unit++;
      }
    assert.equal(BigInt(unit),3n*s*s-4n*s+1n);
    const shellUnit=ell===1n?k:0n;
    assert.equal(BigInt(unit)+shellUnit>n,ell===1n);
    coreEdges+=unit;instances++;boundChecks++;
  }
}
function countCyclic(k){
  const L=2*k;
  const dist=(i,j)=>Math.min((i-j+L)%L,(j-i+L)%L);
  let outerAdjacent=0,innerAdjacent=0,crossNear=0,outerDiameter=0,second=0;
  for(let i=0;i<k;i++)for(let j=0;j<k;j++){
    if(j<i&&dist(2*i,2*j)===2)outerAdjacent++;
    if(j<i&&dist(2*i+1,2*j+1)===2)innerAdjacent++;
    if(dist(2*i,2*j+1)===1)crossNear++;
    if(j<i&&dist(2*i,2*j)===k-1)outerDiameter++;
    if(j<i&&dist(2*i,2*j)===k-3)second++;
  }
  assert.deepEqual([outerAdjacent,innerAdjacent,crossNear,outerDiameter,second],[k,k,2*k,k,k]);
  return k*k;
}
let arcPairs=0;
for(const k of [401,485,577,677,785])arcPairs+=countCyclic(k);
console.log(JSON.stringify({identities,instances,coreEdges,boundChecks,arcPairs}));
