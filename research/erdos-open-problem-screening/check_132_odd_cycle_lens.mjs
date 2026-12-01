import assert from 'node:assert/strict';
// #132: arithmetic and graph checks for the odd-cycle remote-distance lemma.
for(let r=1n;r<=300n;r++)for(let s=1n;s<=2n*r;s++){
 const horizontal=(2n*r-s)**2n, corner=2n*r*r-r*s;
 assert(horizontal-corner===(2n*r-s)*(r-s));
 if(s<r)assert(horizontal>corner);
 if(s>=r)assert(horizontal<=r*r&&corner<=r*r);
}
// In a bare odd cycle, each nonedge has a diameter partner of one endpoint
// which is a nonneighbor of the other. The checked bound is not needed for
// general cycle lengths; the accompanying proof uses the distinct neighbors.
for(let n=5;n<=101;n+=2){
 const adj=(i,j)=>(i-j+n)%n===1||(j-i+n)%n===1;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  if(adj(a,b))continue;
  assert([(a+1)%n,(a+n-1)%n].some(c=>!adj(b,c)));
 }
}
console.log('90300 exact lens comparisons and odd-cycle partner checks passed');
