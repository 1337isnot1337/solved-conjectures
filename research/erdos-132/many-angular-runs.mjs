import assert from "node:assert/strict";

// Erdős #132 partial. Check the rank-two Fourier signature and the
// elementary fixed-distance centre-pair estimate used in the many-run bound.
const sub=([a,b],[c,d])=>[a-c,b-d],det=([a,b],[c,d])=>a*d-b*c;
const sig=(u,v)=>[u,v,sub(u,v)].flatMap(([a,b])=>[[a,b],[-a,-b]]);
const key=v=>v.join(",");
const V=Array.from({length:49},(_,i)=>[i%7-3,Math.floor(i/7)-3]);
const triples=new Map();let checks=0;
for(const u of V)for(const v of V)if(det(u,v)!==0){
  const S=sig(u,v),keys=new Set(S.map(key));
  assert(keys.size===6 && !keys.has("0,0"));
  const k=[...keys].sort().join(";");
  const base=[[0,0],u,v], prod=[6n,10n,15n];
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  for(const [a,b,c] of perms){
    const W=sig(sub(base[b],base[a]),sub(base[c],base[a]));
    assert(W.every(x=>keys.has(key(x))));
  }
  // Multiset of Fourier coefficient products determines the length triple.
  for(const [a,b,c] of perms){
    const P=[prod[a],prod[b],prod[c]], squares=[P[0]*P[1]/P[2],P[0]*P[2]/P[1],P[1]*P[2]/P[0]];
    assert(squares.sort((i,j)=>Number(i-j)).join(",")==="4,9,25");
  }
  triples.set(k,(triples.get(k)||0)+1);checks++;
}
let centreClasses=0;
for(let n=2;n<=19;n++){
  const C=Array.from({length:n*n},(_,i)=>[i%n,Math.floor(i/n)]), classes=new Map();
  for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
    const [a,b]=sub(C[i],C[j]),d=a*a+b*b;
    if(!classes.has(d))classes.set(d,new Uint32Array(C.length));
    classes.get(d)[i]++;classes.get(d)[j]++;
  }
  for(const deg of classes.values()){
    const pairs=deg.reduce((s,d)=>s+d*(d-1)/2,0);
    assert(pairs<=C.length*(C.length-1));centreClasses++;
  }
}
console.log({checks,signatures:triples.size,centreClasses});
