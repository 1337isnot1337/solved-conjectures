// Erdős #132: exact sign-collapse checks over Q(sqrt(2)).
import assert from "node:assert/strict";
const dot=([x,y],[a,b])=>x*a+y*b;
function d([s,x,y],[t,a,b]){
  if(s===t)return [(s?2:1)*((x-a)**2+(y-b)**2),0];
  if(s)return [2*(x*x+y*y)+a*a+b*b,-2*dot([x,y],[a,b])];
  return [x*x+y*y+2*(a*a+b*b),-2*dot([x,y],[a,b])];
}
function cmp([a,b],[c,d]){
  const x=a-c,y=b-d;
  if(!x||!y||Math.sign(x)===Math.sign(y))return Math.sign(x+y);
  return Math.sign(x)*Math.sign(x*x-2*y*y);
}
let grids=0,edges=0,orthogonal=0,movedDiameterOnly=0;
function check(P){
  const n=P.length,labels=new Map();let D=[0,0],moved=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const z=d(P[i],P[j]);edges++;
    if(cmp(z,D)>0)D=z;
    if(z[1]){
      moved.push(z);
      const k=z.join(","),v=labels.get(k)??new Map();
      for(const p of [i,j]){v.set(p,(v.get(p)??0)+1);assert(v.get(p)<=2);}
      labels.set(k,v);
    }
  }
  if(!moved.some(z=>cmp(z,D)<0)){
    const A=P.filter(([s,x,y])=>!s&&(x||y)),B=P.filter(([s,x,y])=>s&&(x||y));
    const [S,L]=A.length<=B.length?[A,B]:[B,A];
    assert(L.length>=5);
    if(!moved.length){orthogonal++;assert(S.every(([,x,y])=>L.every(([,a,b])=>x*a+y*b===0)));}
    else{movedDiameterOnly++;assert(S.length===1);const [,x,y]=S[0];assert(L.filter(([,a,b])=>x*a+y*b!==0).length<=2);}
  }
  grids++;
}
check([[1,6,0],[0,-2,0],...Array.from({length:9},(_,k)=>[0,0,k-4])]);
for(let k=0;k<200;k++){
  const m=6+k%8,t=1+k%7;
  check([...Array.from({length:m},(_,i)=>[0,0,i-3]),...Array.from({length:t},(_,i)=>[1,i+1,0])].concat(
    m+t<10?Array.from({length:10-m-t},(_,i)=>[0,0,30+i]):[]));
}
let state=12345;
const rand=()=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return state;};
for(let s=0;s<1000;s++){
  const P=[],seen=new Set();
  while(P.length<10+s%7){
    const v=[P.length===0?1:P.length===1?0:rand()%2,rand()%17-8,rand()%17-8],k=v.join(",");
    if((v[1]||v[2])&&!seen.has(k)){seen.add(k);P.push(v);}
  }
  check(P);
}
assert(orthogonal&&movedDiameterOnly);
console.log({grids,edges,orthogonal,movedDiameterOnly});
