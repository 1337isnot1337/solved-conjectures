// Erdős #132: cross-field palette and affine-flat overlap over Q(sqrt(2),sqrt(3),sqrt(5)).
import assert from "node:assert/strict";
const rad=[1,2,3,6,5,10,15,30];
const outsiders=[
 {p:[[1,1,0]],rank:1,flat:0}, {p:[[0,2,1],[1,1,0]],rank:1,flat:0},
 {p:[[2,1,0]],rank:1,flat:1}, {p:[[1,1,0],[2,1,0]],rank:1,flat:2},
 {p:[[1,1,0],[2,0,1]],rank:2,flat:3}, {p:[[0,2,4],[1,1,0],[2,0,1]],rank:2,flat:3},
 {p:[[1,1,0],[2,1,0],[4,0,1]],rank:2,flat:4}, {p:[[1,1,0],[4,0,1]],rank:2,flat:5}
];
function value(p,x,y){
  const v=[...p.map(a=>a.slice())],o=v.find(a=>a[0]===0);
  if(o){o[1]-=x;o[2]-=y;}else v.push([0,-x,-y]);
  const f=Array(8).fill(0);
  for(const [k,a,b] of v)for(const [j,c,d] of v)f[k^j]+=rad[k&j]*(a*c+b*d);
  return f;
}
let cases=0,evaluations=0,overlaps=0,mirrorPairs=0;
for(let m=5;m<=30;m++)for(let mode=0;mode<5;mode++){
  const Q=Array.from({length:m},(_,j)=>[mode===4?(j>>1):j-(m>>1),mode===4?(j&1?1:-1):mode===0?j*j%11:mode===1?0:mode===2?j%7:(j&1)*3]);
  let t=1;
  for(const [x,y] of Q)for(const [a,b] of Q)if(a!==x||b!==y)
    t=Math.max(t,Q.filter(([u,v])=>(a-x)*(v-y)===(b-y)*(u-x)).length);
  const sets=[];
  for(const {p,rank,flat} of outsiders){
    const h=new Map();let b=0;
    for(const [x,y] of Q){
      const f=value(p,x,y);evaluations++;
      if(f.slice(1).every(e=>!e)){b++;continue;}
      const k=f.join(",");h.set(k,(h.get(k)??0)+1);
    }
    assert(b<=t&&h.size>=Math.ceil((m-t)/2));
    for(const d of h.values()){assert(d<=2);mirrorPairs+=d-1;}
    if(rank===2)assert(b<=1&&h.size===m-b);
    sets.push({flat,h});
  }
  for(let i=0;i<sets.length;i++)for(let j=i+1;j<sets.length;j++){
    if(sets[i].flat===sets[j].flat)continue;
    const o=[...sets[i].h.keys()].filter(k=>sets[j].h.has(k)).length;
    assert(o<=t);overlaps+=o;
  }
  cases++;
}
assert(mirrorPairs>0);
const x=value([[1,2,0]],6,3),y=value([[1,4,0],[2,0,2]],3,0);
assert(x.join(",")===y.join(",")&&x[1]!==0);
console.log({cases,evaluations,overlaps,mirrorPairs,nestedOverlapWitness:true});
