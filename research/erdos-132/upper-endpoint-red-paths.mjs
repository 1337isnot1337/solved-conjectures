// Erdős dot 2. Erdős #132 upper-extremum stability regression.
// node research/erdos-132/upper-endpoint-red-paths.mjs
// Combinatorial slot tests are exact; trig samples are numerical diagnostics only.
import assert from "node:assert/strict";

let local=0, certificates=0, edited=0;
function check(h, mask) {
  const m=(h-1)/2;
  const red=Array.from({length:h},()=>[]);
  for(let x=0;x<h;x++) {
    const y=(x+m)%h;
    if(!mask(x)) continue;
    red[x].push(y); red[y].push(x);
  }
  const slots=[], base=new Map();
  for (let x=0;x<h;x++) {
    if(!red[x].length)continue;
    base.set(x,slots.length);
    red[x].sort((y,z)=>(y-x+h)%h-(z-x+h)%h);
    for(const y of red[x]) slots.push([x,y]);
  }
  const d=slots.length/2;
  if(d<6)return;
  const get=i=>slots[(i+2*d)%(2*d)][0];
  const has=(x,y)=>red[x].includes(y);
  for(let j=0;j<2*d;j++) assert(slots[j][1]===get(j+d));
  for(let x=0;x<h;x++){
    const j=base.get(x);
    if(red[x].length!==2)continue;
    const v=get(j-1), w=get(j+2), u=get(j+d), z=get(j+d+1);
    if(![v,w,u,z].every(t=>red[t].length===2)) continue;
    const l=get(j+d-2), r=get(j+d+3);
    assert(has(x,u)&&has(u,v)&&has(v,l));
    assert(has(x,z)&&has(z,w)&&has(w,r));
    // The four opposite sites are in hull order; red partners of x are the middle two.
    const ahead=y=>(y-x+h)%h;
    assert([l,u,z,r,v].map(ahead).every((v,i,a)=>i===0||v>a[i-1]));
    for(let y=0;y<h;y++){
      if(!red[y].length||y===x)continue;
      if(ahead(y)<ahead(l)){
        assert(ahead(y)<ahead(l)&&ahead(l)<ahead(v));
        assert(has(l,v)&&!has(x,l)&&!has(y,v));
        certificates++;
      }
      if(ahead(y)>ahead(r)){
        assert(ahead(w)<ahead(r)&&ahead(r)<ahead(y));
        assert(has(w,r)&&!has(x,r)&&!has(w,y));
        certificates++;
      }
    }
    local++;
  }
}
for(let h=11;h<=81;h+=2){
  check(h,()=>true);
  for(let skip=0;skip<h;skip++){
    check(h,x=>x!==skip && x!==(skip+3)%h && x!==(skip+7)%h);
    edited++;
  }
}

const F=(a,b)=>3-2*Math.cos(a)-2*Math.cos(b)+2*Math.cos(a+b);
let trig=0;
for(let i=1;i<=20;i++)for(let j=1;j<=20;j++)for(let k=1;k<=20;k++){
  const [a,b,c]=[i,j,k].map(x=>x/24);
  const rhs=-8*Math.sin(a/2)*Math.sin((b-c)/2)*Math.cos((a+b+c)/2);
  assert(Math.abs(F(a,b)-F(a,c)-rhs)<1e-12);
  trig++;
}
assert(local>10000&&certificates>10000&&trig===8000);
console.log({edited,local,certificates,trig});
