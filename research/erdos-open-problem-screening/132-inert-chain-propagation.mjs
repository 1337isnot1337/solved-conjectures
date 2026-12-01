// Erdős #132: exact six-shift arithmetic, ray accounting, and clean-chain walks.
import assert from 'node:assert/strict';
const Q=(a,b)=>a*a+a*b+b*b,key=(x,y)=>x+','+y;
const roots=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
const S=[1,2,4,5,8,10,16,20,25,32,40,50,64,80,100,125];
let normCases=0, mixed=0, chains=0, walkStarts=0, successes=0;
for(const m of S){
  let found=0;
  for(let x=-2*m;x<=2*m;x++)for(let y=-2*m;y<=2*m;y++)if(Q(x,y)===m*m){
    assert.ok(roots.some(([a,b])=>a*m===x&&b*m===y));found++;
  }
  assert.equal(found,6);normCases++;
}
for(let h=0;h<30;h++){
  const G=[];
  for(let x=-10;x<=10;x++)for(let y=-8;y<=8;y++)if((x*11+y*17+h*5)%19!==0)G.push([x,y]);
  const shells=[9,12].map(r=>{const a=[];for(let x=-15;x<=15;x++)for(let y=-15;y<=15;y++)if(Q(x,y)===r*r)a.push([x,y]);return a;});
  for(const [x,y] of G){
    let count=0;
    for(const L of shells)for(const [u,v] of L)count+=+S.some(m=>Q(u-x,v-y)===m*m);
    assert.ok(count<=12);mixed+=count;
  }
}
for(const base of [1,5,25])for(let mask=0;mask<12;mask++){
  const G=new Map(),J=3,T=1<<J;
  for(let i=0;i<32;i++)for(let j=0;j<29;j++)if((i*11+j*17+mask*5)%71!==0)
    G.set(key(base*i,base*j),[base*i,base*j]);
  const B=Array.from({length:J},(_,j)=>new Set([...G].filter(([k,[x,y]])=>
      roots.some(([u,v])=>!G.has(key(x+u*(base<<j),y+v*(base<<j))))).map(([k])=>k)));
  const err=2*B.reduce((a,b)=>a+b.size,0);
  for(let a=0;a<T;a++)for(let b=0;b<T;b++){
    const steps=[];
    for(const [v,i] of [[a,0],[b,1]])for(let j=0;j<J;j++)if(v>>j&1)steps.push([i,j]);
    let ok=0;
    for(const [x0,y0] of G.values()){
      let x=x0,y=y0;walkStarts++;
      for(const [i,j] of steps){
        if(B[j].has(key(x,y)))break;
        if(i)y+=base<<j;else x+=base<<j;
      }
      if(x===x0+base*a&&y===y0+base*b)ok++;
    }
    assert.ok(ok>=G.size-err);successes+=ok;
  }
  chains++;
}
console.log(JSON.stringify({normCases,mixed,chains,walkStarts,successes}));
