'use strict';
const assert=require('node:assert/strict');
let profiles=0,pairs=0,masks=0,near=0,deep=0,shapes=0;
function* parts(min,n,cap) {
  if(!n){yield [];return;}
  for(let x=min;x<=Math.min(7,Math.floor(cap/n));x++)
    for(const q of parts(x,n-1,cap-x)) yield [x,...q];
}
for(let m=2;m<=6;m++) for(const lens of parts(2,m,13)){
  ++profiles;
  let n=1; const es=[], paths=[];
  for(let i=0;i<m;i++){
    const p=[0];for(let j=0;j<lens[i];j++)p.push(n++);p.push(0);paths.push(p);
    for(let j=1;j<p.length;j++)es.push([p[j-1],p[j],i]);
  }
  const J=n-1;
  for(let i=0;i<es.length;i++)for(let j=i+1;j<es.length;j++){
    let seen=1,prior;
    do{
      prior=seen;
      es.forEach(([a,b],k)=>{if(k!==i&&k!==j&&seen&((1<<a)|(1<<b)))seen|=(1<<a)|(1<<b);});
    }while(prior!==seen);
    assert.equal(seen===(1<<n)-1,es[i][2]!==es[j][2]); ++pairs;
  }
  for(let mask=2;mask<1<<n;mask+=2){
    const has=v=>!!(mask&(1<<v)); let k=0, s=0, rho=0, nearby=false;
    for(const p of paths){
      let wasO=false,touched=false;
      for(const v of p.slice(1,-1)){
        if(has(v)){++k;wasO=false;touched=true;}
        else if(!wasO){++rho;wasO=true;}
      }
      if(touched) ++s;
      if(has(p[1])||has(p.at(-2)))nearby=true;
    }
    const t=Math.ceil((J+1)/2);
    if(k<t)continue;
    const middles=es.filter(([a,b])=>a&&b&&!has(a)&&!has(b)).length;
    assert.equal(middles,J-k-rho); ++masks;
    if(nearby){
      ++near;
      if(k<J)assert(1+middles<t);
      else assert.equal(es.filter(([a,b])=>!has(a)&&!has(b)).length,0);
    }else{
      ++deep;
      assert(rho>=m+s);assert(t-middles>=m+s+1);
      const touching=es.filter(([a,b])=>has(a)||has(b)).length;
      assert(touching>=k+s);assert(es.length-touching<t+m);
    }
  }
}
for(let t=1;t<=60;t++)for(let u=0;u<t;u++)
for(let m=2;2*m<=2*t-u-1;m++)for(let r=1;r<=m;r++){
  ++shapes;
  assert((2*t-1+m)-(2*t+r)<2*(m-r));
}
assert(deep&&near&&shapes);
console.log(JSON.stringify({profiles,pairs,masks,near,deep,shapes}));
