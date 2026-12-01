// Erdős dot 2: biquadratic distance diagnostic, not an all-orders proof.
// All keys are exact integer coefficient tuples, with one common scale.
function coeff(d,e,H,K,u,v,x,y){
  const X=H-u;
  return [X*X+K*K+d*v*v+e*(x*x+y*y),-2*K*v,2*X*x+2*K*y,-2*v*y];
}
function slow(d,e,a,b){
  const c=[0,0,0,0];
  for(let k=0;k<2;k++)for(let i=0;i<4;i++)for(let j=0;j<4;j++){
    const meet=i&j;
    c[i^j]+=(a[k][i]-b[k][i])*(a[k][j]-b[k][j])*
      ((meet&1)?d:1)*((meet&2)?e:1);
  }
  return c;
}
const tau=n=>{let k=0;for(let i=1;i*i<=n;i++)if(n%i===0)k+=i*i===n?1:2;return k;};
let checks=0,zero=0,modelChecks=0,singletons=0;
for(const [d,e] of [[2,3],[3,15],[6,10]])for(const H of [-1,0,2])for(const K of [-2,0,1]){
  const bags=new Map;
  for(let u=-4;u<=4;u++)for(let v=-4;v<=4;v++){
    if(!v)continue;
    for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++){
      if(!K&&!y)continue;
      const c=coeff(d,e,H,K,u,v,x,y),key=c.join(',');
      if(key!==slow(d,e,[[u,0,0,0],[0,v,0,0]],[[H,0,x,0],[K,0,y,0]]).join(','))
        throw Error('coefficient formula');
      const b=bags.get(key)||[0,0,0,c[3]];
      b[0]++;b[1]+=Number(H-u>0);b[2]+=Number(x>0);bags.set(key,b);
      checks++;
    }
  }
  for(const [m,plusU,plusX,p] of bags.values()){
    const limit=K?1:2*tau(Math.abs(p/2));
    if(m>2*limit||plusU>limit||plusX>limit)
      throw Error('cross multiplicity');
    zero+=Number(!K);
  }
}
for(const M of [4,6,8,10,12]){
  const L=3*M/2,H=12*M,X=[],mark=[];
  for(let i=0;i<M;i++)for(let j=0;j<L;j++){
    X.push([[4*i+2*j,0,0,0],[0,2*j,0,0]]);
    mark.push(j>0?1:0);
  }
  for(const eps of [0,1])for(let i=0;i<M;i++)for(let j=0;j<M;j++){
    X.push([[4*H,0,2*i+eps,0],[eps,0,2*j,0]]);
    mark.push(eps?2:0);
  }
  const hist=new Map,claimed=new Set;
  for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
    const key=slow(3,15,X[i],X[j]).join(',');
    hist.set(key,(hist.get(key)||0)+1);
    if(mark[i]===1&&mark[j]===2)claimed.add(key);
    modelChecks++;
  }
  if(claimed.size!==M**3*(L-1)||[...claimed].some(k=>hist.get(k)!==1))
    throw Error('global singleton claim');
  singletons+=claimed.size;
}
console.log({checks,zero,modelChecks,singletons});
