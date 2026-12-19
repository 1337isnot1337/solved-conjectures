/* Verify K_p=(2p-1+a_p)/3 by exact finite-field counts. */
let verified=0;
for(let p=5;p<=1499;p+=2){
  let prime=true;
  for(let j=2;j*j<=p;j++)if(p%j===0){prime=false;break;}
  if(!prime)continue;
  const mod=x=>(x%p+p)%p,sq=new Set();
  for(let x=1;x<p;x++)sq.add(mod(x*x));
  const ch=x=>mod(x)===0?0:sq.has(mod(x))?1:-1;
  let K=0,a=0;
  for(let b=0;b<p;b++) {
    for(let y=1;y<p;y++)if(mod(y*y*y+b*b*y+4)===0){K++;break;}
    a-=ch(-b*b*b-108);
  }
  if(3*K!==2*p-1+a)throw Error(JSON.stringify({p,a,K}));
  verified++;
}
console.log(JSON.stringify({verified}));
