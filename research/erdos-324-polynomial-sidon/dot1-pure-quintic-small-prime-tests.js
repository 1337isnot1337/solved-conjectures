// Exhaust projective charts at 2,3,5 for unit q, plus the normalized 2-adic image.
const P=(x,z)=>5*x**4+10*x*x*z*z+z**4;
const expected=(p,q)=>p===2||q%p===1;
const cases=[];
for(const [p,M] of [[2,256],[3,81],[5,125]]){
 const vals=new Set(Array.from({length:M},(_,x)=>P(x,1)%M));
 let checked=0;
 for(let q=1;q<M;q++)if(q%p){
  let ok=[...vals].some(x=>vals.has(q*x%M));
  if(!ok)for(let z=0;z<M&&!ok;z+=p)for(let y=0;y<M&&!ok;y++)
   ok=(q*P(1,z)-P(y,z))%M===0||(q*P(y,z)-P(1,z))%M===0;
  if(ok!==expected(p,q))throw Error([p,M,q,ok].join(","));
  checked++;
 }
 cases.push({p,M,checked});
}
for(let M=8;M<=4096;M*=2){
 const odds=new Set(Array.from({length:M},(_,h)=>(1+10*h+20*h*h)%M));
 if(odds.size!==M/2||[...odds].some(x=>x%2===0))throw Error("wrong 2-adic image");
}
console.log(cases);
