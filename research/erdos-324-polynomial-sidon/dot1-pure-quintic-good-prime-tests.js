// Exact tables of small good-prime unit fibers and of binary quartic values.
const P=(x,z)=>5*x**4+10*x*x*z*z+z**4;
const ps=[7,11,13,17,19,23,29,31];
const tables=[];
for(const p of ps){
 const mod=x=>((x%p)+p)%p, vals=Array.from({length:p},(_,x)=>mod(P(x,1)));
 const fifth=new Set(Array.from({length:p-1},(_,i)=>(i+1)**5%p));
 const fail=[],onlySingular=[];
 for(let q=1;q<p;q++){
  let exists=false,smooth=false;
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(q*vals[x]-vals[y])===0){
   exists=true;if(mod(x*(x*x+1))!==0||mod(y*(y*y+1))!==0)smooth=true;
  }
  if(Array.from({length:p},(_,y)=>y).some(y=>mod(y**4-q)===0))exists=smooth=true;
  if(!exists)fail.push(q);else if(!smooth)onlySingular.push(q);
 }
 const Pvals=new Set();
 for(let x=0;x<p;x++)for(let z=0;z<p;z++)Pvals.add(mod(P(x,z)));
 const normFail=Array.from({length:p-1},(_,i)=>i+1).filter(u=>!Pvals.has(5*u%p));
 if(fail.length||onlySingular.length||normFail.length)throw Error("failed coverage at "+p);
 tables.push({p,fail,failFifth:fail.filter(q=>fifth.has(q)),onlySingular,normFail});
}
console.log(tables);
