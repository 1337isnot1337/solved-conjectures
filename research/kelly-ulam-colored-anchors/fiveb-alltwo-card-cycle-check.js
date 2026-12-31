// Exact structural certificate for the all-two 5b circuit, balanced signs.
// No parent graph-order enumeration: only six forced support sites and <=2
// additional sites on non-involutory cycles; arbitrary outside remains.
const perms=a=>a.length?a.flatMap((v,i)=>perms(a.slice(0,i).concat(a.slice(i+1))).map(p=>[v,...p])):[[]];
const sign=[1,-1,1,-1,1,-1], type=[0,0,1,1,2,2];
const row=sign.map((s,i)=>[[0,1],[1,0],[-1,-1]][type[i]].map(x=>x*s));
function cycles(p){
 let seen=new Set(),out=[];
 for(let i=0;i<p.length;i++){
  if(seen.has(i))continue;
  let c=[];for(let j=i;!seen.has(j);j=p[j]){seen.add(j);c.push(j)}out.push(c)
 }return out
}
const results=[];
for(let U of [1,-1])for(let T of [0,1])for(let C=0;C<=2;C++){
 const N=6+C,rr=[...row,...Array.from({length:C},()=>[0,0])];
 const ps=perms([...Array(N).keys()]).filter(p=>{
  let cs=cycles(p);
  if(cs.some(c=>c.length<3))return false;
  if(cs.reduce((s,c)=>s+c.length-(c.length%2?1:2),0)!==4)return false;
  return cs.every(c=>[0,1].every(j=>
   c.reduce((s,k)=>s+rr[k][j],0)===0 &&
   (c.length%2||c.reduce((s,k,i)=>s+rr[k][j]*(-1)**i,0)===0)));
 });
 function A(i,j,prime){
  if(i===j)return 0;
  let t=type[i],u=type[j];if(t===u)return T;
  let pair=[t,u].sort().join("");
  let eq=pair==="01"?!prime:pair==="02"?U===1:prime;
  return +(eq?sign[i]===sign[j]:sign[i]!==sign[j]);
 }
 function adj(s,t,prime){
  let eq=t===0?prime:t===1?U===1:!prime;
  return +(eq?s===1:s===-1);
 }
 const prof=[];
 for(let s of [-1,1]){
  let old=sign.map((v,i)=>+(v*s===[1,-1,U][type[i]]));
  let ne=sign.map((v,i)=>+(v*s===[-1,1,U][type[i]]));
  prof.push({name:"e"+s,old,ne});
 }
 for(let k=0;k<8;k++){let v=type.map(t=>k>>t&1);prof.push({name:"x"+k,old:v,ne:v})}
 for(let s of [-1,1]){let v=sign.map(v=>+(v===s));prof.push({name:"xS"+s,old:v,ne:v})}
 prof.push({name:"b-",old:sign.map((s,i)=>adj(-s,type[i],false)),ne:sign.map((s,i)=>adj(-s,type[i],true))});
 const cases=[];
 for(let p of ps){
  let comb=C===0?[[]]:C===1?prof.map(x=>[x]):prof.flatMap(x=>prof.map(y=>[x,y]));
  for(let xs of comb){
   if(xs.filter(x=>x.name==="b-").length>1)continue;
   for(let edge=0;edge<(C===2?2:1);edge++){
    function f(i,j,z){
     if(i===j)return 0;if(i<6&&j<6)return A(i,j,z);
     if(i>=6&&j>=6)return edge;
     if(i>=6)[i,j]=[j,i];
     return xs[j-6][z?"ne":"old"][i];
    }
    let ok=true;
    for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)
     if(f(i,j,false)!==f(p[i],p[j],true))ok=false;
    if(ok)cases.push({p,cols:xs.map(x=>x.name),edge,cycles:cycles(p)});
   }
  }
 }
 results.push({U,T,C,struct:ps.length,count:cases.length,cases});
}
const expected=[
 [1,0,0,16,2],[1,0,1,12,0],[1,0,2,12,0],
 [1,1,0,16,2],[1,1,1,12,2],[1,1,2,12,0],
 [-1,0,0,16,2],[-1,0,1,12,2],[-1,0,2,12,0],
 [-1,1,0,16,2],[-1,1,1,12,0],[-1,1,2,12,0]
];
if(JSON.stringify(results.map(r=>[r.U,r.T,r.C,r.struct,r.count]))!==JSON.stringify(expected))
 throw new Error("Unexpected structural result");
console.log(JSON.stringify(results,null,2));
