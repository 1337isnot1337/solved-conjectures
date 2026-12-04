// Exact finite check for the order-24 quotient reduction of Erdős #274.
// Node.js, no dependencies. Masks on 24 labeled group elements are exact.
// For each subgroup, adjoining each other generator enumerates all subgroups.
// For every subgroup of index 4, translate its coset to the subgroup.
// All index-6 and index-8 cosets disjoint from it and each other are tried.
const per=a=>a.length?a.flatMap((x,i)=>per(a.filter((_,j)=>i!==j)).map(q=>[x,...q])):[[]];
const par=p=>p.reduce((z,x,i)=>z+p.slice(i+1).filter(y=>y<x).length,0)%2;
function setup(type){
let g,m;
if(type==="S4"||type==="A4C2"){
const ps=per([0,1,2,3]).filter(p=>type==="S4"||par(p)===0);
g=ps.flatMap(p=>type==="S4"?[[p,0]]:[[p,0],[p,1]]);
m=([p,b],[q,c])=>[q.map(i=>p[i]),b^c];
}else{
g=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)if((a*d-b*c+12)%3===1)g.push([a,b,c,d]);
g.sort((a,b)=>JSON.stringify(a)==="[1,0,0,1]"?-1:JSON.stringify(b)==="[1,0,0,1]"?1:0);
m=([a,b,c,d],[e,f,h,i])=>[(a*e+b*h)%3,(a*f+b*i)%3,(c*e+d*h)%3,(c*f+d*i)%3];
}
const map=new Map(g.map((p,i)=>[JSON.stringify(p),i]));const M=g.map(x=>g.map(y=>map.get(JSON.stringify(m(x,y)))));
const powers=g.map((_,i)=>1<<i);
const subs=new Map([[1,[0]]]);for(const [_,h] of subs)for(let i=1;i<24;i++)if(!h.includes(i)){
 let l=[...h,i],seen=new Set(l);
 for(let j=1;j<l.length;j++)for(let k=1;k<l.length;k++){const b=M[l[j]][l[k]];if(!seen.has(b)){seen.add(b);l.push(b)}}
 const mask=l.reduce((z,x)=>z|powers[x],0);if(!subs.has(mask))subs.set(mask,l);
}
const cos={};for(const h of subs.values()){let a=cos[24/h.length]??=new Set();for(let x=0;x<24;x++)a.add(h.reduce((q,y)=>q|powers[M[x][y]],0));}return {g,M,cos,subs};}

const count={}; const ALL=(1<<24)-1;const pop=m=>m?1+pop(m&(m-1)):0;
for(const type of ["S4","A4C2","SL23"]){
const {subs,cos}=setup(type);let n=0;
for(const sub of subs.values())if(sub.length===6){
 const A=sub.reduce((a,b)=>a|(1<<b),0);
 if ([...(cos[2]??[])].some(e=>!(e&A)))throw Error("halves");
 for(const c of cos[6])if(!(c&A))for(const t of cos[8])if(!(t&(c|A))){
  const X=ALL^(A|c|t), allowed=h=>[...(cos[h]??[])].filter(e=>(e&X)===e);
  const blocks=allowed(6), triples=allowed(8);
  if(allowed(4).length!==0 || blocks.length!==2 || (blocks[0]&blocks[1]))throw Error("blocks");
  if(allowed(12).some(e=>!(e&(blocks[0]|blocks[1]))))throw Error("edges");
  if(triples.some(e=>triples.some(f=>!(e&f))))throw Error("triples");
  if(pop(X)!==11)throw Error("size");
  n++;
 }
}
count[type]=n;
}
console.log(count);
