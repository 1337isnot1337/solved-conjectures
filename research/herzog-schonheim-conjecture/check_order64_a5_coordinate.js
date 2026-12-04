// Exact small A5 coordinate observation for the final regular order-64 branch.
function permutations(a) {
  if (!a.length) return [[]];
  return a.flatMap((v,i)=>permutations(a.filter((x,j)=>i!==j)).map(s=>[v,...s]));
}
const G=permutations([0,1,2,3,4]).filter(a=>a.reduce((s,x,i)=>s+a.slice(i+1).filter(y=>y<x).length,0)%2===0);
const index=new Map(G.map((x,i)=>[x.join(""),i]));
const mul=(i,j)=>index.get(G[j].map(x=>G[i][x]).join(""));
const e=index.get("01234");
function closure(gens) {
  const list=[e], seen=new Set(list);
  for (const a of list) for (const b of gens) {
    const c=mul(a,b);
    if (!seen.has(c)) {seen.add(c);list.push(c);}
  }
  return list.sort((a,b)=>a-b);
}
const subs=[[e]], known=new Set([String([e])]);
for (const a of subs) for (let g=0;g<60;g++) if(!a.includes(g)) {
  const b=closure([...a,g]), k=String(b);
  if(!known.has(k)){known.add(k);subs.push(b);}
}
const mask=a=>a.reduce((s,i)=>s|1n<<BigInt(i),0n);
const cosets={};
for(const h of subs){
  const n=60/h.length, set=cosets[n]??=new Set();
  for(let g=0;g<60;g++)set.add(mask(h.map(q=>mul(g,q))));
}
const a=mask(subs.find(x=>x.length===10));
const anchors=[...cosets[10]].filter(b=>!(a&b));
function fits(ks,used,i=0) {
  return i===ks.length || [...cosets[ks[i]]].some(c=>!(used&c)&&fits(ks,used|c,i+1));
}
const counts={subgroups:subs.length,anchors:anchors.length,
  extra66:anchors.filter(b=>fits([6,6],a|b)).length,
  extra666:anchors.filter(b=>fits([6,6,6],a|b)).length,
  extra6612:anchors.filter(b=>fits([6,6,12],a|b)).length,
  extra6Triple12:anchors.filter(b=>fits([6,12,12,12],a|b)).length,
  extra15Five12:anchors.filter(b=>fits([15,12,12,12,12,12],a|b)).length};
if(String(Object.values(counts))!=="59,50,50,0,0,0,0")throw Error(JSON.stringify(counts));
console.log(counts);
