// Node.js, no dependencies: enumerate the subgroups and quotient orders of A5.
const report=console.log;
function catalog(M){
 const n=M.length, bs=Array.from({length:n},(_,j)=>1n<<BigInt(j));
 const H=new Map([[1n,[[0],[]]]]);
 for(const [h,g] of H.values()){
  const hm=new Set(h);
  for(let x=1;x<n;x++)if(!hm.has(x)){
   const gs=[...g,x],list=[0];let set=1n;
   for(const a of list)for(const b of gs){const z=M[a][b];
    if(!(set&bs[z])){set|=bs[z];list.push(z);}
   }
   if(!H.has(set))H.set(set,[list,gs]);
  }
 }
 const cs={};
 for(const [h] of H.values()){
   const bucket=cs[n/h.length]??=new Set();
   for(let x=0;x<n;x++)bucket.add(h.reduce((s,y)=>s|bs[M[x][y]],0n));
 }
 return {n,H,cs,bs};
}



const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(q=>[x,...q])):[[]];
const a=perm([0,1,2,3,4]).filter(a=>a.reduce((k,z,i)=>k+a.slice(i+1).filter(q=>q<z).length,0)%2===0);
const lookup=new Map(a.map((p,i)=>[p.join(),i]));
const M=a.map(p=>a.map(q=>lookup.get(q.map(x=>p[x]).join())));
const inv=M.map(m=>m.indexOf(0));
const {H}=catalog(M), h=[...H.values()].map(q=>q[0]);
const out=new Map();
for(const A of h){
 const s=A.length, AS=new Set(A);
 let b=out.get(s);if(!b){b=[0,new Set()];out.set(s,b);}b[0]++;
 for(const K of h)if(K.every(z=>AS.has(z))){
  const S=new Set(K);
  if(A.every(z=>K.every(y=>S.has(M[M[z][y]][inv[z]]))))b[1].add(s/K.length);
 }
}
report([...out].map(([s,[n,b]])=>[s,n,[...b].sort((a,b)=>a-b)]).sort((a,b)=>a[0]-b[0]));
