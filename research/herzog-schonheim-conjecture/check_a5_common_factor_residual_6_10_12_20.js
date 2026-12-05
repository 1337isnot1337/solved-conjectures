
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>j!==i)).map(s=>[x,...s])):[[]];
const A=perm([0,1,2,3,4]).filter(p=>p.reduce((n,a,i)=>n+p.slice(i+1).filter(x=>x<a).length,0)%2===0);
const idx=new Map(A.map((x,i)=>[x.join(),i])),M=A.map(a=>A.map(b=>idx.get(b.map(i=>a[i]).join())));
const bit=A.map((_,i)=>1n<<BigInt(i)), sub=new Map([[1n,[0]]]);
for(const [m,l] of sub)for(let x=1;x<60;x++)if(!(m&bit[x])){
 let s=m|bit[x],g=[...l,x];
 for(let i=1;i<g.length;i++)for(let j=1;j<g.length;j++){const y=M[g[i]][g[j]];if(!(s&bit[y])){s|=bit[y];g.push(y);}}
 if(!sub.has(s))sub.set(s,g);
}
const cat={};
for(const [m,l] of sub)for(let x=0;x<60;x++){
 const s=l.reduce((z,y)=>z|bit[M[x][y]],0n);
 (cat[60/l.length]??=new Set()).add(s);
}

const pack=new Set();
const first=[...cat[6]][0];
function dfs(i,mask){
 if(i===3){pack.add(mask);return;}
 const d=[10,12,20][i];
 for(const z of cat[d])if(!(z&mask))dfs(i+1,mask|z);
}
dfs(0,first);
let best5=0,best6=0;
for(const mask of pack){
 const n5=[...cat[5]].filter(z=>!(mask&z)).length;
 const n6=[...cat[6]].filter(z=>!(mask&z)).length;
 best5=Math.max(best5,n5);best6=Math.max(best6,n6);
}
console.log(pack.size,best5,best6);
if(pack.size!==18800||best5!==0||best6!==1)throw Error("A5 residual count");