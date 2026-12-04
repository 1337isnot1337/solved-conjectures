// Node.js; exact pure-two reductions at quotient 2-part 64.
// Exact order-48 action check for Erdős #274. Run with Node.js, no dependencies.

const perm = a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(b=>[x,...b])):[[]];
const gp=perm([0,1,2,3]), ix=new Map(gp.map((p,i)=>[p.join(),i]));
const mul=gp.map(p=>gp.map(q=>ix.get(q.map(x=>p[x]).join())));
function catalog(M){
 const n=M.length, bs=Array.from({length:n},(_,j)=>1n<<BigInt(j));
 const H=new Map([[1n,[0]]]);
 for(const h of H.values())for(let x=1;x<n;x++)if(!h.includes(x)){
   const list=[...h,x];let set=list.reduce((s,j)=>s|bs[j],0n);
   for(let i=1;i<list.length;i++)for(let j=1;j<list.length;j++){const z=M[list[i]][list[j]];
     if(!(set&bs[z])){set|=bs[z];list.push(z);}
   }
   if(!H.has(set))H.set(set,list);
 }
 const cs={};
 for(const h of H.values()){
   const bucket=cs[n/h.length]??=new Set();
   for(let x=0;x<n;x++)bucket.add(h.reduce((s,y)=>s|bs[M[x][y]],0n));
 }
 return {n,H,cs,bs};
}


const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const v=(n,p)=>n%p?0:1+v(n/p,p);

const even=p=>p.reduce((s,x,i)=>s+p.slice(i+1).filter(y=>y<x).length,0)%2===0;
const ev=gp.map((p,i)=>even(p)?i:-1).filter(i=>i>=0);
const mapG=ids=>ids.map(i=>ids.map(j=>ids.indexOf(mul[i][j])));
const d8=gp.map((p,i)=>Math.floor(p[0]/2)===Math.floor(p[1]/2)?i:-1).filter(i=>i>=0);
const v4=gp.map((p,i)=>p.every((x,j)=>p[x]===j)&&p.every((x,j)=>x!==j)?i:-1).filter(i=>i>=0);v4.unshift(0);
const ids=[gp.map((_,i)=>i),ev,d8,v4], B=ids.map(mapG);
const anchors=ids.map(L=>L.reduce((m,i,j)=>m|(gp[i][0]===0?1n<<BigInt(j):0n),0n));
const cyc=gp.map((p,i)=>{let k=0;const x=[];for(let j=0;j<4;j++){x.push(k);k=(k+1)%4;} const v=([0,1,2,3]).some(s=>p.every((x,j)=>x===(j+s)%4));return v?i:-1;}).filter(i=>i>=0);
const all4=[...B,mapG(cyc)];
const Four=all4.map((M,i)=>{
 const {cs,n,bs}=catalog(M), A=i<4?anchors[i]:1n;
 return {n, opts:Object.entries(cs).flatMap(([h,S])=>[...S].filter(m=>!(m&A)).map(m=>[Number(h),bs.map((b,i)=>m&b?i:-1).filter(i=>i>=0)]))};
});

const fiber=gp.map((_,i)=>Math.min(...v4.map(k=>mul[i][k])));

const A=anchors[0],{cs,bs}=catalog(B[0]);
const at=m=>bs.map((b,i)=>m&b?i:-1).filter(i=>i>=0);
const mask=I=>I.reduce((m,i)=>m|bs[i],0n);
const E=[...cs[6]].filter(e=>!(e&A));
let pairs=0,aligned=0,third=0;
for(const U of E)for(const V of E){
 if(new Set(at(U|V).map(i=>fiber[i])).size!==4)continue;
 pairs++;
 const special=at((1n<<24n)-1n).filter(i=>at(U|V).some(j=>fiber[i]===fiber[j])&&!(bs[i]&(A|U|V)));
 if(special.length!==4)throw new Error("four special points expected");
 const maskOf=par=>mask(special.filter(i=>even(gp[i])===par));
 const P=[false,true].map(par=>[...cs[8]].filter(q=>(q&maskOf(par))===maskOf(par)&&at(q).every(i=>even(gp[i])===par)));
 if(P.some(q=>q.length===0))continue;
 if(P.some(q=>q.length!==1))throw new Error("parity line not unique");
 aligned++;
 for(const W of E)if(!(W&(U|V))){
    if(W&(P[0][0]|P[1][0]))throw new Error("third edge meets a special cell");
    third++;
 }
}
if(pairs!==36||aligned!==36||third!==36)throw new Error(JSON.stringify({pairs,aligned,third}));
console.log({pairs,aligned,third});
