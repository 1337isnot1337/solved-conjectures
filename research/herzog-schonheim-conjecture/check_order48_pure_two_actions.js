// Exact order-48 action check for Erdős #274. Run with Node.js, no dependencies.

const perm = a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(b=>[x,...b])):[[]];
const gp=perm([0,1,2,3]), ix=new Map(gp.map((p,i)=>[p.join(),i]));
const mul=gp.map(p=>gp.map(q=>ix.get(q.map(x=>p[x]).join())));
function cocycles(mul){
  const n=mul.length, variables=(n-1)**2;
  const mon=Array.from({length:variables},(_,j)=>1n<<BigInt(j));
  const u=(x,y)=>x&&y?mon[(x-1)*(n-1)+y-1]:0n;
  const rows=Array(variables).fill(0n);
  for(let x=1;x<n;x++)for(let y=1;y<n;y++)for(let z=1;z<n;z++){
    let r=u(x,y)^u(mul[x][y],z)^u(y,z)^u(x,mul[y][z]);
    while(r){
      const pivot=r&-r, j=pivot.toString(2).length-1;
      if(rows[j])r^=rows[j];else {rows[j]=r;break}
    }
  }
  const span=Array(variables).fill(0n), qs=[];
  function extend(v){
    while(v){
      const b=v&-v,i=b.toString(2).length-1;
      if(span[i])v^=span[i];else{span[i]=v;return true;}
    }
    return false;
  }
  for(let z=1;z<n;z++){
    let v=0n;
    for(let x=1;x<n;x++)for(let y=1;y<n;y++)
      if(((x===z?1:0)^(y===z?1:0)^(mul[x][y]===z?1:0)))v^=u(x,y);
    extend(v);
  }
  function parity(x){let k=0;while(x){k^=1;x&=x-1n;}return k;}
  for(let j=0;j<variables;j++)if(!rows[j]){
    let v=mon[j];
    for(let i=variables-1;i>=0;i--)if(rows[i]&&parity(rows[i]&v))v^=mon[i];
    if(extend(v))qs.push(v);
  }
  const representatives=[0n];for(const x of qs)representatives.push(...representatives.map(y=>y^x));
  return representatives.map(c=>Array.from({length:2*n},(_,i)=>Array.from({length:2*n},(_,j)=>2*mul[i>>1][j>>1]+((i^j^Number(!!(c&u(i>>1,j>>1))))&1))));
}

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

function a4Extensions(){
 const groups=[];
 for(const kind of ["C4","V4"]){
  const add=kind==="C4"?(x,y)=>(x+y)%4:(x,y)=>x^y;
  const autos=kind==="C4"?[[0,1,2,3]]:[[0,1,2,3],[0,2,3,1],[0,3,1,2]];
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)if(add(c,c)===0){
    const p=(x,y)=>{
      const u=x>>3,v=x>>2&1,r=y>>3,s=y>>2&1;
      let z=add(x&3,y&3);if(u&r)z=add(z,a);if(v&s)z=add(z,b);if(v&r)z=add(z,c);
      return ((u^r)<<3)|((v^s)<<2)|z;
    };
    const M=Array.from({length:16},(_,i)=>Array.from({length:16},(_,j)=>p(i,j)));
    for(const alpha of autos)for(let t=0;t<4;t++){
      const f=Array.from({length:16},(_,x)=>p(p(alpha[x&3],x>>3?4:0),x>>2&1?12+t:0));
      if(f.some((z,i)=>f[f[z]]!==i)||M.some((r,i)=>r.some((z,j)=>f[z]!==p(f[i],f[j]))))continue;
      const G=Array.from({length:48},(_,i)=>Array.from({length:48},(_,j)=>{
        let z=j%16;for(let k=0;k<(i>>4);k++)z=f[z];
        return 16*(((i>>4)+(j>>4))%3)+p(i%16,z);
      }));
      groups.push({kind,a,b,c,t,alpha,G});
    }
  }
 }
 return groups;
}

const assert=(cond,msg)=>{if(!cond)throw Error(msg);};
function verify(M,A){
 const {cs}=catalog(M),opts=(h,X)=>[...(cs[h]??[])].filter(x=>!(x&X));
 const counts={anchors:0,skip12:0,with16:0};
 assert(opts(2,A).length===0,"index 2");
 for(const C of opts(6,A))for(const D of opts(8,A|C)){
  counts.anchors++;const X=A|C|D, blocks=opts(6,X);
  assert(opts(4,X).length===0,"index 4 after anchors");
  assert(blocks.length===2&&!(blocks[0]&blocks[1]),"two disjoint index-6 blocks");
  assert(opts(12,X).every(L=>L&(blocks[0]|blocks[1])),"index 12 hits a block");
  for(const E of blocks){
   const F=blocks.find(x=>x!==E);
   for(const Y of [...opts(8,X|F),...opts(24,X|F|E)]){
     counts.skip12++;
     assert(opts(16,X|E|F|Y).length===0,"index 16 survives 18,30,24");
   }
  }
  for(const L of opts(12,X))for(const J of opts(16,X|L)){
    counts.with16++;const Y=X|L|J,U=opts(16,Y);
    assert(opts(8,Y).length===0,"index 8 after 12 and 16");
    assert(U.every(x=>U.every(y=>x&y)),"disjoint index 16 cosets");
  }
 }
 return counts;
}
const s4=cocycles(mul).map(M=>[M,gp.reduce((s,p,i)=>s|(p[0]===0?3n<<BigInt(2*i):0n),0n)]);
const a4=a4Extensions().map(({G})=>[G,15n|(15n<<16n)|(15n<<32n)]);
assert(s4.length===4&&a4.length===32,"unexpected number of templates");
for(const [type,L] of [["S4",s4],["A4",a4]]){
 const values=L.map(([M,A])=>verify(M,A));
 const totals=Object.fromEntries(Object.keys(values[0]).map(k=>[k,values.reduce((a,b)=>a+b[k],0)]));
 console.log(type,L.length,totals);
}
