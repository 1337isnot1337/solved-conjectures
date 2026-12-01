// Erdős #132. Exact data for the one-projection argument.
// Run with node; tests arithmetic identities, not the geometric counting theorem.
import assert from "node:assert/strict";
const add=([a,b],[c,d])=>[a+c,b+d];
const sub=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c-3n*b*d,a*d+b*c];
const conj=([a,b])=>[a,-b];
const norm=([a,b])=>a*a+3n*b*b;
const scale=(x,d)=>x.map(a=>a*d);
const grid=L=>Array.from({length:(2*L+1)**2},(_,i)=>[
 BigInt(Math.floor(i/(2*L+1))-L),BigInt(i%(2*L+1)-L)]);
function linearSolution(input) {
 const A=input.map(x=>x.slice()), pivots=[];
 for(let col=0;col<6;++col){
   const j=pivots.length, k=A.findIndex((r,i)=>i>=j&&r[col]!==0n);
   if(k<0)continue;
   [A[j],A[k]]=[A[k],A[j]];
   const p=A[j];
   for(let i=j+1;i<A.length;++i){
     const r=A[i], c=r[col];
     if(c)A[i]=r.map((a,h)=>a*p[col]-c*p[h]);
   }
   pivots.push(col);
 }
 for(let j=pivots.length;j<A.length;++j)assert.equal(A[j][6],0n);
 let nums=Array(6).fill(0n), den=1n;
 for(let j=pivots.length-1;j>=0;--j){
   const row=A[j], c=pivots[j], num=row[6]*den-
     nums.reduce((s,a,h)=>s+a*row[h],0n);
   nums=scale(nums,row[c]);den*=row[c];nums[c]=num;
 }
 for(const row of input)assert.equal(nums.reduce((s,a,i)=>s+a*row[i],0n),den*row[6]);
 return [nums,den];
}
function group(pts,key){
 const m=new Map();
 for(const x of pts)for(const y of pts){
   const k=key(x,y), g=m.get(k);
   if(g)g.push([x,y]);else m.set(k,[[x,y]]);
 }
 return m.values();
}
let quarterTurn=0,hugeRational=0,ordinaryRational=0,nontrivial=0,projection=0;
for(let L=1;L<=6;++L){
 const pts=grid(L);
 for(const [H,J] of [[0n,0n],[0n,3n],[1n<<91n,0n],[2n,-5n]]){
   for(const g of group(pts,([u,v],[s,r])=>[
      u*u+3n*v*v+s*s+3n*r*r+2n*H*H+5n*J*J,
      2n*(u*r-v*s),2n*H*u,2n*H*r,-2n*J*s,2n*J*v].join(","))){
     const [x0,y0]=g[0], w=mul(x0,conj(y0))[1];
     if(g.length>1)nontrivial++;
     for(const [x,y] of g){
       const h=sub(x,x0), j=sub(y,y0);
       assert.equal(mul(h,conj(j))[1]+mul(h,conj(y0))[1]+mul(x0,conj(j))[1],0n);
       assert.equal(mul(x,conj(y))[1],w);
       quarterTurn++;
     }
   }
 }
 for(const m of [2n,(1n<<100n)+7n]){
   const D=m*m+3n, A=m*m-3n, B=2n*m;
   assert.equal(norm([A,B]),D*D);
   const shift=[17n,3n], key=(x,y)=>norm(sub(scale(add(shift,x),D),mul([A,B],y)));
   for(const g of group(pts,key)){
     if(m===2n){ordinaryRational+=g.length;continue;}
     hugeRational+=g.length;
     if(g.length>1)nontrivial++;
     const [x0,y0]=g[0], d=sub(scale(add(shift,x0),D),mul([A,B],y0));
     const dy=mul(conj(d),[A,B]);
     // Write N(h)+N(j)=a*2 Re(h conj j)+beta*2 Im_K(h conj j)+linear.
     // a=A/D, beta=3B/D and all six coefficients use D^2 as common denominator.
     const original=[A*D,3n*B*D,-2n*d[0]*D,-6n*d[1]*D,2n*dy[0],-6n*dy[1]];
     const rows=g.map(([x,y])=>{
       const h=sub(x,x0),j=sub(y,y0), [r,s]=mul(h,conj(j));
       return [2n*r,2n*s,...h,...j,norm(h)+norm(j)];
     });
     for(const row of rows)assert.equal(original.reduce((s,a,i)=>s+a*row[i],0n),D*D*row[6]);
     const [z,Q]=linearSolution(rows);
     const diff=z.map((a,i)=>a*D*D-Q*original[i]);
     assert(diff[0]!==0n||diff[1]!==0n);
     for(const row of rows)assert.equal(diff.reduce((s,a,i)=>s+a*row[i],0n),0n);
     projection+=rows.length;
   }
 }
}
assert(projection>0&&nontrivial>0);
console.log({quarterTurn,hugeRational,ordinaryRational,nontrivial,projection});
