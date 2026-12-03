import assert from "node:assert/strict";
// Erdős #132: exact algebra checks for the all-quadratic-motion reduction.
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
const conj=([a,b])=>[a,-b], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const norm=([a,b])=>a*a+b*b, scale=(v,s)=>v.map(a=>a*s);
const same=(a,b)=>String(a)===String(b), zero=v=>norm(v)===0;
const rev=p=>[...p].reverse().map(conj);
const prod=([a,b],[c,d])=>[mul(a,c),add(mul(a,d),mul(b,c)),mul(b,d)];
const signature=([a,b,c])=>[norm(a)+norm(b)+norm(c),...add(mul(b,conj(a)),mul(c,conj(b))),...mul(c,conj(a))];
let spectral=0,middle=0,parallel=0;
for(let n=2;n<=14;n++)for(let x=-n+1;x<n;x++)for(let y=1;y<n;y++){
 const a=[x,y];if(norm(a)>=n*n)continue;
 const ab=conj(a), inA=[scale(a,-1),[n,0]],outB=[[n,0],scale(a,-1)];
 const m=prod(inA,outB),p=prod(inA,[scale(ab,-1),[n,0]]);
 assert(same(m[0],m[2]));assert(same(rev(m)[0],rev(m)[2]));
 assert(same(signature(m),signature(p))&&same(signature(m),signature(rev(m))));
 assert(norm(m[0])===norm(rev(m)[0]));
 assert(p.every(z=>z[1]===0)&&rev(p).every(z=>z[1]===0));
 for(const s of [-7,-2,0,2,7]){
   assert(norm(add(m[1],scale(m[0],s)))===norm(add(rev(m)[1],scale(rev(m)[0],s))));
   middle++;
 }
 spectral++;
}
function det([a,b],[c,d]){return a*d-b*c}
for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++)for(let u=-5;u<=5;u++)for(let v=-5;v<=5;v++){
 const a=[x,y], b=[u,v];if(!det(a,b))continue;
 for(let r=-2;r<=2;r++)for(let s=-2;s<=2;s++){
   const p=scale(a,r), q=scale(b,s);
   assert((det(sub(p,q),sub(a,b))===0)===(r===s));parallel++;
 }
}
assert(spectral>0&&parallel>0);
console.log({spectral,middle,parallel});
