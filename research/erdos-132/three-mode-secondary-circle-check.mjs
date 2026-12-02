import assert from "node:assert/strict";
// Erdős #132: exact checks of the rank-three quadratic second-circle formula.
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d];
const conj=([a,b])=>[a,-b],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const scale=(v,s)=>v.map(a=>a*s), norm=([a,b])=>a*a+b*b;
const eq=(a,b)=>String(a)===String(b);
function F([a,m,b]){
  return [norm(a)-norm(m),norm(b)-norm(m),...sub(mul(conj(a),m),mul(conj(m),b))];
}
let checks=0, crossing=0, disjoint=0, tangencies=0, infinity=0;
for(let u=-5;u<=5;u++)for(let v=-5;v<=5;v++){
 const C=[u,v],N=norm(C);
 if(!N)continue;
 for(let x=-10;x<=10;x++)for(let y=-10;y<=10;y++){
  const w=[x,y], R=norm(w);
  if(!R)continue;
  for(let A=-10;A<=10;A++){
   if(!A || (R-N)%A)continue;
   const B=(R-N)/A;
   const Xa=mul(conj(C),add([A,0],w)),Xb=scale(mul(C,add([B,0],w)),-1);
   assert(eq(F([Xa,[N,0],Xb]),scale([A,B,u,v],N*(A+B+2*x))));
   assert(eq(add(add(mul(C,Xa),mul(conj(C),Xb)),[(B-A)*N,0]),[0,0]));
   assert(4*R-(A+B)**2===4*N-(B-A)**2);
   const discriminant=4*N-(B-A)**2;
   crossing+=+(discriminant>0);disjoint+=+(discriminant<0);tangencies+=+(discriminant===0);checks++;
  }
 }
}
for(let a=1;a<=12;a++)for(let b=1;b<=12;b++){
 for(const z of [[1,0],[0,1],[-1,0],[0,-1]]){
  assert(eq(F([[a,0],[0,0],scale(z,b)]),[a*a,b*b,0,0]));infinity++;
 }
}
assert(crossing>0&&disjoint>0&&tangencies>0);
console.log({checks,crossing,disjoint,tangencies,infinity});
