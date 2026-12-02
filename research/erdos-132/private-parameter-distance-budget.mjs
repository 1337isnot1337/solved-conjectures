// Erdős #132: exact symbolic polynomial check for private translations and phases.
import assert from "node:assert/strict";
function count(T,m,phase) {
  // Rational rotation (3+4i)/5, with common denominator 5^(m-1).
  const S=5**(m-1), A=[];
  for(let a=0,x=1,y=0;a<m;a++){
    A.push([x*5**(m-1-a),y*5**(m-1-a)]);
    [x,y]=[3*x-4*y,4*x+3*y];
  }
  const all=new Set();
  for(let j=1;j<T;j++){
    const fresh=new Set();
    for(let i=0;i<j;i++) for(const [a,b] of A) for(const [u,v] of A) {
      const X=7*(j-i)*S, Y=((j*j-i*i)%3)*S;
      const x=X+a-u,y=Y+b-v;
      // For translations the polynomial is (S*t_j-S*t_i+x)^2+y^2.
      // For phases it is |X+iY+(a+ib)*t_j-(u+iv)*t_i|^2 with conjugate(t_k)=1/t_k.
      // The independent complex coefficients are those of t_j, t_i, and t_j/t_i.
      const key=(phase?[i,j,a*X+b*Y,b*X-a*Y,-u*X-v*Y,-v*X+u*Y,-a*u-b*v,-b*u+a*v]:
        [i,j,x,x*x+y*y]).join(",");
      fresh.add(key);
    }
    assert(fresh.size>=((j*(m*m-m))/2-1)/2);
    for(const k of fresh) { assert(!all.has(k)); all.add(k); }
  }
  return all.size;
}
let total=0;
for(const phase of [false,true]) for(let T=2;T<=9;T++) for(let m=2;m<=9;m++) total+=count(T,m,phase);
console.log("128 exact symbolic grids; sum of distinct-label counts:",total);
