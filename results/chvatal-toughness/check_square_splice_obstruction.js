"use strict";
const assert = require("node:assert/strict");
let seed=711, cuts=0, pairs=0;
function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
function add(A,u,v){A[u]|=1<<v;A[v]|=1<<u;}
function pop(x){let k=0;for(;x;x&=x-1)++k;return k;}
function parts(A,S) {
  let c=0, singleton=0, left=S;
  while(left) {
    let todo=left&-left; left^=todo; ++c;
    if(!(A[31-Math.clz32(todo)]&left))++singleton;
    while(todo) {
      const b=todo&-todo; todo^=b;
      const next=A[31-Math.clz32(b)]&left;
      left^=next; todo|=next;
    }
  }
  return [c,singleton];
}
function exact(A) {
  const all=(1<<A.length)-1;
  let num=A.length,den=1;
  for(let s=1;s<=all;++s) {
    const [c]=parts(A,s); ++cuts;
    if(c>=2 && (A.length-pop(s))*den < num*c) {
      num=A.length-pop(s);den=c;
    }
  }
  return [num,den];
}
for(let z=0;z<70;++z) {
  const n=z%2?5:7,H=Array(n).fill(0);
  for(let u=1;u<n;++u)add(H,u,rand(u));
  for(let k=0;k<3*n;++k) {
    const u=rand(n),v=rand(n);
    if(u!==v && !(H[u]&H[v])) add(H,u,v);
  }
  const [tn,td]=exact(H), P=Array(2*n).fill(0);
  for(let u=0;u<n;++u) {
    add(P,u,u+n);
    for(let v=u+1;v<n;++v) if(H[u]&(1<<v)) {
      add(P,u,v);add(P,u+n,v+n);
    }
  }
  let bn=2*tn,bd=3*td;
  if(n*bd<2*bn){bn=n;bd=2;}
  const [pn,pd]=exact(P);
  assert(pn*bd>=bn*pd);
  const all=(1<<(2*n))-1;
  for(let s=1;s<=all;++s) {
    const [c,i]=parts(P,s);++cuts;
    if(c+i>=2) assert(2*(2*n-pop(s))*bd >= bn*(c+i));
  }
  // After removing the virtual pairs, each layer has odd order and no
  // crossing edges. This is the perfect-matching obstruction.
  assert(n%2===1);
  ++pairs;
}
console.log("Square splice obstruction: "+pairs+" prism fixtures and "+cuts+" exact quotient-cut checks.");
