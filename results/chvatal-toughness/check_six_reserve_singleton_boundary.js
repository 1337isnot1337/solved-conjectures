'use strict';
const A=require('node:assert/strict');
const G=[67,12,48], U=127, s=64, bit=x=>1<<x;
const R=(e,I)=>{
 const P=G.flatMap((g,i)=>e&I&g?[i]:[]);
 return P.length>1?P:[];
};
const hit=(e,i,I)=>!!((e&I&G[i])&&(e&I&(U^G[i])));
function exhaustive(E,O,D,z,need,first) {
 let solved=false;
 for(let a=0;a<E.length;a++)for(let b=0;b<E.length;b++)if(a!==b)
  for(let c=0;c<E.length;c++)if(c!==a&&c!==b){
   const slots=[E[a],E[b],E[c]];
   const cnt=I=>slots.reduce((n,e,i)=>n+Number(hit(e,i,I)),0);
   if(cnt(O)>=1&&z.every(I=>cnt(I)+Number(!!(first&I&s)&&!!(first&I&3))>=need)
     &&D.every(I=>cnt(I)>=1)){
    solved=true;return solved;
   }
  }
 return solved;
}
let state=226159;
function rng(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>8)%n;}
const or=a=>a.reduce((x,y)=>x|y,0);
const validBase=(E,O)=>E.filter(e=>R(e,O).length).length>=2&&or(E.flatMap(e=>R(e,O).map(bit)))===7;
const Dmenu=O=>Array.from({length:6},(_,i)=>i).filter(x=>O&bit(x)).map(x=>[O^bit(x),(O^bit(x))|s][rng(2)]);
let a=0,b=0,same=0,third=0;
for(let j=0;j<18000;j++) {
 const O=1+rng(63);
 if(!G.every(g=>g&O))continue;
 const E=Array.from({length:3+rng(6)},()=>1+rng(U));
 let D=Dmenu(O).filter(I=>E.some(e=>R(e,I).length));
 if(D.length&&validBase(E,O)){
  A(exhaustive(E,O,D,[O,O|s],2,0),JSON.stringify({E,O,D,kind:'A'}));a++;
 }
 const H=E.filter(e=>!(e&s));
 D=D.filter(I=>E.filter(e=>R(e,I).length).length>=2);
 if(or(H.flatMap(e=>R(e,O).map(bit)))===7&&D.length) {
  A(exhaustive(E,O,D,[O|s],2,s|(O&3)),JSON.stringify({E,O,D,kind:'B'}));b++;
 }
}
// Two different base pairs, sole shared fragile x; the only repair is
// itself one of the original physical slots, saved in a shared isolate role.
{
 const O=1|4|16, x=1, E=[1|4|s,1|16,2|8|32], D=[(O^x)|s];
 A.deepEqual(E.map(e=>R(e,O)),[[0,1],[0,2],[]]);
 A.deepEqual(E.map(e=>R(e,D[0])),[[0,1],[],[]]);
 A(exhaustive(E,O,D,[O],2,0));same++;
}
// Distinct pairs (T,X) and (T,Y), neither survives x;
// a third slot hits X,Y only on the deficient cut after removing x.
{
 const O=1|4|16, E=[1|4,1|16,4|16], D=[4|16];
 A(!hit(E[0],0,D[0])&&!hit(E[1],0,D[0]));
 A(exhaustive(E,O,D,[O],2,0));third++;
}
// Only one nonsponsored qualifying link: it sees all three parts
// and its single ordinary fragility is repairable by a sponsored link.
{
 const O=1|4|16, E=[1|4|16,s|4,s|16,2|8|32], D=[4|16|s,1|16,1|4];
 A.equal(E.filter(e=>!(e&s)&&R(e,O).length).length,1);
 A(exhaustive(E,O,D,[O|s],2,s|1));
}
A(a>0&&b>0&&same===1&&third===1);
console.log('Six-reserve full-width boundary: '+a+' singleton-free zero-cut menus, '+b+' sponsored zero-cut menus, and three planted role corner cases replayed.');
