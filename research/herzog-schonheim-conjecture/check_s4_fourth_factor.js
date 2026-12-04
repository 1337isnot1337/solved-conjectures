// Standalone finite projection check for the S4 branch of Erdős #274 (Node.js).
const per=a=>a.length?a.flatMap((x,i)=>per(a.filter((_,j)=>i!==j)).map(q=>[x,...q])):[[]];
function setup(){
const g=per([0,1,2,3]);
const m=(p,q)=>q.map(i=>p[i]);
const map=new Map(g.map((p,i)=>[JSON.stringify(p),i]));const M=g.map(x=>g.map(y=>map.get(JSON.stringify(m(x,y)))));
const powers=g.map((_,i)=>1<<i);
const subs=new Map([[1,[0]]]);for(const [_,h] of subs)for(let i=1;i<24;i++)if(!h.includes(i)){
 let l=[...h,i],seen=new Set(l);
 for(let j=1;j<l.length;j++)for(let k=1;k<l.length;k++){const b=M[l[j]][l[k]];if(!seen.has(b)){seen.add(b);l.push(b)}}
 const mask=l.reduce((z,x)=>z|powers[x],0);if(!subs.has(mask))subs.set(mask,l);
}
const cos={};for(const h of subs.values()){let a=cos[24/h.length]??=new Set();for(let x=0;x<24;x++)a.add(h.reduce((q,y)=>q|powers[M[x][y]],0));}return {g,M,cos,subs};}


const {cos,subs}=setup();
const assert=(v,m)=>{if(!v)throw Error(m)};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const mask=h=>h.reduce((a,i)=>a|1<<i,0);
const opts=(h,busy)=>[...(cos[h]??[])].filter(x=>!(x&busy));
const shapes=(pairs,busy)=>pairs.flatMap(([h,r])=>opts(h,busy).map(m=>({h,r,m})));
const compatible=(x,y)=>!(x.m&y.m)||gcd(x.r,y.r)>1;
let count={triple:0,half6:0,half12:0,quarter:0};
for(const H of subs.values())if(H.length===6){
 const A=mask(H);
 assert(opts(2,A).length===0,"index 2 avoiding index 4");
 for(const D of opts(4,A))for(const T of opts(8,A|D))
   assert(opts(6,A|D|T).length===0,"three disjoint projections besides anchor 4");
 for(const C of opts(6,A)){
   for(const D of opts(4,A|C)){
     for(const h of [4,8])assert(opts(h,A|C|D).length===0,"4 or 8 projection avoiding the index-8 half block");
     count.quarter++;
   }
   for(const T of opts(8,A|C)){
     count.triple++;
     const X=A|C|T,B=opts(6,X);
     assert(opts(4,X).length===0,"index 4 after 4,6,8");
     assert(B.length===2&&!(B[0]&B[1]),"two disjoint index-6 blocks");
     assert(opts(12,X).every(y=>y&(B[0]|B[1])),"index 12 meeting at least one block");
     for(const V of shapes([[6,2],[12,1]],X))for(const F of shapes([[6,5]],X)){
       if(V.m&F.m)continue;
       for(const J of shapes([[8,3],[12,2],[24,1]],X).filter(y=>[V,F].every(x=>compatible(x,y))))
       for(const K of shapes([[6,6],[12,3]],X).filter(y=>[V,F,J].every(x=>compatible(x,y))))
       for(const Z of shapes([[8,5]],X).filter(y=>[V,F,J,K].every(x=>compatible(x,y)))){
         if(V.h===6){
           assert(J.h===12&&K.h===6&&(J.m&V.m)===J.m&&K.m===V.m,"two halves with an overlapping index-36 slice");
           count.half6++;
         }else{
           assert(J.h===24&&K.h===12,"projection types in the universal index-12 case");
           const Y=X|V.m|J.m;
           for(const h of [6,8,12,24])for(const m of opts(h,Y)){
             assert((m&(F.m|Z.m))||(h>=12&&(m&K.m)),"smooth divisibility envelope");
           }
           count.half12++;
         }
       }
     }
   }
 }
}
assert(JSON.stringify(count)===JSON.stringify({triple:144,half6:1728,half12:1728,quarter:72}),"enumeration counts");
console.log(count);
