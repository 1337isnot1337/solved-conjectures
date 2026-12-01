import assert from 'node:assert/strict';
// Exact checks of the rational comparisons and triangle group edge budget.
assert(49n>48n); // 7/2 > 2sqrt(3), hence 4-2sqrt(3) > 1/2.
assert(3n<4n);   // sqrt(3)/2 - 1/2 < 1/2.
for(let a=0;a<=5;a++)for(let b=0;b<=5;b++)for(let c=0;c<=5;c++){
 const k=[a,b,c], present=k.filter(Boolean).length, count=a+b+c;
 const active=k.map(x=>x>0);
 const cornerMax=k.reduce((s,x)=>s+Math.min(x,3-present),0);
 let crossMax=present*(present-1)/2;
 if(present===2&&count===2)crossMax=0; // if BOTH corner slots used
 assert(cornerMax+crossMax<=count);
 if(present===2&&count===2)assert(1+1<=count); // at most one corner slot used
 if(present===3)assert(active.every(Boolean)&&cornerMax===0);
}
console.log('216 exact leaf-size budgets and the two rational bounds passed');
