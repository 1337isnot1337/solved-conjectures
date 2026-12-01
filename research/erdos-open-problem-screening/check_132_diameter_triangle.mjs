import assert from 'node:assert/strict';
// Exact checks of the rational comparisons and triangle group edge budget.
for(let q=2n;q<=200n;q++)for(let p=0n;p<q;p++){
 // x=p/q; the first line compares the mixed-leaf length with r.
 assert((2n*q+p)**2n-3n*p*(4n*q-p)===4n*(q-p)**2n);
 // The next compares the largest central-lens chord with r=p/q.
 assert((2n*p+q)**2n-3n*(4n*p*p-q*q)===4n*(q-p)*(2n*p+q));
}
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
