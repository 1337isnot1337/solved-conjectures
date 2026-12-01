import assert from 'node:assert/strict';
// #132 golden band: exact arithmetic checks of the support/counting lemmas.
assert(37n**2n + 70n**2n < 80n**2n); // unit edge has vertical projection > 7/8
assert(43n*7n > 37n*8n);             // derivative is strictly positive
assert((2n*43n) > 80n);              // 2(1-e)<1 if e>43/80
assert(4n*9n + 25n < 9n*9n);        // (2/5)^2 + (1/3)^2 < (3/5)^2
// Enumerate the abstract allocations of boundary slots and surplus contacts.
for(let k=1;k<=6;k++)for(let c=0;c<=9;c++)for(let z=0;z<=9;z++){
 for(let f=0;f<=1;f++)for(let e=0;e<=(k>=2?1:0);e++){
  const contacts=f+e;
  if(c===0){ assert(contacts<=k+1); continue; }
  const activeBoundary=4-f;
  const upperSurplus=contacts+activeBoundary-c-z;
  if(upperSurplus>=k+2)assert(k<=2 && c===1 && z===0);
 }
}
console.log('4 exact geometric bounds and contact-slot budget checked');
