// Erdős #132: all-orders star through r/D=1/sqrt(2), and larger-order
// star through r/D=2/sqrt(5). Exact rational/algebraic checks only.
import assert from 'node:assert/strict';

// t²=D²−u²/4 >=1 for D>=sqrt(5)/2,u<=1.
// For x=D² in [1,3], (x−1)(3−x)>=0 gives
// x²−4x+1<=−2 and thus t² > D⁴/4.
// Prevent unit leaf pairs from coexisting with FG>=1:
// (D²+1/2)²−3(D²−1/4)=(D²−1)².
const left=[(1n+3n)/4n,1n-3n,1n],right=[1n,-2n,1n];
assert(left.every((p,i)=>p===right[i]));

// For D>=sqrt(2), 2(3−D)/8 < D−1 by 14<10sqrt(2).
assert(14n**2n<2n*10n**2n);
// For D>=sqrt(5)/2, 2(3−D)/32 < D−1 by 38<17sqrt(5).
assert(38n**2n<5n*17n**2n);
for(let k=2;k<=50;k++)for(let z=0;z<=5;z++)for(let c=1;c<=5;c++)
  if(5-z-c>=k+2)assert(k===2&&z===0&&c===1);
console.log('Exact star perimeter and slot budgets passed.');
