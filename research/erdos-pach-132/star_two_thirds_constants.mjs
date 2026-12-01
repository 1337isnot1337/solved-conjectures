// Erdős #132, star diameter component in the r/D <= 2/3 band.
// Exact rational consequences used by the proof in issue #1138.
import assert from 'node:assert/strict';

// At D=3/2 and u=3/5, D²+u/2=51/20 and t²=216/100.
// Squaring proves D²+u/2>sqrt(3)t; it only gets stronger as
// u increases, or equivalently as the farther point is pushed outside.
assert(51n**2n > 3n*216n*4n);

// y+u/2 <= sqrt(7)/4+3/20 < sqrt(3)/2.
// Use sqrt(7)/4 < 2/3 and 2/3+3/20 = 49/60 < sqrt(3)/2.
assert(7n*9n < 4n*16n);
assert(49n**2n < 3n*30n**2n);

// Forest count: m(1) <= M+5-z-c for k>=2 and FG>1, c>=1.
for(let k=2;k<=12;k++)for(let z=0;z<=8;z++)for(let c=1;c<=9;c++){
  if(5-z-c>=k+2)assert(k===2&&z===0&&c===1);
}
// For n=8,k=2, at most two subdiameter labels would be rich.
assert(3*9>28-2 && 28-2-9===17);
// Harborth f(8) = floor(24 - sqrt(93)) = 14.
assert(9n**2n < 93n && 93n < 10n**2n);
console.log('Star threshold inequalities and edge budgets passed.');
