// Erdős #132: uniform double-star lens and four-leaf exclusion.
import assert from 'node:assert/strict';
// cos(alpha) ranges from 3/4 upwards, and its upper bound is
// 1/4+sqrt(7)/4 < 11/12.
assert(7n*9n<8n**2n);
// Concavity secant lower bound L(c)=93/50−(8/5)c.
// At 3/4 it is 33/50, at 11/12 it is 59/150.
assert(16n*33n**2n<7n*50n**2n);
assert(144n*59n**2n<23n*150n**2n);
assert(3n*15n**2n<4n*13n**2n); // sqrt(3)/2 < 13/15
assert(140n**2n<2n*99n**2n); // 1/sqrt(2)<99/140
assert(53n*28n-33n*50n > -6n*28n); // 53/50−33/28>−3/25
assert((2n*99n-140n)*1000n<415n*140n);
assert(34n*12n**2n<100n*7n**2n);
assert((99n*12n+7n*140n-140n*12n)*1000n<291n*140n*12n);
assert(2n*(415n**2n+520n**2n)<1000n**2n);
assert(2n*(291n**2n+620n**2n)<1000n**2n);
// A group of size three: half-angle spread <= 1/sqrt(23).
assert(100n**2n<23n*29n**2n);
// A group of size two whose lowest angle has cos<=6/7:
// spread <=3/(4sqrt(13))<29/100.
assert(9n*100n**2n<16n*13n*29n**2n);
assert((140n+99n)*7n < 2n*140n*6n);
assert((140n-99n)*100n>29n*140n);
console.log('Exact lens enclosure, secant and leaf-spacing checks passed.');
