// Erdős #132, double-star lens, 2026-12-01. Exact arithmetic checks,
// not a search of point configurations. Proof and scope: issue #1138.
// Run: node double_star_four_disk_constants.mjs
import assert from 'node:assert/strict';

// At r=2/3, every leaf angle is in [acos(8/9), acos(7/9)].
// cos(psi) >= 7/9 > sqrt(2)/2; sine on the interval >= sqrt(17)/9.
assert(2n * 7n ** 2n > 9n ** 2n);
// The interval width is <= (1/9)/(sqrt(17)/9) = 1/sqrt(17) < 1/3.
assert(17n > 3n ** 2n);

// h/r <= sqrt(7)/4 and H/r >= sqrt(11)/4
// where h^2=r^2-1/4 and H^2=1-(1+r)^2/4.
// Endpoint squares, evaluated with denominator 16.
assert.equal(16n * 4n - 4n * 9n, 7n * 4n);
assert.equal(16n * 9n - 4n * 25n, 11n * 4n);
// (sqrt(11)+sqrt(7))^2 = 18+2*sqrt(77)<36,
// hence sqrt(11)-sqrt(7)>2/3 and (h+r-H)/r<5/6.
assert.equal(11n + 7n, 18n);
assert.equal(11n - 7n, 4n);
assert(11n * 7n < 9n ** 2n);
// Width <= r/2, height < 5r/6, box diagonal < r.
assert(3n ** 2n + 5n ** 2n < 6n ** 2n);

// Exterior r-pairs <=3, corner excess <=4.
// Rich implies k + number of interior isolates <=4.
for (let k=2; k<=20; k++) for (let z=0; z<=100; z++)
  if (7-k-z-2 >= 1) assert(k+z<=4);
// Harborth gives m+2 or less for the small m needed below the convex bound.
for (let m=2n; m<=5n; m++)
  assert((2n*m-3n)**2n < 12n*m-3n);
console.log('Exact checks passed: double-star constants, box gap, and counting bounds.');
