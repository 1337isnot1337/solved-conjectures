"use strict";
const assert = require("node:assert/strict");
let petals = 0, debt = 0;
const U = 12, C = 8;
for (let a = 0; a <= C; ++a) for (let b = 0; b <= C; ++b)
for (let c = 0; c <= C; ++c) {
  assert(U-a >= 4);
  assert(2*U-a-b >= 8);
  assert(3*U-a-b-2*c >= 4);
  assert(2*U-a-b+a >= U);
  assert(2*U-a-b+2*(U-c) >= U);
  assert(2*((U-a)+(U-b)+(U-c)) >= 2*U);
  ++petals;
}
for (let w = 1; w <= 600; ++w) for (let u = 0; u < w; ++u) {
  const h = w-u, num = 16*w+567*h;
  if (w >= 10) assert(8*57 <= 3*16*w);
  assert(num < 57*11*w);
  if (w <= 9) assert(u+12 < 40);
  else if (u <= 29) assert(u+10 < 40);
  else if (3*u >= w) {
    const lower = 567*u-13*w;
    assert(lower > 2*5700);
    assert(5700*u < 11*lower);
  } else {
    const lower = 44*w+567*u;
    assert(lower > 2*6897);
    assert(6897*u < 10*lower);
  }
  ++debt;
}
console.log("Triangle-free factor transfer: "+petals+" local petal charges and "+
  debt+" exact certificate-debt rows.");
