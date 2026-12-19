# Finite certificate for Dukes 4.1(ii)

Write $`F_n(t)=\sum_i a_{n,i}t^i`$ for the inversion enumerator of involutions in $`S_n`$, including the identity. We use [Dukes, Proposition 2.8](https://arxiv.org/pdf/math/0412222#page=6). With $`w_k(t)=\sum_{h=0}^{k-1}t^{2h+1}`$,

```math
 F_0=F_1=1,\qquad F_n=F_{n-1}+w_{n-1}F_{n-2},\qquad N_n=\deg F_n=\binom n2.
```

Indeed, a fixed last letter contributes the first term. In the second term the last letter trades places with some $`j\lt n`$. Deleting both removes $`2(n-j)-1`$ inversions and standardization preserves every other inversion. The degree follows by reversing all letters.

**Finite result.** For $`4\le n\le4095`$ and $`2\le i\le N_n-2`$,

```math
 a_{n,i}^2\ge a_{n,i-2}a_{n,i+2}.
```

Equality holds precisely at $`(n,i)=(4,2),(4,4),(6,3),(6,5)`$. This includes the comparisons with a zero at the high end of one parity when $`n`$ is odd.

## How to reproduce the certificate

Run from the directory of [check_determinants.cpp](check_determinants.cpp), using a C++20 compiler providing the unsigned 128-bit integer type. Peak array storage is about 385 MiB. The second command is an optional cross-check with [check_inversions.py](check_inversions.py), using Python 3.12 and its standard library.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic check_determinants.cpp -o /tmp/dukes-det && /tmp/dukes-det
python3 check_inversions.py
```

The first run must finish with the following two lines.

```text
through 4095 determinants 11444846600
certified
```

The second program enumerates the 757,584 involutions through size 13 by deciding whether to fix or pair the first remaining letter. It computes all their inversion counts directly. It also uses exact integer sliding windows with subtraction to test all 2,603,380 comparisons through size 250. For orientation it reports the 373 negative mixed terms at $`n=100`$. Here a mixed term is $`2b_ic_i-b_{i-2}c_{i+2}-b_{i+2}c_{i-2}`$ with $`b,c`$ the two summands in the recurrence.

## Proof of the enclosure

The large run uses only nonnegative additions to form the coefficients. In one output parity $`r`$ set $`b_h=a_{n-2,r+2h-1}`$ with zero extension. At position $`r+2i`$ add the previous row entry to the sum of the last $`n-1`$ entries ending at $`b_i`$. Split the input into blocks of that width, starting with $`h=0`$. At offset $`j`$ in a block the window is its prefix through $`j`$ plus the preceding block's suffix from $`j+1`$. The initial suffix is zero. All overwritten output slots are filled once, and every read beyond an input degree returns zero. The unused entries of the last block cannot enter a subsequent sum.

A positive term represents $`v2^{e-63}`$ with $`2^{63}\le v\lt 2^{64}`$. The zero sentinel has exponent $`-10^6`$. In `add` the larger exponent comes first. Align the smaller by shifting its mantissa right, discarding it altogether for a shift of at least 64. A carry out of bit 63 is detected by the wrapped unsigned sum being smaller than the first mantissa. In that case restore the carry after shifting right by one and increment the exponent. These operations round the exact sum down to its leading 64 bits, because truncating before the final shift yields the same floor. Nonzero inputs remain nonzero under addition. The relative loss per addition is at most $`2^{-63}`$. All positive quantities are at least one and at most $`n!\le4095^{4095}\lt 2^{49140}`$, since the partial windows are subsums of row totals. Thus the sentinel and all exponent calculations in the code are safe in signed 32-bit arithmetic. Every shift of a 64-bit word uses a count from 0 through 63.

Up through $`n=6`$ the entries are very small integers, so all operations are exact. Thereafter the depth of the addition circuit is bounded by $`n^2`$. Indeed a step adds at most $`n-1`$ levels for the two parallel scans and two more for combining, and $`(n-1)^2+n+1\le n^2`$ for $`n\ge2`$. By positivity the computed entries satisfy

```math
 (1-2^{-63})^{n^2} a_{n,i}\le \widehat a_{n,i}\le a_{n,i}.
```

Consequently it suffices to verify a factor of $`1+2^{-36}`$ between the computed central square and neighboring product, strictly, since

```math
 (1+2^{-36})(1-2^{-63})^{2n^2}
 \ge (1+2^{-36})(1-2^{-38})\gt 1.
```

In `margin` the middle must be positive. If both neighbors are positive, let $`d`$ be twice the middle exponent minus the two neighboring exponents. A difference of at least three already wins by a factor greater than two. A difference at most $`-2`$ is rejected. Otherwise compute both products of mantissas exactly in 128 bits and divide each by $`2^{64}`$, dividing the one with smaller exponent by a further $`2^{|d|}`$. Write $`x,y`$ for the floors, central first. The test requires

```math
 x-y\ge \lfloor y/2^{36}\rfloor+3.
```

This implies $`x\gt (1+2^{-36})(y+1)`$. The subtraction is performed only after testing $`x\gt y`$, and the right side of the integer test fits in 64 bits. A zero neighbor is exact by the enclosure. This proves the claimed strict comparisons from $`n=7`$ on. The four ties come from the initial exact calculation.
