For every natural number n, the integer sign T(n) is −1 raised to the sum of the digits of n in base 2. The digit sum is 0 at n = 0, so T(0) = 1.

For natural numbers m,n, the integer coefficient C(m,n) is defined recursively with C(0,0) = 1 and C(0,n) = 0 for n > 0. For every m,n, C(m + 1,n) is the sum of T(j)·C(m,n − j) over j from 0 through n, where T(j) is −1 raised to the sum of the binary digits of j. Every difference n − j in the sum is nonnegative.

For every integer x, let V(x) be the exponent of 2 in the prime factorization of |x| when x is nonzero. The factorization convention at x = 0 assigns V(0) = 0.
