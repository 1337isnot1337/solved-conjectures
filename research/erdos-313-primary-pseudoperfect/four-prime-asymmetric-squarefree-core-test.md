# One squared prime is determined by its squarefree core and endpoint moments

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). Consider only the even-seed three-quadratic excess M=l²*S, where S is squarefree and l does not divide S. In this slice we give a finite test for each S that requires **no cutoff on d, l, the seed, or the polynomial coefficients**. The finite list of S tested below is not every possible core.

By [the split classification](four-prime-asymmetric-repeated-excess.md), l occurs once in each of two endpoint entries at both endpoints. Write C=(l*c_1,l*c_2,c_3), E=(l*e_1,l*e_2,e_3). Each simple prime of S is assigned to one c_i and one e_j, i!=j, and to the denominator A_k of the remaining index. Thus the product of each reduced endpoint triple is S and gcd(c_i,e_i)=1. Each c_i differs from e_i to avoid a centered polynomial.

At the untouched index, d divides (c_3-e_3)/2 because d is odd and c_3,e_3 are odd. Hence d< S/2. Also c_1/e_1 != c_2/e_2: equality would make c_3/e_3 the inverse square of their common ratio, impossible for a ratio of coprime squarefree integers unless c_3=e_3=1.

## Recovering the repeated prime and all K_i

With the earlier positive integers K_i=d*l_i-A_i (here l_i denotes a leading coefficient), put k=d*K_3. The endpoint derivatives reduced mod c_3 and e_3 give
```
k = c_3+e_3 (mod c_3*e_3).
```
The sums at the two endpoints bound it strictly:
```
0<k<min(c_3*(sum e_i/c_i-3), e_3*(sum c_i/e_i-3)).
```
This finite interval depends only on the oriented allocations of S.

For each such k solve the two rational linear equations for U_i=d*K_i/l, i=1,2:
```
U_1/c_1+U_2/c_2 = sum e_i/c_i-3-k/c_3,
U_1/e_1+U_2/e_2 = sum c_i/e_i-3-k/e_3.
```
Their determinant is nonzero by the unequal-ratio argument. If l divides d, both U_i must be integers, and l is among the primes of the fixed candidate d. If l does not divide d, the split local reduction has l^2 on A_3 and G,H proportional to D mod l. The multipliers kappa,kappa^(-1) are units, so K_1,K_2 are units modulo l. Thus both U_i have reduced denominator **exactly l**: a common prime denominator recovers the unique possible l, with no search over primes. The third component and the leading coefficients are recovered exactly after the remaining denominator allocation.

## Exact experiment

Enumerated all odd squarefree S<=3000. For completeness one can reproduce the finite test as follows:
1. Allocate each prime of S to any of the six directed edges i→j; reject matched endpoints. Enumerate k in its progression and interval, and solve the 2-by-2 system using integer rows S/c_i and S/e_i. Both U_i must be positive.
2. For each odd d dividing both k and (c_3-e_3)/2, read l from the denominators of U_i, or from the divisors of d if both are integral. Discard l dividing S. Recover K=(l*U_1/d,l*U_2/d,k/d), require integrality, and require C_i=E_i mod d.
3. Allocate the prime powers of d*l² to the A_i, multiplied by their prescribed simple factors S/(c_i*e_i). For l outside d put its full square on A_3. For l^e exactly dividing d use sorted exponents (a,b,b) with b<e, sum e+2, and if b=0 put all e+2 on A_3. Check (A_i+K_i)/d integral and the leading identity sum_i A_i/(A_i+K_i)=1 by multiplying through.
4. In general check the complete polynomial identity and the claimed specialization for any leading survivor. In this run there were none to check.

Counts: 1,213 cores; 59,304 oriented allocations with no equal endpoints; 456,104 values of k before the rational tests; 149,056 gap/prime records after the endpoint congruences; 152,012 denominator triples; zero passed the leading identity. All divisibility and rational comparisons were exact (integer bounds below the safe integer range for the linear-system stage at these core sizes; final leading identity checked with arbitrary-size integers). No restriction for other repetition patterns, or other squarefree cores, is claimed.
