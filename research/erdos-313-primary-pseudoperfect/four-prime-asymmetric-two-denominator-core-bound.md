# A finite cutoff for two-denominator excess at any fixed squarefree core

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This extends the cutoff-free reconstruction at a fixed core to the case where its sole repeated prime l lies outside d and divides two least coefficient denominators. It does not bound the squarefree core itself.

Write M=l^(2a) S, with S squarefree and coprime to l. Let c_i,e_i be the two endpoint triples after stripping all powers of l; the simple primes in S have the earlier oriented allocations, so these triples are drawn from a finite list. The two bad indices are labeled 1,2 and A_1,A_2 both contain l^a. Reuse K_i=dL_i-A_i>0. A useful budget consequence is:
```
at least one of K_1,K_2 exceeds its corresponding A_i.
```
Otherwise both A_i/(A_i+K_i) are at least 1/2, contradicting sum_i A_i/(A_i+K_i)=1 with the third term positive. Also the endpoint moments give
```
d K_i < C_i*(sum E_j/C_j - 3),
d K_i < E_i*(sum C_j/E_j - 3).
```

## Unit bracket: crossing

By [the crossing classification](four-prime-asymmetric-two-bad-split-lift.md), a=2m and, putting U=l^m, we can label and reflect so that
```
C=(U c_1,c_2,U³ c_3),       E=(e_1,U e_2,U³ e_3).
```
Use the E-side inequality for index 1 and the C-side inequality for index 2. After dropping negative terms and using U>=1 they give
```
K_1 < U*T_1,   T_1=c_1+e_1*c_2/e_2+e_1*c_3/e_3,
K_2 < U*T_2,   T_2=e_2+c_2*e_1/c_1+c_2*e_3/c_3 .
```
Here d>=1 has been used. Since A_1,A_2>=U², the budget requires U<max(T_1,T_2). Thus both the prime and exponent are bounded in terms of the stripped endpoint allocation alone.

## Intermediate bracket valuation: both smaller shares on one side

By [the intermediate classification](four-prime-asymmetric-two-bad-intermediate.md), a-j=2m>0 with 0<j<a. With U=l^m one can reflect so that
```
C=(U c_1,U c_2,l^(a+j) c_3), E=(e_1,e_2,l^(2a) e_3).
```
For both bad indices use the E-side inequality. Since a+j-2a=-2m, it gives
```
K_i < U*T_i,
T_i=e_i*(c_1/e_1+c_2/e_2+c_3/e_3), for i=1,2.
```
The budget requires l^a<U*max(T_1,T_2). As a>2m, this bounds U first (U<max(T_1,T_2)), then bounds l^a. Unlike a bound on m alone, this bounds the extra bracket valuation j as well.

## Consequences

The concentrated case, in which the sole repeated prime occurs only at the good index at both endpoints, is already impossible by the [one-collision obstruction](four-prime-asymmetric-repeated-excess.md). For either other case, enumerate the finitely many prime powers within these explicit bounds. Then d divides a nonzero endpoint difference and is odd and coprime to l, so finitely many d remain; the remaining denominator allocations and leading coefficients follow the [direct reconstruction](four-prime-asymmetric-direct-endpoint-reconstruction.md).

In particular the pure prime-power case S=1 is impossible: the crossing makes C_3=E_3, forbidden by the centered obstruction; the intermediate bounds have T_i=3 but U>=3, violating U<3. Together with the previous [one-denominator reconstruction](four-prime-asymmetric-balanced-split-lift.md), this gives a finite search for each S for a sole repeated prime outside d, no matter which denominators it divides. It does not cover repeated primes in d or multiple repeated primes.
