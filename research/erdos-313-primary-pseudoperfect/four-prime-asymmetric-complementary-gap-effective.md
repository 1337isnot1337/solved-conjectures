# Explicit finite bounds and a logarithmic inner search for the complementary gap

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This makes the [fixed-core proof](four-prime-asymmetric-complementary-gap-finite.md) directly implementable. It does not bound the squarefree core or resolve #313.

Use its notation V,U,H,c_i,e_i,h_i and fixed d,A_1,A_2. Put
```
p=e_1/c_1, q=c_2/e_2,
P=p+e_2/c_2+e_3/c_3, Q=q+c_1/e_1+c_3/e_3,
eta=min(p*c_3,q*e_3)/4,
C=2d*(A_1/(V*e_1)+A_2/(V*c_2)),
rho=eta/(d*H+eta).
```
A sufficient threshold U_0 is the maximum of 1, 2C, 4(3+e_2 Q/c_2)/p, and 4(3+c_1 P/e_1)/q. For U>U_0 the upper bounds h_1<=V c_1 P U and h_2<=V e_2 Q U control the cross terms in the two endpoint equations. If h_3<=eta U, their lower bounds are h_1>=V e_1 U/2 and h_2>=V c_2 U/2. The leading identity then gives h_3<=2dCH. Otherwise K_3/(H U+K_3)>=rho implies h_1<=2d A_1/rho or h_2<=2d A_2/rho. Thus at least one h_i is an integer bounded by the corresponding explicit B_i:
```
B_1=ceil(2d A_1/rho), B_2=ceil(2d A_2/rho), B_3=ceil(2d C H).
```

## One uniform exponent cutoff for a fixed allocation

Multiply both endpoint equations by V U S and write them as a polynomial matrix R(U) times h = J(U), all integer coefficients:
```
R_1=(U S/c_1, S/c_2, V U S/c_3),
R_2=(S/e_1, U S/e_2, V U S/e_3),
J_1=V*(U² S e_1/c_1 + S e_2/c_2 + U*(S e_3/c_3-3S)),
J_2=V*(S c_1/e_1 + U² S c_2/e_2 + U*(S c_3/e_3-3S)).
```
For each possible fixed coordinate i and value k<=B_i, Cramer's rule gives h_j=N_j/Delta with a common polynomial determinant Delta and N_i=k Delta. Write ||f|| for the sum of absolute coefficients. Compute bounds D for ||Delta|| and n_j for ||N_j||, uniform in k, by products and sums of the norms of matrix entries, using ||J_t-k R_ti||<=||J_t||+B_i||R_ti||. For the fixed j=i use n_i=B_i D.

Take A_3=H U as a polynomial. Set X_j=d||A_j||D and Y_j=X_j+n_j. The cleared leading equation is an integer polynomial with each coefficient bounded by
```
B = Y_1 Y_2 Y_3 + sum_j X_j Y_k Y_l .
```
It is nonzero for every positive k, by the fixed-coordinate argument in the preceding note; clearing all denominators is legitimate because their rational expressions are not identically zero. Alternatively, an identically zero denominator dA_j+h_j can be discarded immediately: it has no positive candidate at nonsingular U. Cauchy's elementary bound follows by comparing the leading term to the geometric sum of the rest: every root of a nonzero integer polynomial with coefficients bounded by B has |U|<=1+B. Singular determinants are similarly bounded by 1+D. Taking the maximum over the three coordinates and U_0 yields a uniform explicit U cutoff without enumerating h_i or computing polynomial roots. The bounds are conservative and apply only to fixed allocation data.

## Fast exact test at each prime power U

For each power U below the cutoff, solve the two moment equations for h_1,h_2 as affine rational functions of h_3. The determinant for this pair cannot vanish: C_1/E_1 and C_2/E_2 have opposite nonzero l-valuations. The region h_i>0 is an interval, and the usual bound on h_3 from the moments gives a finite integer interval covering it. On that interval the leading sum sum dA_i/(dA_i+h_i) is strictly convex, because h_3 itself changes and each summand is positive and convex. Its successive differences on integers increase, so binary search finds a discrete minimum; the two monotone sides can then be tested for equality to 1 by binary search using exact rational products. This tests at most two candidates without looping through the entire h_3 interval. For survivors check h_1,h_2 integrality, d|h_i, (A_i+K_i)/d integral, and the two [exact residual coefficients](four-prime-asymmetric-direct-endpoint-reconstruction.md).

Thus even a very loose cutoff requires only a logarithmic number of prime powers in its size, and each inner leading search is logarithmic in its own interval. No experimental cutoff or successful template is reported here.
