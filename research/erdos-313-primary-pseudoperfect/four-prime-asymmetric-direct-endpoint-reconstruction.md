# Direct reconstruction with affine endpoint moments

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This sharpens the [endpoint reconstruction](four-prime-asymmetric-endpoint-reconstruction.md) and [pair resultant check](four-prime-asymmetric-pair-resultants.md). It neither finds a new template nor answers the conjecture.

Fix d, A_i, C_i, E_i in the integral endpoint notation, and B_i=(C_i-E_i)/d. Write P_i=L_i D+B_i t+C_i. The two derivative moments are affine equations in L_i because K_i=dL_i-A_i; they are independent unless the endpoint triples are proportional (which, by their equal products, would mean C=E). Thus choose a rational parametrization L(s) of their affine line. The leading equation is
```
d L_1 L_2 L_3 - sum_i A_i L_j L_k = 0 ,
```
a cubic or lower. For positive leading coefficients and K_i>0 there are at most two distinct points: sum A_i/L_i(s) is strictly convex on that interval.

## Pair resultants require only a quadratic and a linear form

For a pair i,j put U=L_i B_j-L_j B_i and V=L_i C_j-L_j C_i. The exact ordinary polynomial resultant is
```
Res(P_i,P_j) = V*(L_i E_j-L_j E_i) + U*(C_i B_j-B_i C_j).
```
Indeed at a root of P_i the value L_i P_j is U t+V. Taking its product at the two roots, with the leading factors canceling, gives V²-(d L_i+B_i)UV/L_i+C_i U²/L_i. Use V-dU=L_i E_j-L_j E_i and C_i U-B_i V=L_i(C_i B_j-B_i C_j). The compact formula agrees with direct integer Sylvester determinants on all 18,000 pairs with 1<=d<=5, 1<=L_i,L_j<=4, -2<=B_i,B_j<=2, and 1<=C_i,C_j<=3.

For fixed endpoints its dependence on L(s) has degree at most two. The necessary resultant identity becomes a polynomial of degree at most six in s after multiplying by M L_k³. A rational-polynomial gcd against the leading cubic screens the prescribed endpoints before recovering individual rational roots. At a simple root of that gcd the parameter is still only a candidate; the next two coefficients certify it.

## Two explicit residual coefficients

Set lambda_i=L_i/A_i, w_i=1/lambda_i, a_i=B_i/L_i and c_i=C_i/L_i. Thus q_i=lambda_i(D+R_i), R_i=a_i t+c_i. The leading equation gives sum w_i=d. If all endpoint values and both endpoint derivative moments pass, the normalized residual is divisible by D². Expand it without any degree-six multiplication:
```
W/product lambda_i = D² sum_i w_i R_i
  + D sum_i (d-w_i) R_j R_k + d product R_i - 1/product lambda_i .
```
The last three terms have degree at most four and, together, are divisible by D². Their quotient by D² is therefore their leading degree-four coefficient, sum_i (d-w_i) a_j a_k. It follows that the necessary and sufficient final two checks after the endpoint and leading tests are
```
sum_i w_i a_i = 0,
sum_i w_i c_i + sum_i (d-w_i) a_j a_k = 0.
```
For example, the first is a rational derivative in the fixed B direction of the leading reciprocal sum, namely sum_i A_i B_i/L_i²=0. Any remaining candidate must also have the required coefficient denominators and a valid prime specialization; the polynomial identity alone does not give a PPN.
