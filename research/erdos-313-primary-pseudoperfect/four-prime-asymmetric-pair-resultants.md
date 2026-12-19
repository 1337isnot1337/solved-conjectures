# Exact resultants for every pair of template quadratics

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This gives a rational and integral check on the global three-quadratic identity, in contrast with the preceding single-prime lifts.

Suppose q_i are the positive-leading rational quadratics of the (1,2,2,2) branch, with D=t(t+d) and d product q_i-D sum_{i<j}q_i q_j=1. Write lambda_i for the leading coefficient of q_i, B_i=q_i(0)q_i(-d), and R_ij=Res(q_i,q_j). The endpoint analysis gives B_i>0 and product_i B_i=d^(-2). At either root x of q_i (with multiplicities), D(x) q_j(x) q_k(x)=-1, so q_i shares no root with D or another q. Multiplying at its two roots and accounting for the leading-coefficient powers gives
```
B_i R_ij R_ik = lambda_i^6.
```
Here B_i=Res(q_i,D), since D is monic and the degrees are both two. Every pair resultant is positive. If one of the pair has nonreal roots, evaluate the other at that conjugate pair. If both are split over the reals, their negative intervals are disjoint by the real-root argument in [the centered-even note](four-prime-centered-even-obstruction.md), so the other quadratic is positive at both roots, including repeated roots. Solving the three product equations with positive sign gives the exact identity
```
Res(q_i,q_j) = d*(lambda_i*lambda_j/lambda_k)^3 * B_k .
```

## Integral divisibility for reconstruction

Write P_i=A_i q_i with least positive coefficient denominator A_i and integer leading coefficient L_i, and let C_i=P_i(0), E_i=P_i(-d), M=A_1 A_2 A_3/d as before. Scaling each polynomial in a quadratic resultant squares its scaling factor. Therefore
```
Res(P_i,P_j) = (A_k²*C_k*E_k/M) * (L_i*L_j/L_k)^3 .
```
In particular, for each k, M*L_k³ must divide A_k²*C_k*E_k*L_i³*L_j³, and the exact rational value on the right must match the integer resultant of the reconstructed pair. At a prime v, this yields the necessary inequality
```
3(v(L_k)-v(L_i)-v(L_j)) <= 2v(A_k)+v(C_k)+v(E_k)-v(M).
```
For a prime occurring simply in M, its oriented allocation makes the right side either 0 (one endpoint occurrence) or 1 (one denominator occurrence). Thus in all three indices the leading-coefficient valuations obey the triangle inequalities at that prime. For a balanced split of exponent 2m away from d in one bad denominator, the right sides are 0 on the two good indices and 2m on the bad index, giving the exact permissible lead imbalance there.

The pair resultant check uses only integer arithmetic on a reconstructed tuple. For example, for the monic polynomials t²+u_i t+v_i, the resultant with t²+u_j t+v_j is (v_j-v_i)²-u_i(u_j-u_i)(v_j-v_i)+v_i(u_j-u_i)², obtained by evaluating the linear difference at the two roots of the first. This avoids expansion of the whole template and connects its leading and endpoint prime factorizations. It is only a necessary check: the product over both roots loses their separate identities. No new rational template or solution of the conjecture is claimed.
