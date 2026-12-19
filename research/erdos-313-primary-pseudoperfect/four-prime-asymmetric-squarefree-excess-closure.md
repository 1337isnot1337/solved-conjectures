# Every squarefree excess denominator is impossible

Partial result on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This closes the **entire squarefree excess** branch, with unlimited prime factors, within the (1,2,2,2) polynomial construction at even seeds. It neither rules out nonsquarefree excess nor settles the full question.

Use C_i=P_i(0), E_i=P_i(-d), A_i the least coefficient denominators, l_i the positive leading coefficients of the integral P_i, and K_i=d*l_i-A_i. The endpoint products are M=product A_i/d. The leading coefficient equation gives sum_i A_i/l_i=d and K_i>0. The two endpoint first-derivative equations give [the moments](four-prime-asymmetric-endpoint-reconstruction.md)
```
d sum_i(K_i/C_i)=sum_i(E_i/C_i)-3,
d sum_i(K_i/E_i)=sum_i(C_i/E_i)-3.
```

## Endpoint coprimality, more generally

The following obstruction actually only needs the C_i pairwise coprime, the E_i pairwise coprime, and gcd(C_i,E_i)=1 for each index. By the [simple-prime allocation lemma](four-prime-asymmetric-excess-denominator.md), these three conditions all hold when M is squarefree: every prime occurs once in each endpoint product, and its two endpoint allocations are at different indices.

Differentiating the cleared polynomial identity at 0 gives
```
sum_i ((d*l_i+B_i)-A_i) product_{j!=i} C_j=0,
B_i=(C_i-E_i)/d.
```
Reducing modulo C_i and canceling the coprime product gives d*K_i=E_i mod C_i. In the same way the derivative at -d gives d*K_i=C_i mod E_i. Since gcd(C_i,E_i)=1, the two congruences yield an integer z_i with
```
d*K_i=C_i+E_i+C_i*E_i*z_i.
```
Substitution in the endpoint moments yields the exact pair of equations
```
sum_i E_i*z_i=-6,   sum_i C_i*z_i=-6.
```

## Positivity forces a contradiction

At least one z_i is negative. If both C_i and E_i are at least 2, then C_i+E_i-C_i*E_i<=0, impossible since d*K_i>0. Thus at a negative index at least one endpoint is 1. For either choice of endpoint equal to 1, the expression for d*K_i is positive with z_i<0 only when z_i=-1, in which case d*K_i=1. This forces d=1 and K_i=1.

There can be at most one such index. Indeed for d=1 a negative index has l_i=A_i+1, and contributes A_i/(A_i+1)>=1/2 to the leading-coefficient sum of 1. Two such indices would leave no room for the strictly positive third contribution. With a unique negative index i, the equations for the z_i force both C_i>=6 and E_i>=6, contradicting that one is 1.

Thus every surviving even-seed template must have nonsquarefree excess. More precisely it must have a prime shared by two entries at one endpoint, or a prime common to C_i and E_i at the same index. This supersedes the [two-prime squarefree exclusion](four-prime-asymmetric-two-prime-excess.md) while leaving its allocation congruences available for simple factors of a nonsquarefree M.
