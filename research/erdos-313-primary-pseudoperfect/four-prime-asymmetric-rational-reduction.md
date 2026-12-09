# Exact rational reduction for asymmetric three-quadratic extensions

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns the (1,2,2,2) polynomial branch, not arbitrary extensions. It yields an exact algebraic test for templates and rules out a full parameter branch over the reals.

Normalize y=t/d, x=y+1/2, A=1/4, D=x²-A, C=d^(-4), as in [the local reduction](four-prime-asymmetric-two-adic.md). Write the normalized quadratics as Q_i/alpha_i, with Q_i=D+s_i*x+b_i monic and alpha_i>0. Then the target identity is
```
product Q_i - D sum_i(alpha_i product_{j!=i} Q_j) = C product alpha_i.
```
By [the slope argument](four-prime-three-quadratic-slopes.md) the slopes are distinct. Interpolate b_i=u*s_i²+v*s_i+w uniquely. Write S=sum s_i, P=sum_{i<j} s_i*s_j, T=product s_i and K=(1-u)(1-2u).

## Three scalar equations from division by the quadratic numerators

For each i put
```
Delta_i = (s_j-s_i)(s_k-s_i),
L_i = b_i-A,
B_i = 2v + u(S+s_i),
M_i = v² + uv(S+s_i) + u²(P+s_i²).
```
Modulo Q_i the left hand side reduces to alpha_i*Delta_i times the remainder of
```
(s_i*x+b_i)(x²+B_i*x+M_i).
```
Indeed Q_j-Q_i=(s_j-s_i)(x+v+u(s_i+s_j)), and -D reduces to s_i*x+b_i. The linear coefficient of the remainder is
```
s_i³+s_i*A-2*s_i*b_i+(b_i-s_i²)*B_i+s_i*M_i.
```
Expressed as a polynomial in s_i this has degree at most three and leading coefficient K. For it to vanish at the three distinct slopes it must equal K(s³-S*s²+P*s-T). Coefficient comparison gives exactly
```
(u-1)(4v+(3u-1)*S)=0,
A+(u-2)*w+3v²+2uv*S+(-u²+3u-1)*P=0,
w*(2v+u*S)+K*T=0.
```
The constant remainder is R_i=L_i*(s_i²-s_i*B_i-b_i)+b_i*M_i. Both remainder formulas were cross-checked against direct division in 86,625 exact tests (with A=1 for the integer tests; the symbolic argument works for any A).

## Reverse direction without solving for separate weights

Let H_i=Delta_i*R_i. For positive weights and C>0 every H_i must be positive. Conversely, choose three distinct rational slopes and rational u,v,w satisfying the three equations and H_i>0. Set
```
Z = sum_i(1/H_i),
alpha_i = 1/(Z*H_i),
C_required = Z²*product_i(H_i).
```
The reconstructed weights sum to 1, so the left hand side has degree at most 5. Modulo each Q_i it equals 1/Z by construction. Nonzero H_i prevent common roots: at a common root the expression giving H_i would vanish. Consequently the left hand side minus 1/Z is divisible by the degree-six product of the Q_i; it is identically zero. This establishes equivalence, with no supplementary weighted-slope conditions. To get the desired rational-polynomial identity for an integer gap d one must have C_required=d^(-4). In particular product H_i must have square class 1 over the rationals. Positive prime specialization is a separate test.

For u!=1 the equations simplify further:
```
4v = (1-3u)*S,
w*S = 2(2u-1)*T.
```
At nonzero S this determines v,w from u and the slopes; the middle equation then has degree at most two in u. If S=0 and the slopes are all nonzero, one obtains u=1/2 and v=0 instead.

## The branch u=1 is impossible for positive weights

The weighted expansion at infinity gives sum alpha_i*s_i=0 and sum alpha_i*b_i=sum alpha_i*s_i². For u=1 it forces w=0. Thus b_i=s_i(s_i+v). By [the real-root confinement argument](four-prime-centered-even-obstruction.md), Q_i is positive at both endpoints x=±sqrt(A), so b_i>sqrt(A)|s_i|. Hence no slope can vanish and (s_i+v)²-A is positive for each i.

To simplify the constant remainder, use z=x+s_i+v. Then Q_i=z²-(s_i+2v)z+(s_i+v)²-A. The product being reduced is s_i*z*(z+s_j)*(z+s_k), whose constant remainder is
```
R_i = -s_i * ((s_i+v)²-A) * (S+2v).
```
For sorted slopes s_1<s_2<s_3 the signs of Delta_i are +,-,+. Since all H_i are positive, S+2v cannot be zero, and the two extreme slopes must have the same sign. This contradicts their weighted mean being zero with positive weights. Thus u=1 is impossible over the reals. The branches u!=1, including the potential rational fourth-power constraint and integer prime specialization, remain.
