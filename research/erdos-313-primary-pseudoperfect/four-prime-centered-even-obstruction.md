# Centered three-quadratic templates cannot extend an even seed

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This rules out the centered-slope branch of the (1,2,2,2) rational-polynomial construction at **all even seeds**, not arbitrary four-prime extensions or the full problem.

Use the notation of [the slope reduction](four-prime-three-quadratic-slopes.md). The linear candidate is p=t+d with d>0, and D=t(t+d). For a centered quadratic the three quadratic candidates have values
```
x = t+d/2,  X = D+b,
q = X/alpha, r = (X+e+u*x)/beta, s = (X+e-u*x)/beta,
d = alpha+2*beta.
```
In addition to positive weights and b>0, the polynomial identity implies
```
d*b + 2*beta*(e-u^2) = 0,
e/beta = (alpha/beta)*(b/beta)/2 - 2/(d*(b/beta)^2).   (*)
```
Both are identities in the rational parameters, before any specialization.

Suppose t is a positive even integer and p,q,r,s are all odd integers. In particular this is necessary at an even primary pseudoperfect seed for any extension by distinct primes coprime to the seed. Since p is odd, d is an odd integer. Let H=(r+s)/2 and K=(r-s)/(2t+d); both are 2-adic integers because H is an integer and 2t+d is odd. Thus
```
u = beta*K,  b = alpha*q-D,  e = beta*H-alpha*q.
```
Work in the rational numbers with the 2-adic valuation, so a 2-adic integer here is just a rational with odd reduced denominator.

* If beta is 2-adically integral, alpha=d-2*beta is an odd unit. Therefore b=alpha*q-D is an odd unit (D is even). Also e and u are 2-adically integral. The equation d*b+2*beta*(e-u^2)=0 is impossible: its first summand is odd and its second even.
* Otherwise put Y=alpha/beta=d/beta-2 and B=b/beta=Y*q-D/beta. Both Y and B are 2-adically even, since 1/beta is even. But e/beta=H-Y*q is integral. In (*), Y*B/2 is even, while 2/(d*B^2) has valuation 1-2*v2(B) <= -1. The right-hand side has negative valuation, a contradiction.

The proof permits arbitrary rational polynomial coefficients. It uses neither integer-valuedness on other seeds nor primality beyond the odd specialization. It leaves odd seeds and templates with three nonzero distinct slopes open.

## A geometric restriction on the remaining asymmetric branch

Write Q_i=x^2-A+a_i*x+b_i, with A=d^2/4, as in the slope reduction, and put C=product(alpha_i)>0. At a real root of any Q_i the master identity gives
```
-(x^2-A)*alpha_i*product(Q_j: j != i) = C.
```
The Q_i have no common roots. If there are real roots, at the leftmost or rightmost real root all other Q_j are positive, since they are monic and have no roots farther out in the corresponding direction. Both extremes must therefore lie strictly inside (-d/2,d/2), and so must all the real roots. At every such root the other two Q_j have positive product. In particular the open intervals between the two distinct roots of a real-rooted Q_i are pairwise disjoint: the first left endpoint entering an already active interval would be in exactly one other interval and give a negative product. No double root can lie inside one of these intervals either.

At x=±d/2 each Q_i is consequently positive, so b_i>(d/2)|a_i| for every i. Expansion of
```
d = (x^2-A)*sum_i(alpha_i/Q_i) + C/product_i(Q_i)
```
at infinity through x^(-2) gives sum_i(alpha_i*b_i)=sum_i(alpha_i*a_i^2), in addition to the known weighted slope equation. The strict endpoint inequalities imply max_i |a_i|>d/2: otherwise each a_i^2 <= (d/2)|a_i| < b_i, contradicting the weighted identity. These restrictions alone do not eliminate the asymmetric case.
