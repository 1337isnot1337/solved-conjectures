# The equal-exponent boundary has an explicit residual cubic-class test

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This strengthens the boundary A=e in the [all-denominator gap-prime classification](four-prime-asymmetric-gap-all-bad-no-close-roots.md). The result exactly characterizes a finite-field reduction, not the existence of a rational template.

At an odd gap prime l let all three denominator exponents equal b, and suppose the excess valuation A=3b-e equals e. The root-distance result gives e=3m, b=2m, and r_i=W_ij=m. Write delta=d/l^(3m) and F_i=l^(2m)q_i. Substitute t=l^m z and put p_i(z)=F_i(l^m z)/l^m. Their reductions modulo l are linear, with nonzero constants and slopes and pairwise distinct roots. The normalized identity divided by l^(6m) becomes
```
delta p_1 p_2 p_3 - z² (p_1 p_2 + p_1 p_3 + p_2 p_3) = 1    mod l .
```
Write p_i=c_i(1+u_i z). The constant and linear coefficients show delta product c_i=1 and sum u_i=0. The u_i are distinct and nonzero. Put P=product(1+u_i z). The displayed identity is equivalent to
```
sum_i (1/(delta*c_i))/(1+u_i z) = (P-1)/(z² P).
```
The right side has no pole at zero and is proper. Computing the three simple partial fractions gives
```
m_i := 1/(delta*c_i) = -u_i^4 / product_{j!=i}(u_i-u_j).
```
Their product is (product u_i)^4 / Delta², where Delta=product_{i<j}(u_i-u_j). The condition delta product c_i=1 is exactly delta² product m_i=1. Thus **delta=±Delta/(product u_i)²**. Conversely these conditions on any distinct nonzero zero-sum triple, with c_i=1/(delta*m_i), imply the complete reduced identity. This converse concerns only the finite field.

## Consequences and exact finite-field check

No such zero-sum triple exists at l=3 or l=5. At 5 any three distinct nonzero residues omit one nonzero residue, and the sum of all four is zero. Thus the earlier boundary exclusion at 3 extends to 5.

For l>=7 a triple exists (1,2,-3), and multiplying the u_i by a common unit changes delta by an inverse cube. Changing the sign is already covered because -1 is a cube. Hence for l=2 mod 3 with l>=11 every nonzero delta passes this reduced test. For l=1 mod 3 the attainable cube classes are exactly the residues
```
((1-x)*(2+x)*(1+2x))/(x²*(1+x)²)    modulo cubes,
```
with x such that 1,x,-1-x are distinct and nonzero. This expression is Delta/(product u_i)² for u=(1,x,-1-x).

Enumerating x and the common unit for every odd prime through 199, I found that at l=7 only the cube class passes; at l=13,19,31,37 exactly two of the three classes pass; and at every tested l=1 mod 3 with l>=43 all three pass. These are finite observations, not an assertion for primes beyond 199. Passing the test does not establish higher-power lifting, globally admissible coefficients, or a primary pseudoperfect extension.
