# Weighted determinant counts for Type I without a divisor maximum

Partial research for Erdős #287; no claim or resolution. This addresses the nonzero Type I coefficient norm in [Peng, §5.2](https://hexagonmath.org/pdf/2612.00039v1#page=13), not the spectral inequality applied to that norm.

Fix integers T,H,q >= 1. Let a,b lie in [T,2T), h,l in [1,H], and keep a = b mod q with gcd(ab,q)=1 and h = l mod q. Use a fixed frequency sign, handled here by taking positive frequencies; negating both does not affect the norm. Retain only D=hb-la nonzero. At a fixed q let E be the squared norm of the coefficient indexed by (ab,D). Allow arbitrary complex summand weights, of modulus at most tau(a)^j tau(b)^j, and any subset of the records.

**Claim.** For fixed j and eta>0, if q<=T^(1-eta), then with L=(1+log(2T))^B for some B depending only on j and eta, and constants depending only on j and eta,
```
 H >= q:    E << L (T^2 H^2/q^2 + T H^3/q).
 H <  q:    E << L T^2 H/q.
```
No maximum of tau(n) on a long interval occurs. The bound is valid with additional congruences (in particular modulo Fq) or further retained-tuple tests, since we majorize all weights by their absolute values and discard these restrictions.

### Pass the multiplicity to a weight inside the counting sum

At a fixed product and determinant, group records by the ordered factorization (a,b). There are at most tau(ab) such groups. Within one group, two solutions differ by an integer multiple of (a/g,b/g), with g=gcd(a,b). Thus there are at most 1+(H-1)g/T solutions in each group. Two Cauchy inequalities give
```
 E <= sum_{retained records} tau(ab) [1+(H-1)g/T] tau(a)^(2j) tau(b)^(2j).
```
For H<q the congruence forces h=l, and D=h(b-a) is nonzero, so h is fixed by D,a,b. Omit the bracket entirely in this case. Bound tau(ab)<=tau(a)tau(b) and put A=2j+1.

### Mean bounds

For any unit class c mod q, `sum_{a in [T,2T), a=c mod q} tau(a)^A << (T/q)L`. Here is a direct proof. Write X=2T and alpha=eta/2; the progression has length T/q >= X^alpha for T>=2. Discard the at most 4/alpha prime factors above X^(alpha/4), with multiplicity. Pack the others greedily into factors of size at most X^(alpha/2). Every closed group except the last exceeds X^(alpha/4), so there are at most ceil(4/alpha)+1 groups. The original weight is bounded by a constant times the maximum, over group factors d|a, of tau(d) to the A-th power times the number of groups in the exponent. Equivalently it is bounded by a constant times the sum of those amplified weights over all d|a with d<=X^(alpha/2). Every d counted is a unit mod q. The number of multiples of d in the class is at most 2T/(qd). Finally for integer B0>=1, tau(d)^B0<=tau_{2^B0}(d) and the reciprocal sum of the latter up to X is at most (1+log X)^(2^B0), by the factorization definition of tau_m.

The all-pairs gcd sum costs only a logarithmic factor:
```
 sum_{a,b in [T,2T)} tau(a)^A tau(b)^A gcd(a,b)
 <= sum_{d<=2T} d (sum_{d|a, a in [T,2T)} tau(a)^A)^2
 << T^2 (1+log(2T))^B.
```
For the last step, use tau(du)<=tau(d)tau(u), the counting bound for tau_{2^A} at 2T/d, and the reciprocal mean of tau(d)^(2A).

For H>=q, at most 2H^2/q ordered frequencies satisfy h=l mod q for any a,b. The constant term in the bracket uses the unit-class mean and costs at most O(L T^2 H^2/q^2). The term involving g uses the all-pairs gcd sum and costs at most O(L T H^3/q). For H<q there are at most H common frequencies and the unit-class mean gives the stated bound.

### Where it applies and where it stops

Use T=R/ell up to dyadic constants in the stripped Type I block. The argument covers the same two height regimes with q, rather than Q, at the threshold. With q in [Q,2Q) the transition H in [Q,2Q) can be split by this condition; the high formula is comparable to the low one there. Summing the unweighted estimates in q reproduces the length monomials R^2 H^2/Q + R H^3 in the high regime and R^2 H in the low regime, up to the stripped small factors and logarithms. In the application the fixed positive gap between log_x(Q) and log_x(R/ell) is needed for the unit-class estimate. The divisor powers on the main coefficients are fixed (possibly very large), so the log cost here does not grow with k. This does not account for the outer root-label weights, the spectral-level factors, the Type II multiplicities, or a revised explicit common starting scale.

### Exact check

Direct weighted enumeration of the product-and-determinant fibers gave 2,277 cases, comprising 1,560,942 retained records. The ranges were T=2..13, q=1..min(T,7), H=1..11, j=0..2 with weight tau(a)^j tau(b)^j. In all cases, T times the exact norm was at most the integer quantity obtained by summing tau(ab) times the squared weight times [T+(H-1)g] over the records. There were 546 cases with H<q. This tests the counting inequality only.
