# Finite searches at a fixed core when the repeated prime divides the gap

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). Let M=l^A S have a sole repeated prime l, with S squarefree and l not dividing S, and now suppose l divides the first gap d. Strip l-powers from the endpoints to obtain c_i,e_i, both with product S. The simple primes have finitely many oriented allocations. Write d=l^e d_0 with l not dividing d_0. This note proves fixed-core finiteness for two of the three remaining gap-prime shapes.

## The gap prime divides all three denominators

Use denominator exponents (a,b,b), 0<b<e. The [all-excess root classification](four-prime-asymmetric-gap-all-bad-no-close-roots.md) gives equal l-valuations r_i<e at the two endpoints, so C_i=l^(r_i)c_i and E_i=l^(r_i)e_i. Choose an index i with r_i=min_j r_j. In fact r_i<=b/2<e/2: if any index does not vanish the minimum is zero; otherwise the first root equation gives 2b=2r_1+W_12+W_13>=4r_i, since each root distance has valuation at least the smaller of its radii.

Because the even-seed centered quadratic is excluded, c_i-e_i is nonzero. The congruence C_i=E_i modulo d now forces l^(e-r_i) to divide c_i-e_i, and d_0 also divides it. Thus
```
l^(floor(e/2)+1) <= |c_i-e_i| <= S-1,     d_0 <= S-1.
```
This bounds the prime and the gap without an input cutoff. Also A=sum r_i<3e and a=A+e-2b<4e, bounding both denominator exponents. After these finite loops, the denominator and leading coefficient reconstruction is exactly the previous method. In particular S=1 is impossible in this shape.

## The gap prime divides one denominator and its good endpoint shares balance

Label the bad index 3. The [one-denominator gap classification](four-prime-asymmetric-gap-one-bad-lift.md) gives C=(U c_1,U c_2,c_3), E=(U e_1,U e_2,e_3), where U=l^r and A=2r. The untouched index forces d to divide c_3-e_3!=0, so d and the candidate prime divisors l are bounded immediately. The endpoint ratios equal c_i/e_i, so the two endpoint moments put k=dK_3 in the same finite interval as in the [earlier squarefree-core search](four-prime-asymmetric-squarefree-core-test.md), independently of r.

For each k the moments determine V_1=dK_1/U and V_2=dK_2/U uniquely. Indeed equality c_1/e_1=c_2/e_2 would make c_3/e_3 an inverse square, impossible for its squarefree numerator and denominator unless c_3=e_3=1. Now A_1,A_2 are units at l and d is divisible by l, so each K_i=dL_i-A_i at the good indices is a unit at l. Hence the reduced denominator of each V_i has l-valuation max(0,r-e); equivalently v_l(V_i)=e-r. The two recovered rational numbers therefore fix r exactly for each d,l. (Merely inspecting their denominators would suffice only when r>e.) Thus this shape also admits a finite exact search at every fixed S, with no bound assumed for l or r.

## Remaining case at this fixed core

The only omitted shape for a sole repeated prime dividing d is the one-denominator complementary allocation. In it d is still bounded by the untouched endpoint difference, but the two good valuations are (a-2e,e) and (e,a-2e), where a>3e is the bad denominator exponent. The endpoint ratio vector now depends on a. The argument using a fixed rational pair V_i above does not bound this moving exponent. Multiple repeated primes and a global bound for S are not addressed.
