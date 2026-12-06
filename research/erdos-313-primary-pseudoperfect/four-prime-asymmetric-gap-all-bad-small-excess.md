# Gap primes in all denominators: constraints when the excess is smaller than the gap valuation

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns the even-seed three-quadratic template and does not resolve the conjecture.

Let l divide d to exponent e; take the known denominator exponents (a,b,b) with 0<b<e and a>=b. Set a_i=(a,b,b), F_i=l^(a_i)q_i and A=a+2b-e=v_l(M). Consider 0<A<e. At either endpoint the valuations of the F_i sum to A by the exact identity, and the endpoint valuations agree index by index (the endpoint arguments differ by a multiple of l^e and each valuation is below e).

At any endpoint, a vanishing reduction has a simple root there: the primitive F_i also vanishes modulo l at t_0, which is a distinct residue. There cannot be exactly one vanishing reduction. Indeed, differentiating the normalized identity at 0 and dividing by d gives
```
(F_1 F_2 F_3)'(0) = sum_i l^(a_i) (product_{k!=i} F_k)(0).
```
The right side is zero modulo l, but with exactly one simple zero the left side would be a unit. The argument at -d is the same with the opposite sign on the right.

## Exact root-distance equations

For each i with r_i=v_l(F_i(0))>0, let x_i be its l-adic root reducing to 0. The simple-root factorization gives v_l(x_i)=r_i, so v_l(D(x_i))=2r_i since r_i<e. If F_j is a unit at 0 set W_ij=0; otherwise W_ij=v_l(x_i-x_j), which equals v_l(F_j(x_i)). Evaluating the exact polynomial identity at x_i leaves only the pair excluding i:
```
2r_i + sum_{j!=i} W_ij = a+2b-a_i.
```
In particular the x_i cannot coincide. Unequal r_i,r_j give W_ij=min(r_i,r_j); equal radii allow a closer pair.

## Exactly two vanishing reductions

This is possible only if a>b, since for a=b all normalized reductions are proportional. The two vanishing indices are necessarily 2,3, because their reductions are negatives and a unique vanishing index is impossible. Their right sides in the root equations coincide, hence r_2=r_3=A/2. Their separation is exactly v_l(x_2-x_3)=a+b-A=e-b, so **A is even and A/2<=e-b**. This proof does not constrain the two unit values elsewhere.

## Equal exponents and positive small excess

If a=b, every r_i is positive and the right sides are all 2b. Order r_1<=r_2<=r_3. If r_1<r_2 then all distances from x_1 have valuation r_1, so its left side is 4r_1, strictly smaller than that for x_2. Thus r_1=r_2.

- If r_1=r_2=r_3=r, the three equations force all three pair-distance valuations equal to b-r. Since 3r=A=3b-e, necessarily **3 divides e**; the common pair-distance valuation is e/3. It is at least r, which requires 2e>=3b; strict inequality already holds by A<e.
- If r_1=r_2=r<r_3=s, then W_13=W_23=r. The equation at x_3 gives r+s=b. Together with 2r+s=3b-e, this gives **r=2b-e, s=e-b** and W_12=2s-r. Positivity and strict ordering require 3b/2<e<2b.

For example, with 0<A<e and a=b, if e>=2b and e is not a multiple of three, the entire local case is excluded independent of sizes. The classification uses only a necessary root-distance system; it does not furnish templates for surviving parameters. Excess at least e, as well as unequal denominator exponents with all three reductions vanishing at the endpoints, remains outside the exclusion.
