# Erdős #287: recenter the sieve’s Euler factors

**Partial proof about the model integrals in §4.3, not a new prime-distribution estimate or a bound for the full conjecture.** In [Peng’s preprint](https://hexagonmath.org/pdf/2612.00039v1#page=8) the displayed integral-error calculation charges a shift-independent O(1/U) error against an enormous Fourier prefactor. Normalize the local factor by its value at zero first. The error from the quotient is then *quadratic in the shifts*, and the model calculation does not need the exponential lower limit on U.

## Local lemma

Let r≤k, p≥8k+8, and b∈{p,p−1}. For complex coordinates |x_i|,|y_i|≤1 set
```
S = sum_i (x_i+y_i−x_i y_i),
L_i = (1−x_i/p)(1−y_i/p)/(1−x_i y_i/p),
G = (1−S/b)/prod_i L_i .
```
All factors are nonzero on this polydisc; use the logarithms from the power series at individual factors. A differentiation gives
```
∂log G/∂x_i
 = (1−y_i) { p/[(p−x_i)(p−x_i y_i)] − 1/(b−S) } .
```
The braced difference has modulus at most 20k/p². In fact after subtracting 1/p from each term, the first remainder has size at most (2p+1)/(p(p−1)²), and the second at most (1+3k)/(p(p−1−3k)). The derivative in y_i is symmetric. Integrate along the straight path from all ones to the chosen point. In this path the factor |1−y_i| scales linearly with the path parameter, as does |1−x_i|. Consequently
```
|log G(x,y)−log G(1,1)| ≤ (20k/p²) sum_i |1−x_i||1−y_i|.
```
For x_i=p^−s_i, y_i=p^−s'_i, with Re s_i,Re s'_i≥0, use |1−p^−s|≤|s|log p by integration. At max shift σ, the sum of log errors at primes p>U is thus O(k² σ² (1+log U)²/U), using the integral for sum_{n>U}(log n)²/n². The inequality is uniform under a varying active set of at most k coordinates. Choosing b=p for k coordinates or b=p−1 for k−1 coordinates gives exactly the same G(1,1), since both specialize to (1−k/p)/(1−1/p)^k.

The underlying one-coordinate factor L_i also has derivative divisible by 1−y_i, with remaining bound p/(p−1)². Thus omitting the primes dividing W changes its *shifted-to-zero ratio* in the log by O(σ² Λ_W), where Λ_W=sum_{p|W}(log p)²/p. If W contains the primes through U and the prime divisors of R, with no others, then Λ_W=O((1+log U)²+(log R)²/U), by the elementary theta upper bound and partial summation for the small primes. For the truncated auxiliary coordinate up to y, the same estimate costs O(σ²(1+log y)²). No 1/U term has to be estimated on its own.

## Bringing the local estimate into the model integrals

Choose an integer U≥100(k+1)², and compare each Euler product with its model normalized at zero, retaining the singular factors exactly. In the auxiliary model keep the separate R_y and the local product through y from §4.3. Write v=log N and σ≤2v^−2/3 inside the box of frequencies bounded by v^1/3. At those frequencies the ordinary coordinate's full zeta quotient is its leading factor s_i s'_i/(s_i+s'_i) times 1+O(σ²). To see the quadratic error, set g(z)=log(z ζ(1+z)) on a small fixed disc around zero and use g(s+s')−g(s)−g(s')=O(|ss'|), by integrating the bounded second derivative. For the auxiliary coordinate there is no full zeta model: use its truncated L_i product at zero; its cutoff Fourier integral then evaluates the cutoff at zero. Since log y=v^1/3, this contributes O(v^−2/3) in the logarithm. Thus a bound for the low-box log error is O(B), where
```
B = [ k(1+Λ_W) + k²(1+log U)²/U ] v^−4/3 + v^−2/3.
```
Omit the last term in the mass and individual-prime models. This compares the prefactors before integration; it does not depend on the signs of the Fourier coefficients.

For completeness, the Fourier integrals allow this gain to survive the absolute summation. Use the same smooth kernel (4) and extension as §4.3, with fixed δ and h between k^−2 and 1 as in the existing choices. For each one-dimensional factor, three integrations by parts bound the weighted Fourier L¹ norm with weight 1+|t| by k^{O(1)}: derivatives through order 3 have polynomial size, by the same cutoff derivative inequality used in §4.3. For the far tail, use m=60k+60 integrations in one coordinate only. The derivative bound displayed there is exp(O(k log k)) (use h^−1≤k² and m=O(k)); there is no need to apply that large bound in the other coordinates. The auxiliary cutoff, whose scale is fixed, obeys the same bounds. There are at most k^{2k} tensor pairs. For the model, |v s s'/(s+s')|≤(1+|t|)(1+|t'|), so the normalized absolute model mass is exp(O(k log k)). The contribution with any |t|>v^1/3 is bounded using the single tail integral and polynomial norms everywhere else.

For the **actual** product on the far tail, take absolute values prime by prime to bound it by (1+v)^{6k}, since the real parts of all shifts are 1/v. Removing its scalar normalization costs at most a constant times v^{k+1} (the singular series is bounded below for this U, W/φ(W)≥1, and the auxiliary product through y has reciprocal O(1+log y) by Mertens). The tail gain v^{−(m−1)/3} then absorbs these powers. Combining the low box and the tails gives the following model error **after factoring out the scalar main term, and before division by the kernel moment**:
```
exp(O(k log k)) · (B + v^−10k)
```
when B is sufficiently small. This is also relatively small compared with I,J,L≥k^−4k once log v≥C[k log k+log(2+log R)] for sufficiently large absolute C (fixed sieve parameters). It leaves room for any fixed desired relative precision. In the pair application, impose y>max(U, all primes of R) separately as in the paper; the same sufficient scale can ensure it for U=ceil(100(k+1)²).

This removes the standalone requirement to make 1/U tiny after applying the Fourier prefactor. It reduces the **initial range of primes included in W** in the Euler-model calculation from exponential in k^6 to polynomial in k; exceptional prime divisors of R are still included. It does not license a substitution into (8), (10), or (17) as stated. The actual prime counts, upper-sieve signed remainder, and level-dependent estimates have not been re-proved. Their scale requirements may dominate completely.

## Which error terms remain at the smaller model scale?

With U polynomial, log W=O(U+log R). The same order of log v used above, increasing the absolute constant and allowing log(2+log D), also suffices for two other displayed error comparisons in §4.3, **assuming (6) and the paper's stated crude tuple counts**:

- Let E=N/(10^8 W k^{4k} v^k) as in the paper. For the mass, rounding contributes N^{2δ}(1+v)^{2k}, negligible relative to E when log W+k log(kv)=o(v). For individual and auxiliary moments, (6) at endpoints O(DN), multiplied by the tuple bound N^{2δ+4δ²}(1+v)^{2k}, loses at most that power of N times (DN)^{31/32} and a polynomial factor in v and log(DW). Prime powers have a smaller exponent. The exact exponent gap 1−31/32−2δ−4δ² exceeds 0.03 in both rows, so the remaining logarithmic budget is O(log(DW)+k log(kv))=o(v). This comparison does not require a factor exp(k^8) in log v.
- The displayed overlap error N(100k/y)(20v)^{25k} is less than E/10 once log W+O(k log(kv)) is sufficiently smaller than log y=v^{1/3}, again at the same order of log v.

The signed remainder, in contrast, needs a substantial saving uniformly for the long main moduli and labelled auxiliary roots from Theorem 5.1. The smaller-M claims must wait for that proof and its divisor bookkeeping; its existing published hypotheses still cannot be met by replacing only the Euler-product estimates.

## Reproduction

[Exact rational checks](check-euler-variation.js) verify the 138 zero-shift mass/prime normalization identities and 17,250 local derivative bounds with the linear vanishing factors. They sample real points in the polydisc; the complex bounds above are analytic rather than inferred from examples.
