# Four reciprocal pairs of short powers extend to an integral basis

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$, let $`K=\mathbb Q(\alpha)`$ and put $`h=\log M(\alpha)`$. Let $`S`$ consist of eight distinct integer exponents invariant under reflection in their common midpoint. Write $`E=\max S-\min S`$ and $`L=Eh/d`$. Then

- If $`\sum_{e\in S}\alpha^e\in 2O_K`$, then $`L\ge1/8192`$. This allows every signature and arbitrary ramification.
- If the minimal polynomial of $`\alpha`$ is reciprocal and $`L\lt1/8192`$, all eight powers are independent in $`O_K/2O_K`$.
- If $`\max(h,L)\lt1/202500`$, the eight powers extend together to an integral basis of the maximal order $`O_K`$.

The midpoint may be a half-integer. The proof gives different weights to the sign patterns at the doubled exponents. Giving equal weight to all signs at both scales loses the inequality even for four inverse pairs. The unrestricted six-power theorem covers all smaller supports of size at most six. [Six short powers and their Frobenius sign products](six-short-powers-and-the-frobenius-sign-product.md).

## The weighted angular product

For $`\theta_1,\ldots,\theta_4\in\mathbb R`$, $`k\in\{1,2\}`$, and signs $`\epsilon\in\{-1,1\}^4`$ taken modulo simultaneous reversal, set

```math
 C_{k,\epsilon}=2\sum_{j=1}^4\epsilon_j\cos(k\theta_j),\qquad
 B_{k,\epsilon}=2\sum_{j=1}^4\epsilon_j\sin(k\theta_j).
```

Give every $`C_{1,\epsilon}`$ and $`B_{1,\epsilon}`$ weight 24, and every $`B_{2,\epsilon}`$ weight 6. Give $`C_{2,\epsilon}`$ weight 21 for each of the four sign classes with one minority sign, weight 2 for the all-equal class, and zero otherwise. With $`F`$ ranging over the positive-weight forms, one has

```math
 \sum_F w_F=518,\qquad \sum_F k_F w_F=652,\qquad
 \prod_F |F|^{w_F}\ \lt\ 2^{518}e^{-1}.
```

The [integer interval verifier](verify_four_reciprocal_pair_signs.cpp) proves the last inequality on the full torus. Changing the sign of any angle permutes the sine classes, which have equal weights within each scale. It fixes every cosine. Permuting the angles preserves all weights. Replacing all four angles simultaneously by $`\pi-\theta_j`$ negates the level-one cosines and level-two sines. Thus the verifier can sort the angles in $`[0,\pi]`$ and restrict to $`\theta_1+\theta_4\le\pi`$, including boundary ties.

On each box of angular radius $`r`$, enclose each center value $`F_0`$ and its four partial derivatives. Throughout the box,

```math
 |F-F_0|\le r\sum_j|\partial_j F_0|+4k_F^2r^2,
```

since each signed coordinate term has second derivative of absolute value at most $`2k_F^2`$. Use the upper tangent $`\log x\le\log H+x/H-1`$ with a positive height $`H=2^{a/16}`$. Where $`F`$ may change sign, insert the absolute upper bound for $`|F|`$. Where its sign is fixed, use $`|F|=\pm F`$. Sum those signed trigonometric terms before bounding the total gradient and the unmixed second-derivative remainders. A vanishing form makes the original product zero. All cosine and sine table entries, tangent heights, logarithms of heights and radius bounds use outward integer rounding. Run `c++ -std=c++17 -O3 verify_four_reciprocal_pair_signs.cpp -o /tmp/four-pair-signs && /tmp/four-pair-signs` with a compiler supporting 128-bit integers. The verifier visits $`1,5,31,250,2532,26151,10860,196`$ admissible boxes at depths zero through seven and certifies $`0,0,0,0,433,25351,10844,196`$ at those depths. The largest terminal upper bound for the weighted log is $`6006069066/2^{24}`$.

## An integer product at the original exponents

Translate $`S`$ by its minimum so its reflection is $`e\mapsto E-e`$. Translation multiplies the selected powers by a unit. Suppose the sum of all eight powers vanishes modulo $`2O_K`$. The same holds at doubled exponents by Frobenius. At each level choose independent signs on the four pairs. Giving opposite signs at the two ends of every pair produces the sine row; giving equal signs produces the cosine row. Every corresponding signed polynomial $`f(X)`$ evaluates in $`2O_K`$.

If a positive-weight factor vanishes at $`\alpha`$, its eight nonzero coefficients have absolute value one and its degree is at most $`2E`$. The coefficient bound gives $`2L\ge1/(64\cdot8^2)`$. Otherwise its norm has absolute value at least $`2^d`$. Form the integer polynomial $`Q=\prod_f f^{w_f}`$ of degree at most $`652E`$. For $`X=e^{it}`$, remove from each level-$`k`$ factor the unit phase $`e^{ikEt/2}`$ and, for a sine row, a factor of $`i`$. Its absolute value agrees with the corresponding angular form at the four angles $`(e-E/2)t`$, one per pair. The radial maximum principle, applied to $`Q`$ and $`X^{652E}Q(1/X)`$, gives

```math
 |Q(z)|\le 2^{518}e^{-1}\max(1,|z|)^{652E}.
```

Taking norms gives $`2^{518d}\le 2^{518d}e^{-d}M(\alpha)^{652E}`$ and hence $`L\ge1/652`$. This proves the first assertion, including both possible parities of $`E`$. [Coefficient correlation bound (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

For a reciprocal unit, $`\alpha\mapsto\alpha^{-1}`$ is an automorphism of $`K`$ preserving $`2O_K`$. A binary relation on seven terms omits one exponent $`u`$. Reflect the relation and multiply by $`\alpha^E`$. Adding the two relations leaves precisely $`u,E-u`$, which are distinct because all eight exponents form pairs. The six-power binary bound excludes this and every relation on at most six terms when $`L\lt1/8192`$. This proves binary independence of the full list.

Under the stronger hypothesis of the integral-basis assertion, Smyth's lower bound supplies reciprocity. Rational independence follows from the same coefficient bound in width $`E`$. If an odd prime divides the index in the saturation, the centered lift of an order-$`p`$ class can be chosen with squared norm at most $`8(p+1)/(12p)\le8/9`$. Put $`L_*=\max(h,L)`$. The normalized squared-norm bound then yields

```math
 1\ \le\ e^{2L}\frac89\left[1+7\left(\frac{15}2\sqrt{L_*}+2L_*\right)+32L\right]
 \ \lt\ \frac{202500}{202498}\frac89
             \left[1+7\left(\frac1{60}+\frac2{202500}\right)+\frac{32}{202500}\right]
 \ \lt\ 1.
```

Binary independence excludes an even index. The eight powers therefore span a saturated subgroup of the free group $`O_K`$ and extend to a basis. [Smyth’s bound for nonreciprocal integers](https://doi.org/10.1112/blms/3.2.169). [Centered lifts and squared-norm inequality (3)](primitive-lattices-from-five-short-powers-of-a-small-mahler-unit.md#odd-primes).

## Limits on the next two reflection patterns

For four pairs plus a central term, and for five pairs without a central term, there is a probability law on the respective phase torus with the following property. For **each individual choice** of signs on all terms, the expected logarithm of the modulus exceeds $`\log2`$, simultaneously at every doubling iterate. Thus no fixed nonnegative weighting of individual signed lifts and Frobenius iterates can give a pointwise geometric upper bound of two on either torus. This concerns the test on the full phase torus. Integral dependencies of nine or ten short powers require a separate argument.

The [exact resultant verifier](verify_reciprocal_sign_obstructions.gp) gives the two laws as lists of atoms $`(d,(t_1,\ldots,t_n),a)`$ of integer weights totaling 1000. Given an atom choose a primitive $`d`$-th root $`\zeta`$ uniformly, invert each phase $`\zeta^{t_i}`$ independently with probability one half, and permute all coordinates uniformly. All $`d`$ are odd, so doubling preserves this law. Up to negating the whole form one may take a central term positive when present. A fixed sign pattern on the pairs has $`s`$ pairs with equal signs, of which $`p`$ are both positive. The inversions and permutations average it uniformly over the $`b=\binom ns\binom sp 2^{n-s}`$ signed patterns of this type. For one such pattern form the integral polynomial $`f(T)`$ at the exponents $`\pm t_i\bmod d`$, adding its prescribed center. The average of $`\log|f(\zeta)|`$ is $`\log|\mathop{\rm Res}(\Phi_d,f)|/\varphi(d)`$. If $`R_d`$ is the product of the $`b`$ absolute resultants for that atom and $`D`$ is the least common multiple of the occurring $`\varphi(d)`$, the required test is exactly

```math
 \prod_{\rm atoms} R_d^{aD/\varphi(d)}\ >\ 2^{1000bD}.
```

For four pairs without a center, let $`\omega`$ be a primitive cube root. Give the two atoms $`(1,1,1,\omega)`$ and $`(1,\omega,\omega,\omega)`$ respective probabilities $`2/5`$ and $`3/5`$, again allowing inversions and permutations. For each fixed subset of equal-sign pairs, average uniformly over the $`16`$ independent pair signs. The same resultant test, now pooling the $`p`$ classes with their multiplicities, gives a geometric mean larger than two for each of the five possible values of $`s`$. This shows where the unequal weights in the positive eight-term result enter.

Running `gp -q verify_reciprocal_sign_obstructions.gp` checks these integer inequalities for all 15 sign classes on four pairs with a center and all 21 on five pairs without one.
