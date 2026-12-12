# Isolating a small reciprocal factor while most coefficients are signs

Write $`m(P)=\log M(P)`$. For every monic irreducible $`P`$ with $`1<M(P)\le5/\sqrt{18}`$ there is a reciprocal irreducible $`H`$ with $`1<M(H)\le M(P)`$ satisfying the following. For every $`\varepsilon>0`$ there are arbitrarily long monic integer unit polynomials, of height at most two, having exactly two noncyclotomic irreducible factors. One is $`H`$ with multiplicity one. The other is nonreciprocal with multiplicity one and its degree tends to infinity. At least the following fraction of all coefficients have absolute value one:
```math
 1-\frac{m(H)}{\log2}-\varepsilon .
```
Only a fixed number of coefficients can have magnitude two as the length grows. The middle of every polynomial consists of repetitions of a single palindromic signed block, chosen for $`H`$ and $`\varepsilon`$. The end blocks have equal, fixed length, so reversal changes coefficients only within those two ends. If $`H`$ divides a Littlewood polynomial, every coefficient outside two fixed end blocks can be required to have absolute value one. The end block lengths may depend on the chosen factor. For a sufficiently small Salem input one may take $`H=P`$ and require height at most one everywhere.

Thus a failure of Lehmer's conjecture would already give reciprocal factors tending to measure one in this family, even as the proportion of sign coefficients tends to one. A lower bound for the whole polynomial controls the product of the two factor measures. Recovering a lower bound on the reciprocal factor from this product would require an upper estimate on the nonreciprocal factor. [Smyth's lower bound](https://doi.org/10.1112/blms/3.2.169). [Mahler measure of polynomials with odd coefficients](https://annals.math.princeton.edu/2007/166-2/p02).

## A signed block with few holes

The bounded-digit reduction provides $`H`$ and two nonzero multiples $`U,V`$ whose gcd has noncyclotomic part exactly $`H`$ with multiplicity one. The first is a monic unit polynomial of height one, the second has height at most two. Strip any initial power of $`X`$ from $`V`$, which preserves the gcd since $`U(0)`$ is a unit. By adding a sufficiently distant shifted copy of $`U`$ to $`V`$ if necessary, take the latter with unit leading coefficient and nonzero constant term while preserving the gcd and height. In the specified Salem case both heights can be one, for example when $`M(P)\le2^{1/6}`$. [Two bounded-digit equations isolating the factor](recovering-small-mahler-factors-from-bounded-digit-relations.md).

For every sufficiently large dyadic $`n`$, apply the erasure bound to the all-ones mask of length $`n/2`$. This gives a signed word $`W_0`$ divisible by $`H`$ with zero fraction at most $`m(H)/\log2+\varepsilon/2`$. Decrease $`\varepsilon`$ first if necessary so the word is nonzero. Append its reverse to form $`D_0(X)=W_0(X)+X^{n-1}W_0(X^{-1})`$. The two halves occupy disjoint intervals and have the same zero fraction, counting any leading and trailing holes. The second half is also divisible by $`H`$ since $`H`$ is reciprocal. The word $`D_0`$ is palindromic in its full length $`n`$. Require $`n>\max(\deg U,\deg V)`$. Put
```math
 J=1-X^n+X^{2n},\qquad D=D_0J,\qquad L=3n,\qquad V'=VJ(X)J(X^5).
```
The three copies in $`D`$ are disjoint and occupy exactly the three prescribed length-$`n`$ blocks, with their signs reversed in the middle. Hence $`X^{L-1}D(X^{-1})=D(X)`$ even when the outer coefficients vanish. The nine copies of $`V`$ in $`V'`$ are also disjoint. Thus the height of $`V'`$ equals the height of $`V`$. Its new factors are cyclotomic. At a primitive $`6n`$-th root $`\zeta`$, $`J`$ and $`J(X^5)`$ have simple zeros, and $`1-\zeta^L=2`$. For dyadic $`n`$ the degree of $`\zeta`$ is $`2n`$, so neither $`U`$ nor $`D_0`$ vanishes there. [One-sided erasure bound](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports).

If $`H`$ has a Littlewood multiple $`W`$ of length $`\ell`$, first form the fixed palindromic Littlewood word $`W_p(X)=W(X)+X^{2\ell-1}W(X^{-1})`$. It is divisible by $`H`$. For a sufficiently large multiple $`n`$ of $`2\ell`$, fill $`D_0`$ with consecutive copies of $`W_p`$. The words are palindromic and have no holes. A primitive $`6n`$-th root $`\zeta`$ avoids the roots of the fixed $`W_p`$ and $`U`$ for all sufficiently large such $`n`$. The multiplier $`(1-X^n)/(1-X^{2\ell})`$ is nonzero there, since $`\zeta^n`$ has order six. This establishes the same marker properties without requiring $`n`$ to be dyadic.

## Selecting the end blocks and factoring the polynomial

Write $`v'=\deg V'`$, which exceeds $`\deg U`$ since $`n>\deg U`$, and let $`a=c+v'+1`$ for a positive integer $`c`$. Put
```math
 F_t=U+X^a D(1+X^L+\cdots+X^{(t-1)L})+X^{a+tL+c}V'.
```
The end blocks are disjoint from the middle. The degree is $`N=2a+tL-1`$, so reversal about $`N/2`$ preserves the entire middle. In fact, with the fixed nonzero polynomial $`K(X)=U(X)-X^{v'}V'(X^{-1})`$,
```math
 F_t(X)-X^N F_t(X^{-1})=K(X)-X^N K(X^{-1}).
```
Here $`V'(0)\ne0`$ makes the reversed end polynomial of degree $`v'>\deg U`$. Thus all asymmetry is confined to the first and last $`a`$ coefficients. The nonzero palindromic middle also rules out antireciprocity.

Clearing the geometric sum gives
```math
 (1-X^L)F_t=A+X^{a+tL}B,\qquad
 A=(1-X^L)U+X^aD,\qquad B=(1-X^L)X^cV'-D.
```
Although both blocks depend on $`c`$, their common roots annul the fixed polynomial
```math
 (1-X^L)V'A-X^{v'+1}D B=(1-X^L)^2UV'+X^{v'+1}D^2.
```
Its constant term is $`U(0)V'(0)\ne0`$. At any of its nontorsion roots $`z`$ outside $`H`$, if $`D(z)\ne0`$, the equation $`B(z)=0`$ is impossible when $`V'(z)=0`$ and otherwise fixes at most one $`c`$, since the powers of $`z`$ are distinct. If $`D(z)=0`$, simultaneous vanishing of $`A,B`$ would force $`U(z)=V'(z)=0`$, excluded by the starting gcd and the cyclotomic multipliers.

At a root $`z`$ of $`H`$, if either $`(U/H)(z)`$ or $`(D/H)(z)`$ is nonzero, at most one $`c`$ makes $`(A/H)(z)=0`$ since $`1-z^L\ne0`$ and $`a=c+v'+1`$. If both vanish, $`(V'/H)(z)\ne0`$ by the simple common multiplicity in the starting gcd, so $`(B/H)(z)\ne0`$. Choose $`c`$ outside these finitely many exclusions. The primitive gcd $`G`$ of $`A,B`$ has exactly $`H`$ as its noncyclotomic part, once. At the marked primitive root $`\zeta`$ we have $`A(\zeta)=2U(\zeta)\ne0`$ and $`B`$ has a simple zero since $`V'`$ vanishes at least twice while $`D`$ vanishes simply.

Write $`A/G=A_0`$ and $`B/G=X^vB_0`$ with $`B_0(0)\ne0`$. These are integral polynomials, coprime after removing the monomial, and $`A_0(0)`$ is a unit. Put $`b=a+tL+v`$ and $`f=A_0+X^bB_0`$. Apply Schinzel's large-gap theorem with right coefficient $`c_0(X)=X^{\deg B_0}B_0(X^{-1})`$, left coefficient $`d_0(X)=A_0(X)`$ and exponent $`b+\deg B_0`$. We have $`c_0(\zeta)=0`$ because $`\zeta^{-1}=\bar\zeta`$ is also a root of $`B_0`$, whereas $`d_0(\zeta)\ne0`$. Thus $`c_0\ne\pm d_0`$. The rational function $`-d_0(X)/c_0(X^{-1})`$ has a simple pole at $`\zeta`$, ruling out every prime power and the exceptional constant times a fourth power. For all sufficiently large $`t`$ the noncyclotomic part of $`f`$ is a single irreducible factor with multiplicity one. [Schinzel's theorem and noncyclotomic corollary, Sawin–Shusterman–Stoll, Theorem 1.2 and Corollary 1.3](https://arxiv.org/pdf/1803.10811#page=2).

Its degree grows with $`t`$. In the Laurent polynomial ring the fixed expression
```math
 E=A_0(X)A_0(X^{-1})-B_0(X)B_0(X^{-1})
   =A_0(X^{-1})f(X)-X^bB_0(X)f(X^{-1})
```
satisfies $`E(\zeta)=|A_0(\zeta)|^2>0`$. Every reciprocal irreducible divisor of $`f`$ divides both $`f(X)`$ and $`f(X^{-1})`$ with its full multiplicity and hence divides $`E`$ with that multiplicity. Clearing a fixed power of $`X`$ bounds the total degree of all those divisors independently of $`t`$. In particular the total cyclotomic degree is bounded, so the one noncyclotomic factor has growing degree and is nonreciprocal for all large $`t`$. It is therefore distinct from $`H`$. Passing back from $`(1-X^L)F_t=Gf`$ to $`F_t`$ removes only cyclotomic factors.

The end coefficients of $`F_t`$ are units, and its overall sign can be normalized. Its two fixed end regions occupy $`2a`$ coefficients in total, independent of $`t`$. Its middle $`tL`$ coefficients have precisely the nonzero proportion of $`D_0`$. This proves the density and the claim about coefficients of magnitude two. The remaining uniform lower bound is for the measure of the isolated reciprocal factor itself. [Exact block and factor checks](verify_almost_littlewood_host.gp).

## An exact criterion for making every coefficient a sign

For a monic reciprocal irreducible noncyclotomic $`H`$, the following are equivalent.

1. Two Littlewood polynomials have a gcd whose entire noncyclotomic part is $`H`$, with multiplicity one.
2. There are arbitrarily long Littlewood polynomials with exactly one copy of $`H`$ and exactly one other noncyclotomic irreducible factor, simple and nonreciprocal. Their entire middle can be palindromic, leaving all disagreements with reversal in two fixed end blocks.

For the reverse implication take any one polynomial in the second assertion and its reversal. Their second factors are distinct by nonreciprocity.

For the forward implication repeat the two words $`U,V`$ to a common length $`s`$. Repeating a word only multiplies it by a geometric sum in a power of $`X`$, whose factors are cyclotomic. We may also make the first word palindromic. Write $`S_j(Y)=1+Y+\cdots+Y^{j-1}`$ and replace it by
```math
 S_j(X^s)\bigl(U+X^{js}\widetilde U\bigr).
```
This is $`j`$ copies of $`U`$ followed by $`j`$ copies of its reversal. At any nontorsion root $`z`$ of $`V`$ outside $`H`$, we have $`U(z)\ne0`$, and at most one $`j`$ is forbidden. If $`H^2\mid V`$, then $`U/H`$ is nonzero at a root of $`H`$ and the same argument after division by $`H`$ retains simple common multiplicity. Repeat $`V`$ to match the new length. Write $`s'`$ for this common length.

Repeat both new words to a sufficiently large common length $`N`$ multiple of $`s'`$, obtaining $`U_1,V_1`$. At a primitive $`6N`$-th root $`\zeta`$ the fixed words of length $`s'`$ are nonzero by degree, and the repetition multipliers are nonzero since $`\zeta^N`$ has order six. With $`y=X^N`$ put
```math
 D=U_1(1-y+y^2),\qquad C=V_1(1+y+y^2),\qquad L=3N .
```
Both words have length $`L`$ without any zero coefficient, and $`D`$ is palindromic. For $`t\ge1`$ take
```math
 F_t=D S_{t+1}(X^L)+X^{(t+1)L}C .
```
The first $`D`$ and the last $`C`$ serve as equal-length end blocks. The middle is $`t`$ copies of $`D`$. Clearing $`1-X^L`$ gives the two blocks $`A=D`$ and $`B=(1-X^L)C-D`$, with gap exponent $`(t+1)L`$. Their gcd has precisely the asserted noncyclotomic part since $`\gcd(A,B)=\gcd(D,(1-X^L)C)`$ up to normalization. At $`\zeta`$, the polynomial $`A`$ has a simple zero, whereas $`B(\zeta)\ne0`$ because $`\zeta^L=-1`$ and $`1+\zeta^N+\zeta^{2N}\ne0`$. This simple zero survives division by the gcd and excludes every rational-power exception, this time in the numerator. The reversal of the reduced right block is nonzero there by complex conjugation, so the asymmetry condition holds as well. The same large-gap theorem proves the forward implication.

Lehmer's actual degree-ten polynomial satisfies this stronger criterion. Read the following two length-31 sign words from constant coefficient to leading coefficient:
```
++++-----------+-----------++++
++++----------------+++-----+++
```
Their monic gcd is $`X^{10}+X^9-X^7-X^6-X^5-X^4-X^3+X+1`$, and the first word is palindromic. Length 31 is the least possible for any Littlewood multiple of this polynomial. Modulo two its factors are the distinct irreducibles $`X^5+X^3+X^2+X+1`$ and $`X^5+X^4+X^3+X^2+1`$. Their roots have order 31 since the multiplicative group of the field of 32 elements has prime order. A length-$`n`$ Littlewood polynomial reduces to $`S_n(X)`$, so 31 divides $`n`$. For these two words one can use a block length of 31 directly. At three central repetitions the construction has length 465 and factors over the integers into Lehmer’s polynomial and a single nonreciprocal irreducible of degree 454. This verifies the criterion for the benchmark polynomial. Its validity for all hypothetical factors arbitrarily close to measure one is open. [Exact gcds and factorization checks](verify_almost_littlewood_host.gp).
