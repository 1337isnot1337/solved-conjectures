# Counting conflicts and short differences

We finish the primary construction lemma of [the proof](proof.md), using the random variables and storage of [the field tests](codes.md). The prime $`p`$ stays fixed. All estimates hold for sufficiently large levels. We count ordered pairs of different rows with a choice of sign at each endpoint. Allowing both orientations costs only a constant.

## 1. The probability furnished by a test

For different labels $`n,m`$ at level $`k`$ write $`d=t(n)-t(m)`$ for the **unsigned** input difference, before choosing the endpoint signs. The high data do not depend on the signs. For test $`A`$ call a pair exceptional if $`U^{[r_A]}d=0`$. Define the corresponding exception for $`B`$ with $`V^{[r_B]}`$. For a fixed pair these events have probabilities $`p^{-r_A}`$ and $`p^{-r_B}`$ and are independent. At a good level they cannot both hold.

Fix the global ordinary rows. Suppose the test at level $`k`$ is to have a specified difference of its two field values. The target may be fixed or, for a shared test, it may be the difference on two labels of a smaller level $`l`$ in the same lifetime. In the second case we may expose the images of the older tag. In both cases expose the isomorphism on the ordinary input subspace. Conditional on these images, the image of the level-$`k`$ tag is uniform outside the span already specified, since this tag is linearly independent of those inputs. In a field of size $`p^m`$ at least $`p^m-p^{m-1}`$ choices remain.

For test $`A`$, with ordinary field images $`u,v`$ and tag image $`z`$, the difference is

```math
(u+z)^2-(v+z)^2=u^2-v^2+2(u-v)z.
```

Outside the exception, this gives probability at most $`2p^{-m}`$ for any one target. The same holds for $`B`$. For $`C`$, at least one of the two ordinary input differences is nonzero at a good level. If the $`U`$ difference is nonzero, expose also the entire $`U`$ isomorphism. The output difference is affine in the $`V`$ tag image with coefficient the $`U`$ difference. Interchange the roles if needed. Thus $`C`$ always supplies the bound $`2p^{-m}`$ at a good level.

Conditional on the ordinary rows, these bounds multiply across tests because their isomorphisms are independent. For fixed labels chosen independently of the ordinary rows we may then average the two exception factors. For example for $`A`$ the bound becomes

```math
2p^{-m}+p^{-r_A}\le 3p^{-m+h_A},
```

where $`h_A=O(\log k)`$ is its tag length. The two exception events are independent before the good-level restriction. Formally we multiply the conditional bound by the indicator of goodness, then drop the indicator when averaging the nonnegative upper bound. We never condition the distribution of the ordinary rows on all levels being good.

## 2. The cost of matching the high digits

Suppose two endpoint differences, one at level $`k`$ and the other at level $`l\lt k`$, agree. First their differences below position $`b(k)`$ must agree modulo $`p^{b(k)}`$. In fact the two lower contributions are then equal as integers. The four low parts have total absolute value below $`4p^k`$ and the other lower digits contribute in absolute value at most $`(4p/8)p^{b(k)}/(p-1)`$. Thus all the remaining differences match digit by digit.

For each shared test the two fields have exactly the same positions and we apply Section 1 to equality of the two field differences. For each unshared test, expose the older data specifying the target digits. Those data may give an impossible match. Otherwise they prescribe a single field difference, because the quotient and packed remainder differences determine all the coordinate differences. A shared test has the same positions in both levels and cannot also occupy positions of a different new test or of a new free digit. Consequently the older shared outputs need not be exposed when fixing the other targets.

Each free digit of the newer pair supplies a further factor at most $`17/p`$ after exposing the older digit. This follows by conditioning on one of the two independent new digits. In particular we can use all these probabilities after testing the lower contributions, provided the older digits exposed there have not used any of the new random variables being counted.

Here are explicit bounds for the total savings in the exponent. Let $`f`$ be the number of free high positions at level $`k`$, and let $`m_A,m_B,m_C`$ be the three field dimensions. By the storage lengths and the reserved positions,

```math
f+m_A+m_B+m_C
 \ge H(k)-b(k)-0.0061 k
 \ge 1.9837 k.
```

The losses here include all identifier slots even when they happen to be empty. In taking products of the preceding probability bounds, factors $`17^{3k}`$, $`2^{10k}`$ and $`p^{O(\log k)}`$ together cost less than $`p^{0.0001 k}`$ eventually, by the choice of $`p`$. We will round the saving down to $`1.983 k`$, including the elementary multiplicities in the label counts below. If the ordinary rows have been fixed and test $`A`$ is exceptional, the conditional saving is reduced by $`m_A`$. The same applies to $`B`$.

## 3. Distant coincidences

Let $`Z_{kl}`$ count coincidences of cross differences at levels $`k,l`$, set to zero when $`k`$ is not good. We need only consider $`k-l\gt0.0095k`$ by the exact separation argument.

### Moderately separated levels

Suppose $`k-l\le0.035k`$. Below $`b(k)`$ the older row contains only its low part, reserved positions and independent free digits. Indeed $`1.05l\ge1.05(0.965)k\gt1.01k`$. Expose those older lower digits for all labels. They are independent of the ordinary rows, field maps and upper free digits.

After fixing signs, two old labels and one new label, the lower congruence allows at most $`2^k`$ choices of the remaining new label. Its parity vector fixes $`e(n)`$ and hence $`n`$ modulo $`p^{b(k)}`$ by the formula for $`2L_n^\pm`$. Its range is shorter than that modulus. This gives at most $`16\cdot 2^k p^{k+2l}`$ candidate quadruples. They are fixed independently of the ordinary rows, so we use the averaged bounds of Sections 1 and 2, including for any shared tests. This gives

```math
\mathbb E Z_{kl}\le p^{k+2l-1.983k}
 \le p^{0.998k}.
```

The second inequality uses $`l\le0.9905k`$.

### Widely separated levels

Suppose $`k-l\gt0.035k`$. No test is shared since the ratio during a lifetime is less than $`1.031`$. Expose all the ordinary rows and all the older data. If $`k`$ is good the new field isomorphisms and free digits still have their original distributions. Nonexceptional pairs are bounded as before by $`p^{k+2l-1.983k}`$. We count the exceptions by rank in place of averaging over the ordinary rows, because the older data can now depend on these rows.

For an exception of $`A`$, the possible integer digit vectors $`d`$ number at most $`2^k p^{k-r_A}`$. Indeed the kernel has size $`p^{k-r_A}`$ and a digit difference in $`[-(p-1),p-1]`$ has at most two lifts of a given residue.

- If the two new signs are opposite, the older pair and the two new parity vectors determine $`n+m`$ modulo $`p^{b(k)}`$, hence exactly. The digit difference determines $`n-m`$. There are at most $`2^{3k}p^{2l+k-r_A}`$ quadruples per sign choice.
- If the two new signs agree, first specify the digit difference, one new label, and one old label. The second new label is fixed. Modulo $`p^l`$ only the low parts contribute. The second old label is thus fixed by its parity vector, giving at most $`2^{k+l}p^{2k+l-r_A}`$ quadruples per sign choice.

The latter estimate permits a loss of $`k-l`$ in the exponent. The reduction by $`r_A`$ in both cases pays for the missing field saving $`m_A`$ up to the tag length. The same argument covers $`B`$, and simultaneous exceptions are impossible. With the rounding allowance of Section 2 we obtain

```math
\mathbb E Z_{kl}\le p^{2k+l-1.983k}\le p^{0.982k}.
```

### Discarding rows

On summing over the earlier levels, Markov's inequality and the first Borel–Cantelli lemma show that eventually the number of distant coincidences charged to level $`k`$ is at most $`p^{0.999k}`$ almost surely. Here $`\sum_k k p^{-0.001k}`$ converges. Discard both newer rows of every such coincidence. No earlier rows need to be removed because of a later level. Together with the initial omissions the cost is at most

```math
p^{0.99951k}+2p^{0.999k}\le p^{0.99975k}
```

eventually. This proves the first two parts of the primary lemma on a sufficiently late tail of good levels.

## 4. A local count before discarding

Fix a large $`l`$. We count all primary cross differences below $`p^{cl+3}`$ on good levels, including the rows that might be discarded. There are $`O(p^{2l})`$ from levels $`k\le l`$. A contribution from $`k\gt l`$ requires $`b(k)\le cl+5`$, by the lower bound $`p^{b(k)}-2p^k`$ on cross differences.

In such a contribution the two high parts must have identical digits at every position at or above $`R=\lceil cl\rceil+7`$. Indeed $`b(k)\le R-2`$, the low parts have total magnitude below $`2p^k`$, and the lower digital tail has magnitude below $`p^R/3`$. A nonzero multiple of $`p^R`$ cannot be cancelled to within $`p^{cl+3}`$.

If $`k-l\le0.035k`$, then $`R\gt2.89k`$. Every compared position is free except for the reserved positions. The expected count from this level is at most

```math
p^{2k-c(k-l)+0.000005k}.
```

Indeed the number of positions from $`R`$ through $`H(k)-1`$ is at least $`c(k-l)-9`$, and the reserved positions, digit probabilities and constant factors fit the displayed allowance.

For $`k-l\gt0.035k`$ a field test may be compared only in part. If $`j`$ of its first $`m`$ positions are at or above $`R`$, equality of those quotients allows at most $`31^j p^{m-j}`$ field differences. In a matched coordinate the representative difference is between $`-15`$ and $`15`$. Apply the Section 1 bound to each possible difference and take the union bound. The labels here are fixed independently of the ordinary rows. Thus the same averaging over the two possible exceptions applies, giving a saving of $`j`$ up to the small factors $`31^j`$, constant factors and tag lengths. Multiplying over the tests and the free positions, and allowing for all extra digits as in Section 2, the expected count is at most

```math
p^{2k-c(k-l)+0.007k}.
```

This estimate uses $`R\gt b(k)`$, so that all the compared positions belong to the high range.

Since $`2k-c(k-l)=2l-(c-2)(k-l)`$, the second estimate is below $`p^{2l-0.02k}`$. The first is at most $`p^{2l+0.000006l}`$. There are only $`O(l)`$ possible levels. Markov and Borel–Cantelli now give at most $`p^{2.00005l}`$ such differences for every sufficiently large $`l`$, almost surely.

Choose a single realization on which these conclusions, the earlier discard bounds and eventual goodness all hold. Start sufficiently late, discard as specified, and retain the remaining primary rows. This proves the primary lemma, completing [the construction](proof.md).
