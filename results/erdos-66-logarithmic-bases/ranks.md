# Short lists from random matrices

Fix the [schedule](schedule.md), the denominators and the colors. In this part the digit rotations are fixed independently of the matrices. This adapts the [interval lemma for two-sided bounds](https://github.com/1337isnot1337/solved-conjectures/blob/b761a7693667046d20cca164b7c4ae3227a3a133/research/ruzsa-slow-bases/ranks.md), allowing zero diagonals and points which omit the last pairs. All statements about the random choices can be required for all sufficiently large stages. We prove estimates with failure probabilities summable over the stages.

## 1. A bound on raw matches in every interval

Let $`j/3\le k<j`$, with

```math
 t=j-k\ge z d^{0.65}.
```

Write $`W_1,W_2`$ for the raw moduli at $`k,j`$ respectively, and fix an integer $`n\in[0,4X]`$. A match is an integer $`x\in[0,4X]`$ passing the raw test at stage $`k`$, for which $`n-x`$ passes the raw test at stage $`j`$. We allow negative integers in residue tests here. Put $`b=z d^{0.53}`$.

**Claim.** In every interval of length $`Y`$ the number of matches is at most

```math
 2^{O(z d^{0.49})}\left(1+\frac{2^b Y}{\sqrt{W_1 W_2}}\right).
 \tag{1}
```

The same estimate holds for just the test at $`j`$, with denominator $`\sqrt{W_2}`$.

**Proof.** First take length $`L_0=2^{-b}\sqrt{W_1 W_2}`$. In the one-test version set $`W_1=1`$. Let $`l=\lceil d^{0.49}\rceil`$. A component means one ordinary prime power at one stage. Thus there are at most four components, even when a prime occurs at both stages. Component $`c`$ has modulus $`Q_c=p_c^{2a_c}`$. Neither the rows nor the auxiliary cyclic coordinates are counted as components.

Suppose a set of matches in this interval exceeds $`2^{C z l}`$ in size for a sufficiently large fixed $`C`$. Fix the row or rows by taking a largest class. In a component use the horizontal vector after translation, omitting its possible exceptional coordinate from Part 3 of the schedule. If a linear subspace of dimension less than $`l`$ contains these vectors for at least a fifth of the current set, pass to that part and fix the full residue in this component, again taking a largest class. This divides the size by at most

```math
 5p_c^{l+1},
```

since there are at most $`p_c^{l+1}`$ possibilities for the full horizontal vector, and the rows and matrix determine the vertical coordinates. This argument is for a realized set. We will sum over all possible frozen residues, without assuming they are independent of the matrices.

Remove this component from consideration and repeat until no such concentration remains. There are at most four iterations, and more than $`l+1`$ distinct matches remain. Among them choose $`l`$ whose projected horizontal vectors are linearly independent in **each** unfrozen component. At each step the union of the current spans excludes at most four fifths of the points. If all components were frozen, the modulus bound below already precludes two points.

The frozen residues constrain $`x`$ to at most one residue class modulo their least common multiple $`Q`$ (one for an empty list). For a fixed $`n`$ this also holds when the frozen value refers to $`n-x`$. A prime occurs at most twice, so

```math
 Q\ge\sqrt{\prod_{\text{frozen }c}Q_c}.
```

Since two distinct matches remain we have $`Q\le L_0`$. In particular all components cannot have been frozen since the row factors are polynomial in $`j`$. The number of ordered candidate tuples for fixed residues is at most

```math
 (2L_0/Q)^l
 \le \left(2^{-b}j^{O(1)}\prod_{\text{unfrozen }c}p_c^{a_c}\right)^l.
```

For a fixed tuple with the independence property the probability of passing an unfrozen component is at most $`p_c^{(-a_c+2)l}`$. Condition on any exceptional column entries and disregard its exceptional row. On the remaining submatrix, each row would impose $`l`$ independent conditions if the diagonal entry were random as well. Deleting the diagonal column for that row loses one condition only if the corresponding unit vector lies in the span of the $`l`$ projected inputs. At most $`l`$ unit vectors do. Thus the number of independent conditions on the off-diagonal entries is at least $`(a_c-1)l-l`$. This argument also applies without an exceptional row or column. The independence test on the horizontal vectors involves no random entries. The relevant matrices at the two stages are independent by the time gap, and primes at a stage are independent. We can discard the tests on the frozen components altogether.

Multiplying and summing gives a bound

```math
 2^{O(j)}\, 2^{(-b+O(z))l}.
```

The first factor pays for the choice of earlier stage, target, interval, rows, component subset and all frozen residue values. Integer intervals can be specified by their integer endpoints in $`[0,4X]`$. Since $`bl\ge z d^{1.02}=j d^{0.02}`$, the probabilities are summable. The same proof uses at most two components for the one-test case. Subdivision proves (1). This finishes the proof.

## 2. Distinct untranslated points on very short intervals

Take the rotation vectors from the probability space used for [the carries](rows.md). At stage $`j`$ we can additionally require the following property. Put

```math
 W'_2=R\prod_{p:a_p>0}p^{2(a_p-1)}.
```

In every interval of length $`W'_2 2^{-h}`$, distinct integers have distinct points as defined in [the construction](setup.md), without any need for the raw tests. In particular **omitting the last pair at each prime** is allowed. We have $`\log W'_2=j-h+O(z d^{0.60})`$.

If the rows coincide, equal points give equal residues modulo $`W'_2`$, so the assertion is immediate. For two distinct rows $`i,i'`$, the difference of corresponding retained physical digits, modulo the digit prime, must be $`(i-i')v_{p,b}`$ in digit position $`b`$. For fixed rows these differences are independent uniform residues since $`0<|i-i'|<p`$. To pass from this vector to the difference modulo $`p^{2(a_p-1)}`$, add the corrections for ordinary negative digit differences. Each digit introduces at most two choices. For fixed correction bits, the possible difference is uniform modulo $`W'_2/R`$, by the digit bijections and the Chinese remainder theorem. Thus the failure probability is at most

```math
 R^2\,2^{O(d)}\left(2R\,2^{-h}+\frac{R}{W'_2}\right).
```

This is summable as well. The choice of corrections need not be independent of the digits, since we take the union over all choices.

## 3. Summands from the distant past

After fixing the rotations and matrices, take the live shifts of [the auxiliary coordinate](setup.md) independently as specified there. For $`j-k>10h`$ we can bound the **total** number of matches using any of these earlier stages, even before the final Bernoulli thinning. For $`k\ge j/3`$ use (1) on the interval $`[0,2\cdot2^k]`$. The logarithms of the raw moduli at $`k,j`$ are $`k-h_k+O(z d^{0.60})`$ and $`j-h+O(z d^{0.60})`$. Since $`h_k\le h`$, the term after the one in (1) tends to zero. For **all** smaller indices together, use the single-test bound at $`j`$ on $`[0,2\cdot2^{j/3}]`$. Thus for fixed $`n`$ the union of possible $`x`$ has size at most $`2^{O(z d^{0.49})}`$.

All their partners $`n-x`$ lie in an interval shorter than $`W'_2 2^{-h}`$, so Part 2 gives distinct points at the new stage. For these candidates the new live auxiliary tests are independent, with individual success probability $`O(k_\sigma/\sigma)=2^{-\Omega(z d^{0.60})}`$. We have imposed no auxiliary test in forming the list. A union bound for $`\lceil d^{0.50}\rceil`$ successes and then for all targets costs at most

```math
 2^{O(j)-\Omega(z d^{1.10})}.
```

It follows that eventually at most $`\lceil d^{0.50}\rceil=o(j)`$ distinct earlier summands from this entire range can contribute to a given sum. These stages contribute at most twice this many ordered pairs since their physical intervals are disjoint.
