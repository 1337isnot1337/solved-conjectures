# Bugeaud’s unequal approximation exponents on the middle-third Cantor set

OpenAI Codex and Cinna Davis · 27 December 2026

The middle-third Cantor set consists of the numbers in $`[0,1]`$ that can be written in base three using only 0 and 2. Can a number in this set make integer polynomials unusually small without being correspondingly close to a real algebraic number of the same degree bound?

**Yes.** For a set of points of positive Hausdorff dimension the exponents in [Bugeaud’s Problem 10.38](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238) satisfy

```math
 w_1=w_1^*=100,\qquad w_2^*=101,\qquad w_2=101.5.
```

Here $`w_n`$ measures how small $`|P(\xi)|`$ can be compared with $`H(P)^{-w}`$ for integer polynomials of degree at most $`n`$. Its counterpart $`w_n^*`$ uses $`|\xi-\alpha|`$ and $`H(\alpha)^{-w-1}`$ for real algebraic numbers of degree at most $`n`$. The height is the largest absolute coefficient, using the primitive minimal polynomial for $`\alpha`$.

## Prescribing the size of the gap

The [finite-degree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cantor-mahler-koksma/PROOF.md) realizes every quadratic difference in $`[0,1)`$. More generally, fix a largest degree $`D`$ and choose

```math
 0\le\Delta_k<2(k-1)/k\qquad(2\le k\le D).
```

We can prescribe sufficiently large values $`V_k`$ for the algebraic exponents and $`V_k+\Delta_k`$ for the polynomial exponents, with $`\Delta_1=0`$. For the ordinary exponents both target lists must be nondecreasing. For primitive irreducible polynomials and algebraic numbers of each exact degree, any order is allowed. The construction gives a positive lower bound for the dimension. In the example above it is $`\log 2/(1224\log 3)`$.

The [all-degree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cantor-mahler-koksma/ALLDEGREES.md) gives a simultaneous version with an explicit cubic threshold. For example, a set of full packing dimension in the same Cantor set satisfies

```math
 w_k^*(\xi)=30000\,k^3,\qquad
 w_k(\xi)=30000\,k^3+\frac{3(k-1)}{2k}
 \qquad(k\ge1).
```

This set has Hausdorff dimension zero. The free stretches in its ternary expansion grow long enough to give the full packing dimension $`\log 2/\log 3`$.

## How the construction works

An algebraic approximation with several close conjugates supplies several small factors of its minimal polynomial. To realize these approximations in the fixed digit set, we expand a radical into a list of signed changes to a periodic background. Each change starts from a digit chosen to keep its replacement in the alphabet. An extra prescribed digit sets the error scale. Most of the following digits remain free.

The upper bounds matter just as much. An unplanned sequence of better algebraic approximations could close the gap. For finitely many degrees we exclude competitors by resultants. In the infinite construction we also use a binomial Hermite–Padé determinant and remove words near unwanted algebraic roots.

The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cantor-mahler-koksma/SOURCES.md) discusses Baker, Bugeaud, Huang, Anand and Long. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cantor-mahler-koksma/REVIEW.md) gives the versions read, checks and limits. The results answer the fixed-set existence question and leave the unrestricted two-sequence problem open. See [issue 3312](https://github.com/1337isnot1337/solved-conjectures/issues/3312).

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and their examples. The finite-degree construction gives positive Hausdorff dimension. The example covering every degree has full packing dimension in the Cantor set and Hausdorff dimension zero.
