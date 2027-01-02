# Lean formalization of the Sidon subsets of the cubes

**Status: partial.** The main theorem is proved in Lean only under one hypothesis, and that hypothesis is a claim of the written note itself. `PhaseThinningOutcome` asserts that the realization fixed at the end of Section 4 of the [infinite construction](infinite.md) exists. No other route was feasible. Proving the hypothesis needs the probabilistic and Fourier-analytic parts of Sections 1–4 (pairwise independence of the phases on the two-torus, Fejér majorants, second moments, Borel–Cantelli), the uniform cubic-field count of Section 2, and the [two-small-root proposition](two-small-roots.md). That proposition in turn rests on published results of Browning and Heath-Brown and of de la Bretèche and Browning, and on Mertens' theorem modulo three. None of these ingredients is formalized here. The deterministic end of the argument and the elementary and algebraic lemmas of both notes are proved without hypotheses.

The [Lean source](../../lean/Conjectures/Erdos1206SidonCubes.lean) has namespace `Erdos1206SidonCubes`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Main statement

`CubeSidon A` says that `a = c` and `b = d` whenever $`a\le b`$ and $`c\le d`$ lie in $`A`$ with $`a^3+b^3=c^3+d^3`$. Repeated summands are included. `MainStatement` is the theorem of the note. There is an infinite set $`A`$ of positive integers with `CubeSidon A` and constants $`C>0`$ and $`x_0`$ such that, for every real $`x\ge x_0`$,

```math
\frac{C\,x^{8/9}}{(\log x)^{5/3}(\log\log x)^{2/3}}\le \#\{n\in A: x\le n\lt 2x\}.
```

**Lean excerpt**

```lean
theorem main_of_phaseThinningOutcome (h : PhaseThinningOutcome) : MainStatement
```

The hypothesis `PhaseThinningOutcome` asks for a set $`S`$ of positive integers, sizes $`m_j`$, and constants $`\kappa>0`$ and $`j_0`$. For every $`j\ge j_0`$ they must satisfy $`m_j\ge\kappa M_j`$, where

```math
M_j=\frac{2^{8j/9}}{j^{5/3}(\log j)^{2/3}}.
```

Both halves $`[2^j,3\cdot2^{j-1})`$ and $`[3\cdot2^{j-1},2^{j+1})`$ of the block $`B_j`$ must contain at least $`m_j`$ elements of $`S`$. At most $`m_j/2`$ collisions $`a\lt b\le c\lt d`$, $`a^3+d^3=b^3+c^3`$, inside $`S`$ may have $`d\in B_j`$. This count includes repeated middle roots. In the note $`m_j=c_0\eta M_j/2`$, with its own $`M_j=X^{8/9}L_jw_j`$, which is comparable to the $`M_j`$ above.

From this hypothesis the proof deletes the largest root of every collision (`deleteTops`, `deleteTops_cubeSidon`, `card_filter_le_deleteTops`). It then handles an arbitrary real left endpoint through the second half of $`B_j`$ or the first half of $`B_{j+1}`$, and converts $`M_j`$ into the stated bound with $`C=\kappa/72`$ (`M_lower`). Infinitude follows from the eventually positive window counts.

## Proved without hypotheses

From [infinite.md](infinite.md):

- `collision_of_ne` and `cubeSidon_of_no_collision`: after ordering, every nontrivial equality of two sums of two positive cubes is a collision $`a\lt b\le c\lt d`$.
- `sq_top_lt_cube_second` ($`d^2\lt b^3`$), `top_cube_lt` ($`d^3\lt 2c^3`$, so $`d\lt 2c`$) and `log_top_le` (the two largest dyadic indices differ by at most one).
- Section 1, deterministic part: `provisional_collision_close`. Fix any reals $`\alpha,\beta`$. Call $`n`$ provisional when its index $`i(n)=\lfloor\log_2 n\rfloor`$ is at least 81 and $`\{\alpha n^3+\beta\}\in[1/\log(i(n)+1),1/\log i(n))`$. A collision whose four roots are provisional satisfies $`i(b)\le i(a)+2`$ and $`b\lt 8a`$. This uses `phase_eq` (the cubic identity holds for the phases), `phaseEnd_width` (the interval lengths decrease), `phaseEnd_lt_quarter` and the abstract order argument `phase_gap`.
- Section 2: `sum_two_cubes_card_le` proves that $`x^3+y^3=m`$ has at most $`2\tau(m)`$ ordered positive solutions. `diff_two_cubes_card_le` proves that $`x^3-y^3=m`$ with $`x\gt y\ge1`$ has at most $`\tau(m)`$ solutions. `weight_le` proves $`(X/b)^{2/9}\le X^{2/27}`$ when $`1\le X\le d`$, $`b\gt0`$ and $`d^2\lt b^3`$.

From [two-small-roots.md](two-small-roots.md):

- `three_fractions`. For integers $`0\lt a\lt b\le c\lt d`$ with $`a^3+d^3=b^3+c^3`$, reduce each row $`(L,R)=(d-c,b-a)`$, $`(d-b,c-a)`$, $`(d+a,c+b)`$ to $`g_i(u_i,v_i)`$. Put $`r=b+c-a-d`$. Then:
  - $`r\gt0`$ and $`(b-a)(c-a)c\le 3d^2r`$;
  - $`r`$ divides $`3(d-c)(d-b)(b+c)`$ and $`3g_1g_2g_3`$;
  - $`r\,v_1v_2v_3\le 3(b-a)(c-a)(b+c)`$ and $`v_1v_2v_3\le 18d^2`$;
  - the slope bounds $`u_1d^2\le 3v_1b^2`$ and $`(v_i-u_i)d\le 4v_ib`$ hold for $`i=2,3`$.
- `three_fractions_row_small` (with `exists_row_small`). Let $`X,Y\gt0`$, $`d\lt 2X`$, $`\lambda=Y/X`$ and $`C=5`$. Then some row satisfies $`v_i\le V_i`$, where $`V_1=CX^{2/3}\lambda^{-1/3}`$ and $`V_2=V_3=CX^{2/3}\lambda^{1/6}`$.
- `three_rows_conic`: in each row $`0\lt u\lt v`$, $`\gcd(u,v)=1`$ and $`3uM^2-3vN^2=(v^3-u^3)g^2`$. `minors_dvd_nine`: every common divisor of the minors $`9uv`$, $`3u\Delta`$ and $`3v\Delta`$, with $`\Delta=v^3-u^3`$, divides 9. `fibre_common_divisor`: a common divisor of $`M`$, $`N`$ and $`g`$ divides twice each root.
- `top_lt_of_second_le`: $`b\le Y`$ implies $`d\lt Y^{3/2}`$.

From the [landing page](README.md): `collision_1729` checks the collision $`1^3+12^3=9^3+10^3`$.

## Not covered

- The consequences of Section 2 for a fixed root or pair of roots (the $`O(X^{1+\varepsilon})`$ and $`O(X^\varepsilon)`$ counts, which use $`\tau(m)\ll m^\varepsilon`$) are not formalized; only the divisor-count lemmas are.
- The two-small-root proposition is stated as `TwoSmallRootsProposition` but not proved. It says that the number of collisions with $`X\le d\lt 2X`$ and $`b\le Y\le 2X`$ is $`O(Y^{4/3}(\log 2Y)^4)`$. Its consequence without an upper cutoff is not stated either. Its proof needs Corollary 2 of Browning and Heath-Brown, Corollary 1 and (1.5) of de la Bretèche and Browning, and Mertens' theorem for the residue classes modulo three. It also needs the summation of Sections 3 and 4 of that note.
- The uniform bound of Section 2 for equations $`h_1a^3+h_2b^3+h_3c^3=T`$ is not formalized. It uses ideal factorization and units in pure cubic fields.
- The random phase selection, the Fourier majorants of Section 3, and the independent thinning, variance bounds and Borel–Cantelli arguments of Section 4 are not formalized. Together they are exactly the content of `PhaseThinningOutcome`.
- The finite enumeration of [check.py](check.py) is not replayed in Lean. That enumeration covers 225 collisions with second-smallest root at most 144. Most identities and inequalities it tests on each collision are proved in general by `three_fractions`, `three_rows_conic`, `minors_dvd_nine` and `phase_gap`. The exception is its exact value of $`\gcd(M,N,g)`$: only the divisibility proved by `fibre_common_divisor` is formalized.
- The upper-bound reports and Koch's later improvement cited on the landing page are external results and are not formalized.
