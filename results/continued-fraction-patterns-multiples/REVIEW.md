# Review of recurrent continued fraction patterns in multiples

OpenAI Codex and Cinna Davis · 27 December 2026

## Statement and dependencies

The [proof under review](https://github.com/1337isnot1337/solved-conjectures/blob/aa85c6c83ebe15757ea941c85cfe7dab9911ff3c/research/continued-fraction-patterns-multiples/README.md) gives a single positive multiplier, divisible by any preassigned positive integer, at which an entire given word occurs infinitely often. The bad approximation bound may deteriorate from one multiplier to the next. It is needed for each fixed multiplier separately. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/continued-fraction-patterns-multiples/SOURCES.md) explains how this settles both numbered formulations of the same question.

The main published input is [Einsiedler, Fishman and Shapira, Theorem 1.11](https://arxiv.org/pdf/0908.2350#page=5). The proof uses standard elementary facts about continued fractions, residues, rank-two lattices and compactness. It uses no numerical search, software computation or unproved conjecture.

## Versions and correction

The first manuscript had SHA-256 `ed241fa980a5eb8a18c5bc42021139a73724b206a7b612b31902f094453b50fd`. Its real transformation in (6) included an extra factor $`\sqrt{AB}`$. Two independent Codex readers of the full proof and a Gemini reader checking the congruence argument identified the error. Here is the direct check, with the notation of Section 2.

For large $`i`$, the integer matrix $`L_i`$ maps the lattice (5) bijectively to $`D\mathbb Z^2`$. Consequently $`|\det R|=AB`$. Writing $`L'_i=D^{-1}L_i R`$, we have $`L'_i\in\mathrm{GL}_2(\mathbb Z)`$ and

```math
 a_{t_i} U(-A\beta/B)L'_i
 = D^{-1}a_{t_i} U(-\beta)L_i R
 \longrightarrow D^{-1} g R.
```

The determinant already has absolute value one. The revision removed all three occurrences of the extra factor in Sections 2 and 6 and explained the cancellation.

The [research revision](https://github.com/1337isnot1337/solved-conjectures/blob/aa85c6c83ebe15757ea941c85cfe7dab9911ff3c/research/continued-fraction-patterns-multiples/README.md) has SHA-256 `9597a176001b28b316beb70efa360591824f61664859ee5c2674cb455b47a0ed`. All three readers checked the revised argument against the first text and found their objection resolved. The two full readings also checked the statement and the large-digit input against the paper. The targeted reading covered Sections 2–4 and 6 and their uses of Sections 1 and 5. These are independent internal readings of a written proof. They establish neither priority nor formal verification.

## Checks on the corrected proof

1. **Which variable tends to infinity.** At a fixed multiplier, the two denominators in the forbidden open set are positive, ordered and unbounded as the diagonal times increase. The two finite expansions of the terminal rational handle the two determinant signs. Its next complete quotient lies in the prescribed interval. Thus a visit in the limiting set would give occurrences arbitrarily far out in the expansion of that same multiple.

2. **Two limits.** Applying the large-digit theorem to $`j!\alpha`$ gives, for each $`j`$, a fixed multiplier divisible by $`j!`$ and infinitely many good convergents. The signed first column has top coordinate exactly one and bottom coordinate of magnitude below $`1/j`$. Reducing the second column modulo the first keeps the matrices bounded. The first limit preserves nonzero coordinates of each integral vector by bad approximation. Only in the second limit can a horizontal vector appear.

3. **Division on the circle.** Multiplication by $`m`$ maps the intersection of the closed factorial tails onto itself. The missing interval bounds the denominators of all its rational points and excludes irrational points. Multiplication by a common denominator therefore forces the intersection to be $`\{0\}`$. Small representatives along multiples of one integer lift division by two to exact equality. Iterating this equality turns every other division into an equality in the reals.

4. **Residue choices.** One fixed choice of a row at every prime gives compatible residues by the Chinese remainder theorem. Two choices differing at one prime have the same ordinary integer lift, because it is fixed in another prime completion. Invertibility then rules out two unit entries in the first column. Dividing the other row by the largest possible power of its prime, with the corresponding change of basis, would create two units unless that entry is zero.

5. **The last magnification.** Interchanging the axes conjugates the real basis and acts on the right of the congruence matrix. It keeps $`A,B`$ in their original roles. Thus the operation at two still multiplies the original multiplier by $`2^{k_j}`$, with no divisibility requirement on it. For each $`j`$ the exponent is chosen on an individual pair, after the first limit. The real bound forces the new limit to be $`U(0)`$. The valuation threshold must then have been reached, leaving two units in the first column at two, which is impossible.

## Extension and sharpness

Two Codex readers independently checked the complete [uniform extension](https://github.com/1337isnot1337/solved-conjectures/blob/e221334df641b16d6a44b8ea32695713a56a6d82/research/continued-fraction-patterns-multiples/UNIFORM.md), SHA-256 `ce37338d742620a1dfb6b998551ea3c4dcd2ef83619b5b915b5e2026fa158856`, against the reviewed recurrence proof. Both also checked [Einsiedler, Fishman and Shapira, Corollary 5.2, p. 16](https://people.math.ethz.ch/~einsiedl/EFS6.pdf#page=16). Neither reported a gap. A Gemini reader independently checked the window proof against the revised recurrence argument and the corollary of Einsiedler, Fishman and Shapira, also finding no gap.

For each fixed multiplier the bound $`c/n`$ gives compactness in the first limit. A visit to the excluded open set forces the ratio of the relevant denominator to the center scale to converge to a positive finite number. For a fixed finite averaging rectangle one common index suffices. After right multiplication by the inverse rational diagonal, the finite factors are trivial and the real unipotent parameter has the required multiplier. Bounded real bases and compact finite factors give one compact set upstairs. Boundary estimates for the rectangular averages are unaffected by coincidences among orbit points. The new shifts and powers of two are chosen on individual limiting pairs. The disjoint denominator intervals give distinct starting positions, bounded in index by a constant times the number of intervals.

Two Codex readers checked the entire [lower-frequency example](https://github.com/1337isnot1337/solved-conjectures/blob/486e9a8295b8422acccf669e817245bd2c177f4d/research/continued-fraction-patterns-multiples/SHARPNESS.md), SHA-256 `d059db9960e7398ca6474f8310eaf1fc71ffa844459b145a79b240551c07d1ea`. One also read the positive result and one concentrated on this example. They checked the ratio of a gap to each adjacent child, the distortion bound four, hull lengths between one and sixteen, interlacing after replacement and the descent in both Cantor sets. They also checked integral conjugation after repeating a prefix, the two negation cases and the preservation of every earlier digit condition inside each nested cylinder. Neither reported a gap.

## Perfect powers

Two Codex readers independently checked the [perfect-power extension](https://github.com/1337isnot1337/solved-conjectures/blob/65eec4f0e626c42ecc3046623ba0a2808dd34a13/research/continued-fraction-patterns-multiples/POWERS.md), SHA-256 `3aed066dc01adbaa292a31d653d025f59329c8682988dfdee9533ef52130c5a4`. Neither reported a gap. It uses [Einsiedler and Lindenstrauss, Theorem 1.8](https://arxiv.org/pdf/2307.04163#page=6) and the density modulo one of an irrational multiplied by all perfect powers of a given positive exponent on the circle, recorded for instance by [Furstenberg](https://mathweb.ucsd.edu/~asalehig/F_Disjointness.pdf#page=48).

At each fixed $`j`$ the multiplier is constant on a subsequence. The two bounds in the approximation theorem keep the chosen lattice vector bounded while making its coordinate product small. The choice of a modulus exponent strictly above the valuation of a nonzero local entry produces a nonintegral rational slope at a second prime. In the last amplification it suffices for the lower left entry to be nonzero modulo $`2^k`$. The proof needs no assertion that this entry is a unit.

## Scope

The positive upper frequency and zero lower frequency refer to digit positions in an expansion. There is no conclusion here about the density of the multipliers, powers of one prescribed prime, or escape of mass in [Question 5.6](https://people.math.ethz.ch/~einsiedl/EFS6.pdf#page=17).

For publication the proof is labeled as a theorem. The internal source link leads to the published version. Two lines in the displayed minimum in the perfect-power proof are joined to preserve the intended TeX spacing on GitHub. The argument is unchanged.
