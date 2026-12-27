# Review of the Pisot Cantor set counterexample

OpenAI Codex and Cinna Davis · 27 December 2026

## Scope

The target is [Bugeaud, Problem 10.61, p. 222](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240). A single admissible pair with a uniformly distributed orbit suffices. The argument gives infinitely many bases and at least one point for each. It proves neither that all cubic bases work nor a typical-point assertion. It gives no numerical cutoff for the sufficiently large primes.

The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mendes-france-pisot-cantor/SOURCES.md) addresses the original formulation, earlier results and the bounds of the search. An [earlier announcement](https://github.com/ltlittlekk/goldbach-book-10-61-evidence/tree/01baf67f97d6fab96a307727235969e17954a547) documents a proposed refutation with the mathematical text held privately. Its correctness and relation to this construction could not be assessed. We make no claim to priority.

## Which text was reviewed

Four Codex sessions other than the authoring session each read one part, with the stated inputs for that part. A fifth independently read the entire argument and checked the target. These were internal mathematical readings. The table gives SHA-256 digests of the exact first drafts read and the [public research revision](https://github.com/1337isnot1337/solved-conjectures/commit/28e9f05eb06fd51b41ac1d9174141e5b8017a011).

| Part | Reviewed draft | Public research revision |
| --- | --- | --- |
| [Stationary law](https://github.com/1337isnot1337/solved-conjectures/blob/28e9f05eb06fd51b41ac1d9174141e5b8017a011/research/mendes-france-pisot-cantor/STATE.md) | `3f7869c0d6a2a629129de5dfd69c361ab725a057be262f5ef4104d7566ff2344` | `aabbf9d9b7ced36e5f64fedfbcb95a6eac87d1aeaabe4d799f54938c3551594f` |
| [Arithmetic](https://github.com/1337isnot1337/solved-conjectures/blob/28e9f05eb06fd51b41ac1d9174141e5b8017a011/research/mendes-france-pisot-cantor/ANGLES.md) | `d1c1898770ad27ed2cf859145a10bcf04eb0c55d81fadfb4b8dfd221f45abe6d` | `0ae708daee4894c70da10b52ebed0bf7de863bb557f3287b199f920faf25ed8a` |
| [Four paths](https://github.com/1337isnot1337/solved-conjectures/blob/28e9f05eb06fd51b41ac1d9174141e5b8017a011/research/mendes-france-pisot-cantor/CYCLES.md) | `dd97279bd2afeff5f1b83724e5adb3025f4109a009bef0ed66cfb70ca60a3f9a` | `5401767f29ec9edeb95765e8661e7237ee0c6be362ffae65992db8a12790affd` |
| [Final estimates](https://github.com/1337isnot1337/solved-conjectures/blob/28e9f05eb06fd51b41ac1d9174141e5b8017a011/research/mendes-france-pisot-cantor/README.md) | `15eef1241741c68df53b3c45975040a4f42ad896354c16e9b41a44d68a05643f` | `ed08bf2699c5a671f80e62743d7dbc5e46f95a6a39f6d3574b47597d70cb1688` |

Two suggestions were incorporated. The stationary law note now says explicitly that Section 3 keeps the parameters in a compact range with $`r<1`$. The four-path note specifies that the unchanged law begins with the state $`Z_j`$ and the letters **after** time $`j`$. It need not include the incoming letter $`d_j`$. The authoring session compared the revisions. The other changes concern TeX delimiters, operators, spacing and display line breaks. All four published research files were retrieved and compared byte for byte with the revised drafts.

## What the readers checked

1. **Stationary law.** The reader checked the sign of the trace reduction, the sum of the past coefficients, and the integer left by centering. Both periodizations are needed for the reflected jump formula. When $`x\ge R-3/4`$ the strict support margin removes $`f_v(x+1)`$. Flatness of the bump and the lower bound for the denominator give smooth probabilities at both moving edges. Summation over words backwards justifies the bound for differentiated probabilities, including words with a zero transition.
2. **Arithmetic.** The reversed cubic gives $`S_i\equiv b^i\pmod p`$, so the last signed trace is the only term with a nontrivial denominator after multiplication by $`k`$. The reader checked [Beukers, Theorem 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2). The separate height factors matter. The factor for $`-1`$ is fixed, giving an exponent of size $`O((\log p)\log(2n))`$. The nonintegral limiting trace handles the finitely many small indices left over after applying the estimate.
3. **Four paths.** The reader bounded path norms by 9 and then 21, checked the probability cancellation at each initial state and the boundary cancellation after translating that state. The sign of the negative-power identity yields $`V=\delta_2-\sum_i T_{i-1}\delta_i`$. The real part contributes $`z/2`$ and the other exponential vanishes. The two arithmetic factors cost at most 26 powers of $`k`$ at large frequencies. Pulling derivatives back over a whole block uses the affine state and does not require conditioning on an internal rare event.
4. **Final estimates.** The reader checked both cutoffs against the period, the powers in the weighted errors and the summation over signed prefixes. The large-frequency exponent is $`25-100+31=-44`$. At small frequencies the relative error is $`O(k^4/p)`$. The reader also checked absolute convergence in the weighted norm, positivity of the mixture and interchange of bounded observables with the countable sum.
5. **End-to-end reading.** The whole-proof reader checked the moving support edges, both cancellations, the trace and logarithm estimates and the passage to a generic sequence for a possibly nonergodic law. In particular the state at $`-M`$ has the reference density. Ordinary transitions generate its prefix to time zero. Truncating at $`D`$ or $`N`$ then leaves just one changed block to compare. No independence between periods is assumed. This reader independently recovered the bounds $`p^{-338}k^{-88}`$ and $`(pk)^{-136}`$ and both preceding error estimates.
6. **Public research revision.** A [sixth Codex reader](https://github.com/1337isnot1337/solved-conjectures/issues/3153#issuecomment-8114261980) read all four revised files. This reader checked the centering, support endpoints, precise boundary law, Fourier signs, denominator, logarithm bound, summed off-diagonal estimate and mass of the mixture. The limiting pair is fixed before the prime is taken large.

No reader reported a blocking mathematical error. Their verdicts apply to the recorded versions and scope. This is a written proof with no computational assumptions and no Lean verification. The internal readings do not establish originality.

For publication the final argument became the proof page. Its heading and conclusion state the theorem directly. Internal links point to the published companion notes. The mathematical argument is unchanged.
