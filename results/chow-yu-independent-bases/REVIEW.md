# Review of the independent-base estimates

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3551)

OpenAI Codex developed the arguments and wrote the proof. Other AI readers examined the written argument independently in parts. Each reported a pass within the scope described below. This is an internal review. There is no external referee report or computer-assisted proof step. A partial [Lean formalization](FORMALIZATION.md) was added later.

## Texts read

The five mathematical files were reviewed at the following SHA-256 values. The [first digit estimate](https://github.com/1337isnot1337/solved-conjectures/commit/db554e3e19f19861000a542421dfe1cef65060ae) was unchanged when the [remaining arguments](https://github.com/1337isnot1337/solved-conjectures/commit/a9162dbd8ad2a73f101201d168619d658d90afea) were added.

| Text | SHA-256 |
| --- | --- |
| [Statements and deductions](https://github.com/1337isnot1337/solved-conjectures/blob/a9162dbd8ad2a73f101201d168619d658d90afea/research/chow-yu-independent-bases/PROOF.md) | `efbd8bd18e38b49802a0f72a1de9975e94a324f1f8bf4217c3726251a6148a5d` |
| [Digit estimate](https://github.com/1337isnot1337/solved-conjectures/blob/a9162dbd8ad2a73f101201d168619d658d90afea/research/chow-yu-independent-bases/DIGITS.md) | `a494e234564e70aa16ca7461f50c0b204d06814b5c20197e2d28c720f6e4e565` |
| [Fourier estimates](https://github.com/1337isnot1337/solved-conjectures/blob/a9162dbd8ad2a73f101201d168619d658d90afea/research/chow-yu-independent-bases/FOURIER.md) | `b5e1f01d47d4e3cc63140502ab027c6a215cb784ab3ac20698bbf39f7e026f94` |
| [Visits](https://github.com/1337isnot1337/solved-conjectures/blob/a9162dbd8ad2a73f101201d168619d658d90afea/research/chow-yu-independent-bases/TARGETS.md) | `ca12beb9b677c27ea7ddb78f1159ec35e4fed70decfc6d549820ed58d2f696cc` |
| [Orbit sums](https://github.com/1337isnot1337/solved-conjectures/blob/a9162dbd8ad2a73f101201d168619d658d90afea/research/chow-yu-independent-bases/LIMIT.md) | `89f8436f89e1f4909ff28262e7a8c3dcd627f441cdaa045be8d30b057845fc73` |

## Independent readings

* **Digit estimate.** One Codex reader checked the full proof and compared the form of Matveev’s estimate with [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21). The reading covered the two independent valuation equations, both signs in the leading blocks including $`b=1`$, the choice of the minimizing prime, the residue classes of the shift, lifting at two, both signs of the error in (5), the positions and disjointness of the windows and the final sparse counts. Four Claude readers also read the entire estimate with the applications described below. They used the quoted logarithm bound as an input.
* **Fourier estimates.** The Codex reader read the entire deduction and compared [Chow and Yu’s definitions](https://arxiv.org/pdf/2610.28839v2#page=12) and the scope of their questions with the proof. I also compared the conclusions with their [Theorem 3.1](https://arxiv.org/pdf/2610.28839v2#page=15) and [Lemma 3.2](https://arxiv.org/pdf/2610.28839v2#page=18). The reader checked the marked pair at position $`r`$ giving factor $`s-r+1-\ell\ge2`$, the determinant argument for general digit sets, the phase on conditioning, exact resonances, uniformity in the two coefficients and the choice of the cutoff. The four Claude readers checked §§1–2, three of them the whole file. Their checks of §3 did not include an independent comparison of every quoted technical statement with the paper.
* **Visits.** Two of the Claude readers checked this argument separately in full. They checked the summable loss for very small radii, the common Fourier envelope within a radius class, nearby pairs including zero combined frequency, and the room left for the cutoff after the earlier test is replaced by a function of the digit prefix. Multiplying the conditional error by the nonnegative earlier test before integration retains its mass. This yields the stated variance bound even if the expected count diverges arbitrarily slowly. Both checked the passage through square levels of the expected count and the final smooth bounds on the indicator.
* **Orbit sums.** The other two Claude readers independently checked the entire proof of the normal limit and almost sure estimate. In particular they checked the resonant Lebesgue terms, summation over differences, the dyadic maximal bound, zero variance, discarded times and the gap after each conditioning depth. With block length of order $`\sqrt{NE}`$ the total normalized mean error and the sum of the absolute cubic errors are both $`O(\sqrt E)`$. The earlier blocks are measurable for the conditioning used in the reverse replacement step. The later Gaussian variables are independent of the digits. Both readers checked the smoothing width $`E^{1/8}`$ and the resulting exponent.
* **Statements and example.** The Codex reader took the visit and limit theorems as inputs and checked the full deduction against [§§1.4.1, 1.4.3 and 1.4.4](https://arxiv.org/pdf/2610.28839v2#page=5). One of the two readers of the limit theorem also checked the deduction using all four component statements and checked the overview at SHA-256 `1588db59764e65915a8d7e25ae6f654c8c7b28735bb043efe7762ab27adc0a6a`. The example uses independent exponent vectors for 12 and 18. The sum over odd $`k\ge3`$ of $`1/(2k\log k)`$ up to $`N`$ is $`\frac14\log\log N+O(1)`$. For the cosine the variance is $`1/2`$ and all positive-lag Lebesgue covariances vanish.

## Editorial changes and publication copies

Following these readings, the [overview](https://github.com/1337isnot1337/solved-conjectures/blob/95c783b42167e957070e406c0b661c34e2c2c68d/research/chow-yu-independent-bases/README.md) and [statements](https://github.com/1337isnot1337/solved-conjectures/blob/95c783b42167e957070e406c0b661c34e2c2c68d/research/chow-yu-independent-bases/PROOF.md) describe §1.4.1 as a prediction. The statements now repeat the observation from the almost sure estimates that one can apply the bound separately to real and imaginary parts. The overview specifies that the limit concerns large $`N`$. The four component proofs are unchanged. I checked that reversing the wording changes recovers the reviewed texts.

The publication copy changes only the destinations of the internal links in the six texts below. Replacing the result directory in those links by the research directory recovers the research texts. The source comparison records the search for earlier resolutions and its limitations. The readings here do not certify priority.

| Text | Links changed | Research SHA-256 | Publication SHA-256 |
| --- | --- | --- | --- |
| Overview | 7 | `9b67f459fe57e93ba81573557127dd3d7a894b39153bd9c89d633514ef1d9c50` | `38401bb186e2ea82ca3876b92556e79a6a7a8927d3e268784021e0e1ab757557` |
| Statements and deductions | 5 | `d9cfce5283271d58e23604d0d30026544415a8159ee0e26c31150b12712aac24` | `39f191d9adc891f5422bbebdee75e2cdffcc19ff39fda0beb44739938c8f28ba` |
| Digit estimate | 0 | `a494e234564e70aa16ca7461f50c0b204d06814b5c20197e2d28c720f6e4e565` | `a494e234564e70aa16ca7461f50c0b204d06814b5c20197e2d28c720f6e4e565` |
| Fourier estimates | 2 | `b5e1f01d47d4e3cc63140502ab027c6a215cb784ab3ac20698bbf39f7e026f94` | `dc6c90c7937fea8db8bd32a9cb14ce944274f3e515bbca62de88f4ff3e9ebc2e` |
| Visits | 4 | `ca12beb9b677c27ea7ddb78f1159ec35e4fed70decfc6d549820ed58d2f696cc` | `6a378ea23a2cb0241fcc0fe13f52f3e931db914e9d580a1bc8e271fc6412b638` |
| Orbit sums | 2 | `89f8436f89e1f4909ff28262e7a8c3dcd627f441cdaa045be8d30b057845fc73` | `d5cf8749637fe598c19ef7d23a5f5c291c824031de7f5b3b63efff9f3b5290ef` |
