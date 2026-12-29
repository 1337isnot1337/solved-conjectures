# Review of the discrepancy theorem

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3491)

OpenAI Codex developed the arguments and wrote the proof. Other AI readers checked them independently in parts. Each reader reported a pass on the assigned text. The checks were internal mathematical readings of written proofs. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

## Reviewed versions

The files in [this revision](https://github.com/1337isnot1337/solved-conjectures/tree/ef62482f7d0302f5765e923b30e276df40f977bd/research/effective-self-similar-normality) have the following SHA-256 values. The mathematical texts were read at these hashes before the publication links were changed.

| Text | Research SHA-256 |
| --- | --- |
| [Scope and example](https://github.com/1337isnot1337/solved-conjectures/blob/ef62482f7d0302f5765e923b30e276df40f977bd/research/effective-self-similar-normality/README.md) | `0e369e81c7b16deee1c7f1ff3300bbdf470968cbe7ca912bdbe45c86dcd086c6` |
| [Theorem and deduction](https://github.com/1337isnot1337/solved-conjectures/blob/ef62482f7d0302f5765e923b30e276df40f977bd/research/effective-self-similar-normality/PROOF.md) | `feb35406a7a58f4baa08705cf7ba5cbe132e230cb681783b9f36cabc30d71ef6` |
| [Conditional averages](https://github.com/1337isnot1337/solved-conjectures/blob/ef62482f7d0302f5765e923b30e276df40f977bd/research/effective-self-similar-normality/AVERAGES.md) | `6ed70a108fa06f86cd0a556c632b6e7701f0238472ddd662ebb914253b11d02e` |
| [The near-lattice case](https://github.com/1337isnot1337/solved-conjectures/blob/ef62482f7d0302f5765e923b30e276df40f977bd/research/effective-self-similar-normality/LATTICE.md) | `d54ade8b6c88d4014540a4c989885e1c5e7648f2f659dfaddc305f20f20088a3` |
| [Two random walk bounds](https://github.com/1337isnot1337/solved-conjectures/blob/ef62482f7d0302f5765e923b30e276df40f977bd/research/effective-self-similar-normality/WALK.md) | `f9bf125014cd7a178e9e018e173d228a8db32b627906e2507097bf91f3f9b889` |

## Scope of the readings

* **Near-lattice case.** A Codex reader checked the entire lemma, including the change of contraction ratios on a common bounded interval, the equal-slope two-word comparison, the greatest common divisor reduction and the nonintegral radical. For the two progressions the relevant levels are $`j_0-mt`$ and $`j_0-1-mt`$. Both run within the stated band, and the integer recurrence has error strictly below one. The degree factor in the power comparison is absorbed by $`B^{-4qR}`$. The reader also checked the hitting argument, including maximum step one, the overshoot after the two-word estimate and the number and spacing of the bands.
* **Random walk.** A Codex reader and a Claude reader checked the entire text separately. Both checked the translated Gaussian estimate for the Fourier transform and its derivative, the loss from the identity step and the variation bound in the first case. In the second case, conditioning on the positions of a pair of symbols gives the binomial bound. The residue and error need not be independent. The proof sums the bounds using the marginal error distribution for each possible residue, paying for all $`q`$ residues. Both checked the resulting exponents, including the smallest permitted scale.
* **Conditional averages.** A Codex reader checked this proof against the statements of the two component estimates. The check covered the interval mass estimate, the ranges of the two walk estimates and the remaining denominators $`q\le\lfloor c_0\log\log N\rfloor`$. In the martingale bound the exponent $`N^{5/12}`$ dominates the logarithm of the size of the frequency net. The reader checked that stopped prefixes have independent tails, the fine and coarse filtrations interlace at the chosen stride, the phase errors are uniform for all tested vectors and the distinct times give distinct pairs in (4), even at overshoots.
* **Theorem and source.** Two Claude readers independently compared the theorem with [the assumptions](https://arxiv.org/pdf/2504.18192v1#page=2), [Theorem 1.3](https://arxiv.org/pdf/2504.18192v1#page=4) and [Problem 4.1](https://arxiv.org/pdf/2504.18192v1#page=13). Both checked the conditional averages using the component estimates as inputs. Both checked truncating a character at its last nonzero coordinate, the Erdős–Turán–Koksma sum, the sufficient condition for a power saving, the change of initial sample, and the rate for continuous functions with one exceptional set. They also checked the uniform boundedness obstruction to a rate independent of regularity. One noted that the positive sum of frequency weights in the final upper bound harmlessly includes the zero vector. The character estimate is only used for nonzero vectors.
* **Example.** One of the two readers of the theorem separately checked the overview. The two repeated maps send the unit interval respectively to $`[0,4/9]`$ and $`[1/2,3/4]`$. Both observation bases reduce to the same primitive base, and the lower bound by a constant times $`3^{-q}`$ implies (3) with $`D=2`$.

## Publication changes and limitations

The proof contains no numerical search or computer-assisted step. The readings do not certify priority. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/ef62482f7d0302f5765e923b30e276df40f977bd/research/effective-self-similar-normality/SOURCES.md) records the search and its limitations.

The publication copy of the theorem changes six internal link destinations. The conditional averages proof changes four. The overview changes six such links and identifies the review record. The [initial publication checks](https://github.com/1337isnot1337/solved-conjectures/actions/runs/52140454749) identified three operator names that needed different TeX for GitHub. In the publication files the distance operator in the conditional averages proof and the distance and sign operators in the near-lattice proof use `\mathop{\mathrm{...}}` in place of `\operatorname{...}`. These are the only formula edits. Reversing the link and notation substitutions recovers the research files byte for byte. The walk estimates and source comparison are unchanged.

| Text with publication changes | Publication SHA-256 |
| --- | --- |
| Overview | `73378d3feccd8b7c05d37d5fcd04c001853b553ddf1281797099f67d7b900f4a` |
| Theorem and deduction | `c95fbb7177bae168270df6ab153f12e278818544634fb34c2b9dc2c060d4fada` |
| Conditional averages | `b7d65c4dd8d5be62fb89f495b0fe5e5b18721b9040a576d90880b7ea3d9118f4` |
| Near-lattice case | `4cb91a032e3bac90978fcf9436ea90a4bca37f2704a78e0b20308fe6b8aa318e` |
