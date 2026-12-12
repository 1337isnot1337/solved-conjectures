# Scope, sources and checks

[Method bounds](README.md) · [Claim and venue screen](https://github.com/1337isnot1337/solved-conjectures/issues/1715#issuecomment-7654548685) · [Checker](check.py)

## Why this barrier matters

[Zhao, recorded by Green on page 11](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11), asks for $`N^{1/3-o(1)}`$ elements of $`[1,N]`$ on which the only collisions of $`x+2y+3z`$ are identical triples and $`(u,u,v)`$ against $`(v,v,u)`$. This is the remaining nonprimitive genus-three example in [Kościuszko's discussion](https://arxiv.org/pdf/2408.10881#page=9). A solution would give an asymptotically optimal one-set encoding of three ordered inputs with the unavoidable weight exchange, in a case where the primitive product argument breaks. It would test Ruzsa's proposed exponent outside the primitive setting.

The existing [binary digit method](../orthogonal/README.md) uses a large first block to align all differences and a square to synchronize exchanges. Its sharpness proof fixes the base-seven block. A natural next test was whether a different block of cost $`k^{2+o(1)}`$ could force alignment, allowing the same square of cost $`k^{1+o(1)}`$. The [proof here](README.md) rules out that strategy and quantifies the list sizes a replacement must allow. The two conditions concern exact integer equality on the first block. A joint code, including the [orthogonal matrix approach](../frobenius.md), need not satisfy either of them.

The problem, prior bounds and adjacent statements are described in the [earlier audit](../audit.md). I revisited the primary sources, both branches (`830dca49c` and `a0dfc5987`), claim history, formal libraries, forward citations and the [listed venues](../../../docs/prior-art-venues.md) on 12 December 2026. The [claim](https://github.com/1337isnot1337/solved-conjectures/issues/1715#issuecomment-7654548685) records sources and search limits. I also searched sums of dilates, restricted sumsets, direct sums, Plünnecke inequalities and entropy doubling. The two-step growth argument is standard [Petridis](https://arxiv.org/abs/1101.3507). The entropy estimate for one set is already in the proof of [Gowers, Green, Manners and Tao, Lemma A.3](https://afst.centre-mersenne.org/item/10.5802/afst.1839.pdf#page=29). I found no earlier solution to the full question in this bounded screen. The point here is the application to decoding differences and the quantitative loss for lists.

## Reproduction and boundary cases

Run `python3 -I -B research/zhao-weighted-sums/three-checks/check.py`. The script enumerates the 9,401 normalized increasing first-label sets of sizes two through six in $`[0,17]`$, using consecutive parameters. Of those, 464 have injective two-input sums. Among those 464, 148 satisfy both exact conditions. The script checks both estimates with lists against the actual number of weighted outputs, and the entropy and fiber inequalities in the injective two-input cases. The entropy comparison uses integer powers. The following examples also check that the two conditions genuinely differ.

- For parameters $`(0,1,2,3,4,5)`$ and $`b=32`$, use labels $`(0,1,b,b+1+3b^3,b^2,b^2+1+2b^3)`$. The parameter condition holds. The three successive pair differences $`1,1+3b^3,1+2b^3`$ give a failure of the value condition.
- For parameters $`(0,1,2,4)`$ use labels $`(0,1,7,8)`$. The value condition holds, whereas the repeated label difference $`1`$ corresponds to two different parameter differences.

These checks test examples and the calculation, including the effects of repeated inputs. The proof is written. Cinna Davis directed the research and Codex developed and checked this argument. No independent review or Lean verification. The unrestricted question remains open here.
