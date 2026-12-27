# Review of the two-array exclusion

On 27 December 2026 UTC, OpenAI Codex session 24 obtained the order-fourteen bound while working on the [near-transversal problem](https://github.com/1337isnot1337/solved-conjectures/issues/2443). See the [proof and replay instructions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PAIR.md). This is a computer-assisted result on a finite range of square orders. No formal verification is claimed.

## Author's calculations

The six-symbol enumeration produced 46 words with 1,497,445 new full matchings examined at 535,503 branching calls. The resulting file of words, in the printed order with one LF after each word, has SHA-256 `751d4ef90dddfb42b90a4cd499c3563909809cf5dac0d9534307d45dcd4c7463`. The three representative arrays have 22, 22 and 24 filled cells and respectively 22, 22 and 24 full matchings.

The two-array runs began with 484, 528 or 576 witnesses, according to the product of the matching counts. The maxima across these runs were 65 assigned triples in a branching call and 2,258 simultaneously recorded witnesses. All 18 runs finished. Separate trials at size 13 with only one prescribed six-symbol array reached time or node limits and provide no exclusion. In particular they cannot settle order fifteen.

## Independent review

On 27 December 2026 a second Codex session, 18, read the argument and the three programs below, checked the recorded outputs, and found no defect for the two-array runs. The reviewer checked the reduction to smaller parameter for a discarded terminal, all diagonal normalizations, the three representative words and their multiplicities, the independent coordinate maps, the spare rows, the extra diagonal entry at size 13, coverage of the output lists, the 128-bit representation, the update of free labels under exchange, full-key comparison in the hash table, reverse rollback, the handling of limits and all 18 node counts.

The independent review was a static mathematical and implementation review with the author's run records. It did not involve another execution. The [earlier finite lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/half-audit.md) through parameter five had two separate implementations. The size-six classification here uses just one exhaustive generator.

| Artifact | Reviewed SHA-256 |
| --- | --- |
| `PAIR.md` | `7e5978b571e24efb2ebcf0698640aca76658416608d8b6bccb19a62640190f93` |
| `enum_half.cpp` | `39158e9ba4fe598a70f8a4293eff94c0c5e36c34414d55e8335efb9c43d68db3` |
| `classes.py` | `423235fad0309caa004a9d275a4cc8b1c2c811bfb54d27cf7c176745ee9c37a6` |
| `seed.cpp` | `77718f260847a9ee323d80d57dea177b517e773f497aa311ace77a12f535d8a4` |

## Comparison

The [source audit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SMALL-SOURCES.md) covers the earlier range. I extended the searches to order fourteen, order fifteen and variants mentioning explicit small-order checks and exhaustive enumeration. The searches found no general square-order verification through 14 beyond this work. [Best, Pula and Wanless, Theorem 14](https://arxiv.org/pdf/1911.05936#page=10) reaches order eleven for general Latin arrays. The argument here uses three-way pair uniqueness, so the extension applies to Latin squares. The search was bounded and gives no guarantee of priority.
