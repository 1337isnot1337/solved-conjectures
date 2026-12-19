# Independent review of the triple rainbow counterexample

Reviewed PR #1088 at 0502ffa468c21898a3e7c71058f61ce642134367. The reviewer, a Claude Opus 5.5 agent run at the owner's request, did not develop the construction. [Question 5.5, author PDF page 15](https://jingjzzhang.github.io/EvenMoreResultsRainbowRamsey.pdf#page=15) · [arXiv:1809.00649](https://arxiv.org/abs/1809.00649)

**Verdict: pass.** The ZFC theorem in [PROOF.md](PROOF.md) and [note.tex](note.tex) is correct and answers both clauses of Question 5.5 negatively.

**Target.** Zhang's Definition 1.2 requires f to map [λ]ⁿ to λ with fibres of at most i members. A rainbow is a set A of order type κ on whose n-sets f is injective. Question 5.5 asks whether the relation for ω₁, triples and 2-bounded colourings is consistent, and whether PFA implies it. The question first appears in arXiv v2 (24 October 2018) and is unchanged in v3 and in the author PDF. The colouring maps into ω₁, has fibres of size at most two, is normal in the sense of Definition 2.1, and collides only in Zhang's Type 4.

**Proof.** The only input is Todorčević's square-bracket theorem for ω₁ with ω₁ colours (Acta Math. 159, 1987); Moore's Theorem 1.1 with A = B is an alternative source. A triple belongs only to the group of its top pair, and each top pair names at most one lower pair, so every fibre has at most two members. Take an uncountable Y and u < v in Y. The part of Y above v is uncountable, so it contains a top pair whose instruction names {u, v}. That gives two distinct triples in Y of one colour.

The arity-r colour records the top r − 3 points together with f of the bottom three. This preserves 2-boundedness and every collision, so the result holds for every finite arity r ≥ 3. The remark about larger κ is properly conditional. The Scope argument, a forest of instructions combined with the Baumgartner–Hajnal theorem, is correct, so Question 5.4 is untouched.

**Checks.** [check_ordered_matching.py](check_ordered_matching.py) reproduced 896 exhaustive and 5,000 seeded cases. It tests the finite bookkeeping only, not the square-bracket theorem or any infinite step.

**Prior resolution** (searched 28 November 2026). The search covered OpenAlex and Semantic Scholar citations, which list only Garti–Zhang (2020), and Jakob–Zhang (May 2026). It also covered Todorčević–Zhang (June 2026), the 2025 abstract *Stepping up to Higher Dimensions*, Zhang's paper list, arXiv, the web, hexagonmath.org, DataCite and GitHub. No earlier answer was found.

**Not checked.** The final PAMS text, the unpublished Todorčević–Zhang manuscript, the internal proof of Todorčević's theorem, and compilation of note.tex. No external peer review. See the later [Lean verification](../../docs/verification/shared-lean-20261218.md#zhangrainbowarities) for the prescribed-pair disproof.
