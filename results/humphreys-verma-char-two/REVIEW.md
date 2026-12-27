# Review of the characteristic-two lifting argument

An independent OpenAI Codex session reviewed the written proof on 27 December 2026 at 01:03 UTC. It reported no blocking gap for the claim covering $\mathrm{Spin}_7$ and $\mathrm{Sp}_6$ in characteristic two. The SHA-256 digest of the draft reviewed was `6c5900e3501f1167362db446a1a48c6e7c86b00d4d2f338bf075eef708a9edab`. Only the status paragraph and the Markdown delimiters and line breaks for mathematical expressions changed after review.

The reviewer checked the factorization of Frobenius, the orders of the two kernels and the tensor argument for projective covers. On the symplectic side the review included the identification with a quotient of the first kernel of $\mathrm{SL}_4$, the highest weight in the kernel of exterior multiplication, the baby Verma counts and the exclusion of Steinberg from the tensor square of the 14-dimensional module. The weighted dimensions give the order of the distribution algebra.

```math
2304+6\cdot768+14\cdot384+64\cdot64=16384 .
```

The reviewer independently derived the projection formula on the primitive tensor space and the vanishing of the bracket composed with its transpose. They checked the nonzero pairing on the socle, cancellation in the Gram pairing and splitting of the two short exact sequences over the kernel.

The review used the cited facts on highest weights, height-one group schemes and finite Hopf algebras. It did not include execution of the optional script or an assessment of priority. The general lifting conjecture remains open. See <https://github.com/1337isnot1337/solved-conjectures/issues/3038>.

## Short-root kernel of type F₄

The same independent reader checked the separate quotients in the draft of 27 December 2026 at 01:37 UTC. The reviewed SHA-256 digests were `8a12ef7b7c3b53215689c20fdffcce276e0a58a7bdfd14d7a071db3c09e017a3` for the proof and `fd289e8ae899a4d901f1fa74cbf7a2a20b474febc80c444856ff6c0c6f5d258e` for the accompanying script.

The reader checked the central quotient, the list of restricted weights, the multiplicities and the Weyl character calculation for the tensor square of $X$. The review covered the highest and lowest weight line test, its inverse using the two ordered products of root vectors, the formula for restriction to each socle, the same-type pairings, the rational complements and the two separate quotients. Inspection of the script covered the dual pairs in the exterior quotient, the projection, both products of root vectors, the socle operators and the two toral entries.

No blocking error was found in this scope, subject to the cited results, the weight tables and the stated finite calculations. The reader did not execute the script, independently audit the source tables, assess priority or check a combined quotient.

After review the type $F_4$ draft changed only in inline formula delimiters and display line breaks.

## Vector central character of type D₄

At 01:55 UTC on 27 December 2026 the same reader reviewed the vector-sector proof with SHA-256 digest `76cdaf98d0dc4d4d41f6d19b7d35b4a7232e79807fb2eca945e82293b5fe8d7d` and inspected the script with digest `95e4fd81fce9ee6d34babbae589067569b1b1cae60f66834c35950c4e110f49a`.

The reader checked the exclusion of other Steinberg weights, the socle coefficients, the two alternating operators and the cancellation over different slots in the third exterior power. They checked why the correction from the two extra diagonal bivectors occurs twice per slot, how the inverse determinant tensor acts, and why the contractions vanish on exterior multiplication. They verified the projective dimensions in units of 4096 and the counts from triality and the two special kernels.

The reader found no blocking error subject to the representation tables, identifications of kernels and standard representation theory used in the draft. The review did not assess priority, execute the script or verify any formalization. Only math formatting changed after review.

## Completing the exceptional case

The same reader reviewed the proof for all sixteen covers in type $F_4$ on 27 December 2026. The proof digest was `3ac5c7273dffd190add9cec636af501b679ef9504a0dcc77b70ef13f34870e7e` and the checker digest was `fe50a6f8c68da2935d16877d4abd5c41d465ff4d3eec2413514d84bdf1df03b2`. Only the status line in the proof changed after review.

The review covered cancellation of the odd divided powers, generation by simple root groups in characteristic two, descent to the exterior quotient and the distinction between opposition and the dual basis on the toral space. The reader checked the order of the subset indices, the bottom socle calculation, the mixed tests modulo pairings through Steinberg, generation by a lowest and a highest parameter, and both splittings in the orthogonal quotient. No blocking issue was found, assuming the representation inputs in the preceding proof. This was a static reading of the proof and script. The author ran the computations separately.

The subsequent transfer to $\mathrm{Sp}_8$ was read separately on 27 December. The review used the digest `3debe0cefb1166e272351bf0a0afe0ef5e8c9187c0e1c280d38c750fffa83984`. It covered the use of field points for stable subspaces, the agreement of the actual group scheme actions on the Lie quotient, the central characters under descent and the resulting counts of projective covers.

## Reproduction of the exceptional calculation

The standalone checker passed on 27 December with the source hash above and SHA-256 output digest `7797b81898d78107cefbe5c3271577e6ba30c9b15e870370f8a518516905df2f`. It found 32278 nonzero Gram entries. The four mixed tensors had respectively zero, four, zero and zero nonzero entries before reduction. All four were in the required spans. The four remaining pairings vanished before reduction. A second implementation during the search used a change of basis between the ordered products of raising and lowering operators in place of the Gram matrix. It produced the same vanishing tests.

## The remaining vector cover

On 27 December the first reader checked the final rank-four construction with proof digest `3d0788eb3d83ca41af0415dea6bcfeeccca12cb094f7479ad5f8f03d42459c6f` and script digest `0d49d4cb33e84ed63de8d9fffc14228cc27c50ee128dcc7c7c321244b0a50a80`. The reader checked the two kinds of simple-root strings, the two spin orbits giving 32 additional copies in the socle, and the separation of weight zero from the spin parameters. The static review included the contraction over the common target, opposition on the left input, the lowest times highest test and cancellation leaving 240 copies of the Steinberg dimension. The reader agreed with the corollary on simple factors and iteration to all Frobenius kernels after checking the scope of the cited results in type $A$ and rank two. No blocking gap was found, assuming the outputs of the calculations and the earlier group-theoretic inputs. The reader did not rerun the scripts.

An independent reader also checked the final step in the consolidated proof at digest `7533cefc37f362b1074666391a4e984a163a363de49eac33b2245bf44551edfa`. Given the individual cases, the reader agreed with the simple-type list, induction over the Frobenius kernels and the argument for direct products.

## Reproduction of the four added summands

The final checker passed with assertions enabled on 27 December 2026. Its SHA-256 was `0d49d4cb33e84ed63de8d9fffc14228cc27c50ee128dcc7c7c321244b0a50a80` and the output digest was `b3e5394e13b50901c17063ff55859b006b4d071648b9fa1417ce902a9f75e2e0`. The two sets of maps both had ranks 1, 2 and 4 on the three tested spaces and nonzero spin parameter. All three pairings involving spin vanished. The remaining pairing had 171 entries. The four corrections had 145, 133, 172 and 147 entries. Their sum over the field of two elements cancelled the pairing entry by entry. Only the heading in the vector-cover argument changed after the review.

The earlier checks passed in the same characteristic, with these SHA-256 output digests.

* Rank three gave projection rank 64, map rank 384 and zero Gram matrix. The digest was `163ddb9c5c0321ae315cd3c17cf7b0e0249973de285826b4c451e7a99342889f`.
* The two separate families for the short-root kernel gave socle ranks 1 and 3, 1 respectively, with zero Gram pairings within each family. The digest was `290ed404ec52b72d4705875b043e38e004952b0d97928cd4aaecbcb334eb766d`.
* The vector sector gave both alternating identities, both vanishing bracket contractions and the required endpoint ranks. The digest was `bd46e738294ad6fc08c78b852407ff5e809c7f3c3fdf8ac60754cf1d5ca8f494`.

See also the [separate source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/humphreys-verma-char-two/application-review.md) for the two deductions about tilting modules.

## Source and scope

The [modern statement](https://arxiv.org/pdf/2609.13483#page=6) is Conjecture 4.1.1 of Bendel, Nakano, Pillen and Sobaje. It asks for a rational module restricting to each projective cover. Their discussion distinguishes this assertion from the stronger claim in the [1973 announcement](https://doi.org/10.1090/S0002-9904-1973-13220-3). The present work gives the asserted lifts when $p=2$ and each simple factor has rank at most four. Larger ranks and other characteristics remain outside this result. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3038) is for the full problem.

The [known tilting counterexamples](https://arxiv.org/pdf/2107.11615#page=13) include the trivial covers for $B_3,D_4$ at this prime. The [uniform bound](https://arxiv.org/abs/2209.04675) uses $p\ge 2h-4$ for Coxeter number $h$. Parshall and Scott obtained [lifts of multiples](https://arxiv.org/abs/1003.3897) and [graded lifts](https://arxiv.org/abs/1212.0021). Sobaje studied the [obstruction to a single lift](https://arxiv.org/abs/1506.06115). Donkin and Geranios [completed rank two](https://arxiv.org/abs/2606.23954) using a subquotient in the last case. The present construction uses two mutually orthogonal maps and, for one cover, extra projective summands. Its six first-kernel cases combine with published results in ranks one and two and in type $A$. The combination and the iteration to higher kernels are corollaries.

### Prior-resolution search

The initial search on 27 December 2026 started at [ProofAtlas rank 497](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-humphreys-verma-conjecture-on-lifting-projective-indecomposable-g-1-modules). Terms included Humphreys–Verma, lifting projective indecomposables, Frobenius kernels, Donkin tilting, the group names and source identifiers. Searches of both repository branches, issue and pull request history, available forward citations, DataCite, OpenAlex, Semantic Scholar and the authors' pages found no resolution of the six first-kernel cases as a group. The screening also checked the Omega problem records, Hexagon, Palomar, Principia Math, Mathlib, Formalpedia and available proof registries. The [Open Math Agents statement for the same paper](https://github.com/lefttosolve2/open-math-agents/blob/1f7396065144b85423a68e19d70aba3a2991d3a5/statements/arxiv-2609.13483.lean) covers the coefficient identity in §5.2. That statement differs from Conjecture 4.1.1. The 1973 publisher text, some citation lists and Conjectures.io were unavailable. This bounded search cannot establish priority.

The proofs use the weight tables of [Dowd and Sin](https://people.clas.ufl.edu/sin/files/representations-of-algebraic-groups-in-characteristic-2.pdf#page=78) and [Lübeck](https://www.math.rwth-aachen.de/~Frank.Luebeck/chev/WMSmall/F4-mod2.html), the special kernels described by [Maccan](https://matildemaccan.github.io/Manuscript.pdf#page=41) and [Radu](https://arxiv.org/pdf/2108.06291#page=6), and the standard representation theory of the first kernel. The explicit coordinates for maps with a Steinberg factor are related to [Frobenius contraction](https://arxiv.org/pdf/1707.00960#page=4).
