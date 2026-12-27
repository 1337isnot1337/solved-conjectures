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
