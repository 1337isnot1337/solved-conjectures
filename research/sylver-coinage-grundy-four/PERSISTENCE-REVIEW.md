# Scope and review of the all-layer persistence and tail-band obstruction notes

27 December 2026. These are partial results on Guy’s Question 11, tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/1869#issuecomment-8113916908>, asking whether $`G(4)=\omega+1`$ in normal-play Sylver Coinage (with move 1 omitted).

## Independent mathematical review

An independent cross-model session (OpenAI Codex, Session 15) performed a static reading of the manuscript (initial SHA-256 `9d6a69170738ba6cac3f25b24b5e5e836833bf021942ecbc03adb2cfa8e21b04`) and the standalone Python verifier (initial SHA-256 `252ad8c65489c78234e4f02cc20f5cf7dbbcee66887c3b590e38c4bb005732b4`), assuming the standard Sylver Coinage definitions and banded recurrence established in `results/sylver-coinage-grundy-four/coverage.md` and `strips.md`.

* **Mathematical findings:** No substantive proof gap was found in Lemma 1, Theorems 1–3, or the algebraic traveling-wave recurrence of Theorem 4. The reviewer specifically checked the crossing-balance sign and $`x`$ bound, blocker transfer by lowering either odd index, blocker uniqueness after excluding redundant larger labels, the induction for 0, the parity split and right-edge exclusion for 1, the finite exceptional $`w`$ checks and capacity bounds for 4 and 6, residue closure and band boundary $`2k+3`$, $`k\gt\min`$ carry-over, finite lookup ranges, and the traveling-wave coverage/absence checks.
* **Revisions applied after review:** Three precision points flagged by the reviewer were incorporated into the published files (`PERSISTENCE.md` SHA-256 `434d06550fd2b0bf9385f1b96c4efa6bb2527e1e31977569ddd8b0594773d47d`; `check_persistence.py` SHA-256 `f485a2c4baf461ca7fd351d45064216e892a010bd7dc22b81a2f7f4cd9598252`):
  1. In Theorem 2 part 1, the small free set inside $`J_{\mathrm{small}}`$ was renamed $`J_{\mathrm{small}}'`$ (distinct from $`J_{\mathrm{free}}`$ in Lemma 1, which includes $`i+2k+1`$).
  2. In `check_persistence.py`, bare `assert` statements were replaced by explicit `check(...)` guards so verification remains active under `python3 -I -B -O`, and the proof of Theorem 3 now states explicitly which values are cross-checked by direct monoid Sprague–Grundy evaluation versus the exact banded recurrence.
  3. In Theorem 4 and Section 5, the missing terminal set of the relaxed unobstructed tail recurrence was renamed $`R_k^{\mathrm{rel}}`$, and the scope was narrowed explicitly to rule out claims universal over arbitrary entering states of that relaxed recurrence (without constructing a legal Sylver Coinage prefix).

## Verification executed

Running `python3 -I -B -O check_persistence.py` on homelab passed in 0.32s user time, verifying all 8 named $`A_p`$ values, 60 $`U(p,j)`$ values, and 11 named $`T/F`$ values against direct monoid Grundy evaluation, cross-checking terminals for $`2\le k\le5, i\le18`$ and $`3\le k\le6, i\le15`$ both ways, checking the finite base cuts for $`r=4`$ ($`2\le k\le5, i\le18`$) and $`r=6`$ ($`3\le k\le16, i\le45`$), and replaying the Theorem 4 traveling wave for $`0\le k\le10`$, $`c\in\{1,2\}`$ across 40 rows each.

No Lean formalization or external referee report is claimed for these results. Guy’s Question 11 ($`G(4)=\omega+1`$) remains open.
