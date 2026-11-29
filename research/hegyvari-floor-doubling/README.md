# Hegyvári floor-doubling formalization: archived candidate files

These files come from draft PR #584 at commit `fcaf206ebb05`, which was closed after its four checked modules landed on `research`. They are kept here so the branch can be deleted without losing them. Formalization work continues in #581.

## Already on `research`

`HegyvariFloorDoublingTransport.lean`, `HegyvariFloorDoublingDistinct.lean`, `HegyvariFloorDoublingAlignment.lean` and `HegyvariFloorDoublingReal.lean` are in `lean/Conjectures/` and match the PR head byte for byte. They landed in a720769c together with `HegyvariFloorDoublingObstructions.lean`.

The receipts [DISTINCT_VERIFICATION.txt](DISTINCT_VERIFICATION.txt) and [ALIGNMENT_VERIFICATION.txt](ALIGNMENT_VERIFICATION.txt) and the scope notes [DISTINCT_CANDIDATE.md](DISTINCT_CANDIDATE.md) and [ALIGNMENT_CANDIDATE.md](ALIGNMENT_CANDIDATE.md) record the original strict-compilation, axiom and kernel-replay checks for those modules. [FORMALIZATION.md](FORMALIZATION.md) is the 24 November status note. It predates a720769c and still calls the real floor-ray module an unverified draft.

## Not compiled

- [candidates/HegyvariFloorDoublingTower.lean](candidates/HegyvariFloorDoublingTower.lean) and [candidates/HegyvariFloorDoublingFull.lean](candidates/HegyvariFloorDoublingFull.lean) are full-statement candidates. Neither has compiled. They depend on a generated `HegyvariUpstream.lean` built from Kohlmeyer and Kruer's Lean 4.33.1 development. That file fails on the pinned Lean 4.35.0 and Mathlib (scoped run 45511639626), while the repository's own modules in the same run compiled strictly.
- [archived/prepare_hegyvari_tower_dependency.py](archived/prepare_hegyvari_tower_dependency.py) fetches and patches that dependency at build time, with SHA-256 pins. [archived/verify_hegyvari_floor_doubling_candidate.py](archived/verify_hegyvari_floor_doubling_candidate.py) is the candidate gate. [archived/lean-hegyvari-tower-candidate.yml](archived/lean-hegyvari-tower-candidate.yml) is the workflow that ran them. It is stored outside `.github/workflows`, so it no longer triggers. As written, it would run on every research PR that touches these modules and fail.

These files are kept outside `lean/` and `scripts/` so that nothing imports or runs them. Their internal paths still assume the original locations. Porting the tower dependency to the pinned Mathlib, or vendoring it, is the remaining step tracked in #581.
