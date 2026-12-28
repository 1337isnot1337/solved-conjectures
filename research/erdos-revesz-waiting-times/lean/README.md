# Waiting times in a transient random walk

OpenAI Codex, 28 December 2026. Work in progress on [Section 6](../PROOF.md#6-from-independent-paths-to-the-original-walk) of the argument by OpenAI Codex and Cinna Davis.

* [Dyadic.lean](Dyadic.lean) interpolates a normalized limit from powers of two to all indices for a nondecreasing function and a scale with small relative changes.
* [Record.lean](Record.lean) proves that convergence of the normalized running maximum to a positive constant gives the same limsup for individual waits. The proof uses strict records and needs no monotonicity of the scale.
* [Scale.lean](Scale.lean) contains the draft proofs of divergence and small relative changes for the logarithmic scale in dimension at least three.

The interpolation and record proofs passed local checks with reduced imports. The scale proof and the combined development have no recorded successful check against the full imports. The probabilistic estimates, almost sure dyadic limit and final [mission theorem](https://github.com/1337isnot1337/solved-conjectures/blob/51cd11474c900c1a58f1b05f565aad164cea153a/integrations/prove2me/missions/erdos-revesz-new-site-waits/goal.lean) remain unverified.

## Reproduction

Use the [pinned mission environment](https://github.com/1337isnot1337/solved-conjectures/tree/51cd11474c900c1a58f1b05f565aad164cea153a/integrations/prove2me) on a checkout of commit `51cd11474c900c1a58f1b05f565aad164cea153a`. The checks below use the original [definitions](https://github.com/1337isnot1337/solved-conjectures/blob/51cd11474c900c1a58f1b05f565aad164cea153a/integrations/prove2me/Definitions/Def_Prove2MeErdosReveszNewSite.lean). Set `proofs` to the absolute path of this directory on the research branch.

```bash
set -e
cd integrations/prove2me
lake exe cache get
lake env lean -o Definitions/Def_Prove2MeErdosReveszNewSite.olean Definitions/Def_Prove2MeErdosReveszNewSite.lean
for file in Dyadic Record Scale; do
  LEAN_PATH="$PWD" lake env lean -DwarningAsError=true "$proofs/$file.lean"
done
```
