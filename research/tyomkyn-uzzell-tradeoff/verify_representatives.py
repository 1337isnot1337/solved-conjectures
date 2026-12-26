"""Run under the repository's Lean package with lake env python3 -I -B."""

import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

MODULES = {
    "TwinRepresentatives": ("exists_distinct_types",),
    "TwinRecipients": ("shared_pairs", "word_bound", "word_gap", "first_recipient"),
}

AUDIT = """import TwinRepresentatives
import TwinRecipients
open SimpleGraph
example {V ι τ : Type*} [Finite ι] (G : SimpleGraph V) {k : ℕ}
    (hmax : Maximal (fun J : SimpleGraph V => J.CliqueFree k) G)
    (B : ι → Finset V) (hne : ∀ i, (B i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsingle : ∀ i, ∀ x ∈ B i, ∀ y, G.neighborSet x = G.neighborSet y → x = y)
    (H : SimpleGraph τ) (T : V → τ)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → H.Adj (T x) (T y))
    (hfull : ∀ i, ∀ x ∈ B i, ∀ y ∉ B i, H.Adj (T x) (T y) → G.Adj x y) :
    ∃ f : ι → V, (∀ i, f i ∈ B i) ∧ Function.Injective (fun i => T (f i)) :=
  TwinRepresentatives.exists_distinct_types G hmax B hne hdis hsingle H T hedge hfull

open Finset
variable {α : Type*} [Fintype α] {m q : ℕ}

example [DecidableEq α] (f : α → α) (hne : ∀ i, f i ≠ i) (hk : 3 ≤ Fintype.card α) :
    (∑ a, (univ.filter fun i => f i = a).card.choose 2) ≤ (Fintype.card α - 1).choose 2 ∧
    ((∑ a, (univ.filter fun i => f i = a).card.choose 2) = (Fintype.card α - 1).choose 2 ↔
      ∃ a, ∀ i, i ≠ a → f i = a) :=
  TwinRecipients.shared_pairs f hne hk

variable (ord : Fin m → α ≃ Fin (q + 1)) (W : α → Finset (Fin m → α))
  (later : ∀ a, ∀ w ∈ W a, ∀ s, ord s (w s) < ord s a) (hm : 0 < m)
include later hm

example : (∑ b, (W b).card) ≤ ∑ i ∈ range (q + 1), i ^ m :=
  TwinRecipients.word_bound ord W later hm

example (a : α) (s t : Fin m) :
    (m : ℝ) * ((∑ b, (W b).card : ℕ) : ℝ) +
      (Real.sqrt (((ord s a).val : ℝ) ^ m) - Real.sqrt (((ord t a).val : ℝ) ^ m)) ^ 2
      ≤ (m : ℝ) * ((∑ i ∈ range (q + 1), i ^ m : ℕ) : ℝ) :=
  TwinRecipients.word_gap ord W later hm a s t

example (near : (m : ℝ) * ((∑ i ∈ range (q + 1), i ^ m : ℕ) : ℝ) <
      (m : ℝ) * ((∑ b, (W b).card : ℕ) : ℝ) +
        (Real.sqrt ((q : ℝ) ^ m) - Real.sqrt (((q - 1 : ℕ) : ℝ) ^ m)) ^ 2) :
    ∃ a, ∀ t, ord t a = Fin.last q :=
  TwinRecipients.first_recipient ord W later hm near
"""


def verify(work):
    env = os.environ.copy()
    paths = [work, *map(Path, env["LEAN_PATH"].split(os.pathsep))]
    env["LEAN_PATH"] = os.pathsep.join(str(p.resolve()) for p in paths)
    env["LEAN_NUM_THREADS"] = "1"

    def run(*cmd):
        result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout, end="")
            result.check_returncode()
        return result.stdout

    print(run("lean", "--version").strip())
    lean = ["lean", "-j1", "-M2600", "-DwarningAsError=true"]
    declarations = []
    for module, names in MODULES.items():
        src = Path(__file__).resolve().with_name(f"{module}.lean")
        shutil.copyfile(src, work / src.name)
        print(run(*lean, "-o", f"{module}.olean", src.name), end="")
        declarations.extend(f"{module}.{name}" for name in names)

    audit = AUDIT + "".join(f"#print axioms {name}\n" for name in declarations)
    (work / "Audit.lean").write_text(audit, encoding="utf-8")
    report = run(*lean, "Audit.lean")
    print(report, end="")
    expected = {"propext", "Classical.choice", "Quot.sound"}
    for name in declarations:
        match = re.match(rf"'{re.escape(name)}' depends on axioms:\s*\[([^]]*)\]\s*", report)
        if not match or set(re.split(r",\s*", match[1])) != expected:
            raise SystemExit(f"unexpected axiom report for {name}")
        report = report[match.end():]
    if report:
        raise SystemExit("unexpected additional audit output")
    for module in MODULES:
        print(run("leanchecker", "-v", module), end="")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp))
