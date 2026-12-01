#!/usr/bin/env python3
"""Replay selected source proofs against their exact Prove2Me statements."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from check_pilot_proof import build_original_module, check_axioms, compile_lean
from sync import ROOT, lean_env, load_mission

# The proof expression is supplied where the mission's intentional sorry ends.
SHOWCASES = {
    "cardon-zero-sector": (
        "CardonZeroSector",
        {
            "question_false": "CardonZeroSector.cardon_question_6_1_false",
            "cubic_witness": "CardonZeroSector.counterexample",
        },
    ),
    "gawron-ulas-partition-signs": (
        "GawronUlasPartitionSigns",
        {"nonperiodic_signs": "GawronUlasPartitionSigns.gawron_ulas_partition_signs"},
    ),
    "feldheim-weighted-tail": (
        "FeldheimWeightedTail",
        {
            "unbounded_weighted_tail_ratio": """by
  have hU : Conjectures.FeldheimWeightedTail.UnboundedLaw μ :=
    fun x => ENNReal.toReal_pos (ne_of_gt (hu x)) (MeasureTheory.measure_ne_top μ _)
  have hV : Conjectures.FeldheimWeightedTail.UnboundedLaw ν :=
    fun x => ENNReal.toReal_pos (ne_of_gt (hv x)) (MeasureTheory.measure_ne_top ν _)
  obtain ⟨t, ht, hr⟩ := Conjectures.FeldheimWeightedTail.tailRatio_arbitrarily_large
    μ ν hU hV hweight_pos hweight_lt C M
  have hden : 0 < tail μ t * tail ν t := mul_pos (hU t) (hV t)
  change C < weightedTail μ ν weight t / (tail μ t * tail ν t) at hr
  exact ⟨t, ht, by simpa only [mul_assoc] using (lt_div_iff₀ hden).mp hr⟩""",
        },
    ),
    "wang-yang-fuss-narayana": (
        "WangYangFussNarayana",
        {"fuss_narayana_conjecture":
         "Conjectures.WangYangFussNarayana.wang_yang_fuss_narayana_conjecture hm"},
    ),
}


def replay(slug, original_module, proofs):
    mission = load_mission(ROOT / "missions" / slug / "mission.json")
    with tempfile.TemporaryDirectory(prefix=f"prove2me-replay-{slug}-") as directory:
        build = Path(directory)
        env = lean_env(build)
        (build / "Conjectures").mkdir()
        (build / "Definitions").mkdir()

        build_original_module(build, env, original_module)
        for name, item in mission["items"].items():
            if item["kind"] == "definition":
                bundle = build / "Definitions" / f"Def_{name}.lean"
                bundle.write_text(item["definition"] + "\n", encoding="utf-8")
                compile_lean(build, env, bundle, "-DautoImplicit=false", "-DwarningAsError=true",
                             "-o", str(bundle.with_suffix(".olean")))
                continue
            theorem = item["theorem_name"]
            proof = proofs[theorem.rsplit(".", 1)[1]]
            statement = item["formal_statement"].removesuffix(":= by sorry")
            file = build / "Replay.lean"
            file.write_text(f"import Conjectures.{original_module}\n{item['preamble']}\n\n"
                            f"{statement}:= {proof}\n\n#print axioms {theorem}\n", encoding="utf-8")
            # A stronger source theorem can leave some mission hypotheses unused.
            result = compile_lean(build, env, file, "-DautoImplicit=false", "-DwarningAsError=true",
                                  "-Dlinter.unusedVariables=false", capture_output=True)
            check_axioms(result.stdout, theorem)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("slug", choices=sorted(SHOWCASES), nargs="?")
    args = parser.parse_args()
    try:
        for slug in [args.slug] if args.slug else SHOWCASES:
            replay(slug, *SHOWCASES[slug])
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout or str(error)) from None
