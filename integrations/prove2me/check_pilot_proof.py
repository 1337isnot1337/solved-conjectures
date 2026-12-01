#!/usr/bin/env python3
"""Replay the existing Caiolo–Ferroni–Hoster proof against the mission goal."""

from pathlib import Path
import re
import subprocess
import tempfile

from sync import ROOT, lean_env, load_mission


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def compile_lean(build, env, file, *args, capture_output=False):
    return subprocess.run(["lean", "-j2", f"--root={build}", *args, str(file)],
                          cwd=ROOT, env=env, check=True, text=True, capture_output=capture_output)


def build_original_module(build, env, name):
    module = Path(*name.split(".")).with_suffix(".lean")
    destination = build / "Conjectures" / module
    compiled = destination.with_suffix(".olean")
    if compiled.exists():
        return
    source = (ROOT.parents[1] / "lean" / "Conjectures" / module).read_text(encoding="utf-8")
    for dependency in re.findall(r"^(?:public )?import Conjectures\.(\w+(?:\.\w+)*)$",
                                 source, re.MULTILINE):
        build_original_module(build, env, dependency)
    # Syntax and import names on the pinned compatibility toolchain.
    source = source.replace("import Mathlib.Basic.Real.Basic", "import Mathlib.Data.Real.Basic")
    if name == "BabaiPathSpectrum":
        source = source.replace("ite_eq_right", "if_neg")
    if name == "GawronUlasPartitionCusps":
        source = source.replace("ite_eq_left h", "if_pos h").replace("ite_eq_right h", "if_neg h")
        source = source.replace("      dsimp [a]\n", "      try dsimp [a]\n")
    if name == "GawronUlasPartitionSigns":
        source = source.replace("  simp [root, ZMod.stdAddChar_apply]",
                                "  simpa only [root, ZMod.stdAddChar_apply] using "
                                "Circle.norm_coe (ZMod.toCircle j)")
    if name == "FeldheimWeightedTail":
        source = source.replace(
            "  have hh := tailRatio_limsup_eq_top",
            "  let _ := P.isProbabilityMeasure_map hX.aemeasurable\n"
            "  let _ := P.isProbabilityMeasure_map hY.aemeasurable\n"
            "  have hh := tailRatio_limsup_eq_top",
        )
    if name.startswith("WangYangFussNarayana"):
        source = source.replace("dite_eq_left", "dif_pos").replace("dite_eq_right", "dif_neg")
        source = source.replace("ite_eq_left", "if_pos").replace("ite_eq_right", "if_neg")
    if name == "WangYangFussNarayanaMatrix":
        helper = build / "Compat" / "MatrixTotallyNonneg.lean"
        helper.parent.mkdir(exist_ok=True)
        helper.write_bytes((ROOT / "Compat" / helper.name).read_bytes())
        compile_lean(build, env, helper, "-DwarningAsError=true", "-o", str(helper.with_suffix(".olean")))
        source = source.replace("import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg",
                                "import Compat.MatrixTotallyNonneg")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(source, encoding="utf-8")
    print(f"Replaying {name}", flush=True)
    compile_lean(build, env, destination, "-DwarningAsError=true", "-o", str(compiled))


def check_axioms(output, theorem):
    print(output.strip(), flush=True)
    axioms = re.search(r"depends on axioms: \[([^\]]*)\]", output)
    if axioms:
        reported = {axiom.strip() for axiom in axioms[1].split(",")}
        if reported - STANDARD_AXIOMS:
            raise ValueError(f"Unexpected axioms for {theorem}: {axioms[1]}")
    elif "does not depend on any axioms" not in output:
        raise ValueError(f"Missing axiom audit output for {theorem}")


def main():
    mission = load_mission(ROOT / "missions" / "caiolo-ferroni-hoster" / "mission.json")
    goal = mission["items"][mission["goal"]]
    definitions = mission["items"]["CaioloFerroniHosterRankFive"]
    with tempfile.TemporaryDirectory(prefix="prove2me-proof-") as directory:
        build = Path(directory)
        env = lean_env(build)
        (build / "Conjectures").mkdir()
        build_original_module(build, env, "CaioloFerroniHoster")
        # Separate the uploaded definitions by namespace so Lean can compare them with the original ones.
        bundle = build / "PilotDefinitions.lean"
        bundle.write_text(definitions["definition"].replace("namespace CaioloFerroniHoster", "namespace PilotModel")
                          .replace("end CaioloFerroniHoster", "end PilotModel") + "\n", encoding="utf-8")
        compile_lean(build, env, bundle, "-DautoImplicit=false", "-DwarningAsError=true",
                     "-o", str(bundle.with_suffix(".olean")))
        preamble = goal["preamble"].replace("import Definitions.Def_CaioloFerroniHosterRankFive",
                                            "import PilotDefinitions\nimport Conjectures.CaioloFerroniHoster")
        preamble = preamble.replace("open CaioloFerroniHoster", "open PilotModel")
        statement = goal["formal_statement"].replace(f"theorem {mission['goal']}", "theorem pilot_replay", 1)
        statement = statement.removesuffix(":= by sorry")
        proof = build / "PilotReplay.lean"
        proof.write_text(f"{preamble}\n\n{statement}:= {mission['goal']} q hprime hq\n\n"
                         "#print axioms pilot_replay\n", encoding="utf-8")
        result = compile_lean(build, env, proof, "-DautoImplicit=false", "-DwarningAsError=true",
                              capture_output=True)
        check_axioms(result.stdout, "pilot_replay")


if __name__ == "__main__":
    main()
