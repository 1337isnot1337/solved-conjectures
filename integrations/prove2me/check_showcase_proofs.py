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
    "babai-spectrum-paths": (
        "BabaiPathSpectrum",
        {"spectrum_eq_interval": "BabaiPathSpectrum.spectrum_eq_interval n k _hn _hk _hkn"},
    ),
    "graffiti-pc-318": (
        "Graffiti318",
        {"conjecture_318": """by
  classical
  obtain ⟨v, hv⟩ := _hbound
  have he : missingEdgeCount G = Graffiti318.missingEdgeCount G := by
    rw [missingEdgeCount, Graffiti318.missingEdgeCount, ← SimpleGraph.coe_edgeFinset]
    exact Set.ncard_coe_finset _
  have hbound : Graffiti318.missingEdgeCount G ≤ Graffiti318.maxEvenDistanceCount G := by
    rw [← he]
    exact hv.trans (Finset.le_sup (f := Graffiti318.evenDistanceCount G) (Finset.mem_univ v))
  obtain ⟨hPair, hMin, _, hCard⟩ := Graffiti318.conjecture318 G _hconnected _horder hbound
  refine ⟨hPair, fun D hD => hMin D ⟨hD.1, ?_⟩, hCard⟩
  intro E hE hTot
  by_contra hne
  exact hD.2 E (lt_of_le_of_ne hE hne) hTot"""},
    ),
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
    "sonntag-teichert": (
        "SonntagTeichert",
        {"incident_vertices_connected": """by
  classical
  intro x y hx hy
  by_contra hxy
  let reachable := Relation.ReflTransGen (CoOccur A) x
  let X := Finset.univ.filter reachable
  let Y := Finset.univ.filter (fun z => ¬ reachable z)
  have memX (z : Fin n) : z ∈ X ↔ reachable z := by simp [X]
  have memY (z : Fin n) : z ∈ Y ↔ ¬ reachable z := by simp [Y]
  have disjoint : Disjoint X Y :=
    Finset.disjoint_left.mpr (fun z hzX hzY => (memY z).mp hzY ((memX z).mp hzX))
  have edge (S : Finset (Fin n)) :
      S ∈ Sonntag.blocker (Sonntag.neighbourhoods A) ↔ MinimalDominating A S := by
    rw [Sonntag.minimal_domination_blocker]
    constructor
    · intro hs
      refine ⟨hs.1, ?_⟩
      intro T hsub hne hdom
      exact hne (Finset.Subset.antisymm hsub (hs.2 hdom hsub))
    · intro hs
      refine ⟨hs.1, ?_⟩
      intro T hdom hsub
      by_cases heq : T = S
      · subst T
        exact le_rfl
      · exact False.elim (hs.2 T hsub heq hdom)
  have partition (S : Finset (Fin n))
      (hs : S ∈ Sonntag.blocker (Sonntag.neighbourhoods A)) : S ⊆ X ∨ S ⊆ Y := by
    by_cases hAny : ∃ z ∈ S, reachable z
    · obtain ⟨z, hz, hreach⟩ := hAny
      left
      intro w hw
      exact (memX w).mpr (hreach.tail ⟨S, (edge S).mp hs, hz, hw⟩)
    · right
      intro z hz
      exact (memY z).mpr (fun hreach => hAny ⟨z, hz, hreach⟩)
  refine Sonntag.tournament_no_separation A ?_ ?_ X Y disjoint partition ?_ ?_
  · intro u v huv
    by_cases heq : u = v
    · subst v
      exact False.elim (h.1 u huv)
    · exact (h.2 u v heq).mp huv
  · intro u v hne
    by_cases huv : A u v
    · exact Or.inl huv
    · exact Or.inr (not_not.mp (fun hvu => huv ((h.2 u v hne).mpr hvu)))
  · obtain ⟨S, hs, hxS⟩ := hx
    have he := (edge S).mpr hs
    refine ⟨S, he, ⟨x, hxS⟩, ?_⟩
    rcases partition S he with hLeft | hRight
    · exact hLeft
    · exact False.elim ((memY x).mp (hRight hxS) Relation.ReflTransGen.refl)
  · obtain ⟨S, hs, hyS⟩ := hy
    have he := (edge S).mpr hs
    refine ⟨S, he, ⟨y, hyS⟩, ?_⟩
    rcases partition S he with hLeft | hRight
    · exact False.elim (hxy ((memX y).mp (hLeft hyS)))
    · exact hRight"""},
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
