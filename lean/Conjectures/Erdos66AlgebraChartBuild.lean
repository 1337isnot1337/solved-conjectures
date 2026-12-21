module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraChartBuild.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraChart

/-!
Section 4.1. Encode a structured label injectively by a natural number.
Only labels of actual points are counted, including individual patch labels.
-/

@[expose] public section

namespace Erdos66.Plane

open Finset Real

variable {m k n : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

noncomputable def labelNumber (x : Label m F (Fin n)) : ℕ :=
  (Fintype.equivFin _ x).val

omit [Field F] [DecidableEq F] in
theorem labelNumber_inj :
    Function.Injective (labelNumber (m := m) (F := F) (n := n)) := by
  intro x y h
  exact (Fintype.equivFin _).injective (Fin.ext h)

noncomputable def chart (u : Fin m → F) (z : Fin m × Fin m → F) (C : F → Fin n) :
    Chart m F where
  E := support u z
  label i x := labelNumber (label u C i x)

variable {u : Fin m → F} {z : Fin m × Fin m → F} {C : F → Fin n}

theorem chart_code_eq {s : F × F} {w v : Row m F} :
    (chart u z C).code s w = (chart u z C).code s v ↔
      pairLabel u C s w = pairLabel u C s v := by
  simp only [Chart.code, chart, pairLabel, Prod.mk.injEq, labelNumber_inj.eq_iff]

theorem chart_repeated (u : Fin m → F) (z : Fin m × Fin m → F)
    (C : F → Fin n) (h : ℕ) (s : F × F) :
    (chart u z C).repeated h s = repeated (residues m h) u z C s := by
  ext w
  rw [Chart.mem_repeated, mem_repeated]
  constructor
  · rintro ⟨hw, v, hv, hn, he⟩
    exact ⟨hw, v, hv, Ne.symm hn, (chart_code_eq.mp he).symm⟩
  · rintro ⟨hw, v, hv, hn, he⟩
    exact ⟨hw, v, hv, Ne.symm hn, chart_code_eq.mpr he.symm⟩

theorem chart_weight (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (z : Fin m × Fin m → F) (C : F → Fin n)
    (h : ℕ) (s : F × F) (b : ℕ × ℕ) :
    (((chart u z C).rows h s).filter fun w ↦ (chart u z C).code s w = b).card ≤ 2 := by
  let A := chart u z C
  let T := (A.rows h s).filter (fun w ↦ A.code s w = b)
  by_cases ht : T.Nonempty
  · obtain ⟨w, hw⟩ := ht
    refine le_trans (card_le_card ?_)
      (label_weight hF hu hH (residues m h) z C s (pairLabel u C s w))
    intro v hv
    obtain ⟨hr, he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hr, chart_code_eq.mp (he.trans (mem_filter.mp hw).2.symm)⟩
  · change T.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
    exact Nat.zero_le _

theorem chart_labels (hm : 0 < m) (u : Fin m → F)
    (z : Fin m × Fin m → F) (C : F → Fin n) :
    (chart u z C).labels.card ≤ m * m * n := by
  let S := univ.biUnion fun i ↦ (support u z i).image (label u C i)
  have hsub : (chart u z C).labels ⊆ S.image labelNumber := by
    intro a ha
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp ha
    obtain ⟨x, hxx, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨label u C i x,
      mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hxx⟩, rfl⟩
  have hl := label_card u z C
  rw [Fintype.card_fin] at hl
  apply ((card_le_card hsub).trans card_image_le).trans (hl.trans _)
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have hn : 0 < n := Nat.zero_lt_of_lt (C 0).isLt
  have hmn := Nat.le_mul_of_pos_left n hm
  have he := Nat.le_mul_of_pos_right (m - 1) hn
  rw [Nat.sub_mul, one_mul] at he
  omega

theorem good_chart {t₀ : F} {ε : ℝ}
    (hm : 0 < m) (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0) (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m))
    (sep : Separated u C k)
    (hflat : 14 + 8 * √((m : ℝ) * log m) ≤ ε * m)
    (hmass : 4 * (k : ℝ) ≤ ε * m) :
    (chart u z C).Good ε := by
  refine ⟨hm, fun i ↦ support_card i good, ?_, fun h _ ↦ chart_weight hF hu hH z C h,
    ?_, union_card u z, union_line_card hu z⟩
  · intro h hh s
    exact (planar_bound hF hs hu hH hinj good bal hh s).trans hflat
  · intro h _ s
    rw [chart_repeated]
    have hc := repeated_mass sep hF hs hu hH z h s
    refine le_trans ?_ hmass
    exact_mod_cast hc.trans (Nat.mul_le_mul_left 4 (Nat.sub_le k 1))

end Erdos66.Plane
