import Conjectures.PCFCoupleCompare

/-! Transfer ideal singletons back to the actual partial coloring,
allowing for holes at the cutoff as well as changed choices. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

theorem Coupling.test (h : Coupling N A Q a I B f σ q T E)
    (L : Chronology σ) (he : ¬ E ω)
    (few : (((L.conflict M N A f).hits (past f σ q (T ∩ I.biUnion B)) ω).card:ℝ) ≤
      (T.card:ℝ)/100)
    (many : (T.card:ℝ)/10 ≤ ((singles (M.ideal L.order ω) (T ∩ I.biUnion B)).card:ℝ)) :
    (T.card:ℝ)/20 ≤ ((singles (stage N A f σ ω q) T).card:ℝ) := by
  let U := T ∩ I.biUnion B
  let g := stage N A f σ ω q
  let H := (L.conflict M N A f).hits (past f σ q U) ω
  let X := proposers f T ∪ left f σ q T ∪ holes g (past f σ q T) ∪ H
  have sub : U ⊆ T := inter_subset_left
  have size : (X.card:ℝ) ≤ 13*(T.card:ℝ)/1000 := by
    have union (A B : Finset V) : ((A ∪ B).card:ℝ) ≤ (A.card:ℝ) + B.card :=
      by exact_mod_cast card_union_le A B
    have b := (union _ H).trans (add_le_add
      ((union _ _).trans (add_le_add ((union _ _).trans (add_le_add h.first h.late))
        (h.drop ω he))) few)
    exact b.trans_eq (by ring)
  have eq (y : V) (hy : y ∈ U) (ny : y ∉ X) :
      M.ideal L.order ω y = (g y).map Sum.inl := by
    simp only [X,mem_union,not_or] at ny
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ny
    have m : y ∈ T := sub hy
    have fresh : f y = none := by_contradiction fun ne => a (mem_filter.mpr ⟨m,ne⟩)
    have lt : (σ y).val < q := lt_of_not_ge fun e => b (mem_filter.mpr ⟨m,fresh,e⟩)
    have keep : g y ≠ none := fun z => c (mem_filter.mpr ⟨mem_filter.mpr ⟨m,fresh,lt⟩,z⟩)
    exact L.agreement (mem_filter.mpr ⟨hy,fresh,lt⟩) d fresh lt keep
  have d : ((T \ U).card:ℝ) + U.card = T.card :=
    by exact_mod_cast card_sdiff_add_card_eq_card sub
  have b : ((singles (M.ideal L.order ω) U).card:ℝ) ≤
      ((singles g T).card:ℝ) + 2*(((T \ U).card:ℝ) + X.card) :=
    by exact_mod_cast compare_singles sub eq
  change (T.card:ℝ)/10 ≤ ((singles (M.ideal L.order ω) U).card:ℝ) at many
  change (T.card:ℝ)/20 ≤ ((singles g T).card:ℝ)
  have cov : 99*(T.card:ℝ) ≤ 100*(U.card:ℝ) := h.covered
  linarith only [size,many,d,b,cov,Nat.cast_nonneg (α:=ℝ) T.card]

end
end PCF
