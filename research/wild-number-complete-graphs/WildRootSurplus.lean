import WildRootBasic
import WildFourBase
import WildStructureCount

/-! # Extending a rainbow five-set by one point

Each old colour pairs the three points missed by its single edge with
three outside points. Thus the eleven extensions have thirty doubles
between them. Summing the positive part of three minus the number of
doubles gives at least three units per rooted rainbow five-set.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V) {W U : Finset V}

omit [Fintype C] in
private theorem mates (W : Finset V) (c : C) :
    ((univ \ W).filter fun x => F.mate c x ∈ W).card = (W \ F.ends W c).card := by
  apply card_bij (fun x _ => F.mate c x)
  · intro x hx
    obtain ⟨out, hin⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hin, by simp [ends, F.invol, (mem_sdiff.mp out).2]⟩
  · exact fun _ _ _ _ eq => F.mate_inj c eq
  intro y hy
  obtain ⟨hin, out⟩ := mem_sdiff.mp hy
  have ext : F.mate c y ∉ W := fun h => out (mem_filter.mpr ⟨hin,h⟩)
  exact ⟨F.mate c y, by simp [ext, F.invol, hin], F.invol c y⟩

omit [Fintype C] in
private theorem rainbow_spec : W ∈ F.rainbowFives univ ↔ W.card = 5 ∧
    ∀ c, (F.ends W c).card = 0 ∨ (F.ends W c).card = 2 := by
  classical
  rw [rainbowFives, mem_filter, mem_powersetCard, and_iff_right (subset_univ W)]

theorem extension_total (hw : W ∈ F.rainbowFives univ) :
    (∑ x ∈ univ \ W, (F.doubles (insert x W)).card) = 30 := by
  obtain ⟨size,single⟩ := (rainbow_spec F).mp hw
  have one (c : C) :
      2 * (∑ x ∈ univ \ W, if (F.ends (insert x W) c).card = 4 then 1 else 0) =
        3 * (F.ends W c).card := by
    rw [← card_filter]
    rcases single c with none | old
    · have empty : ((univ \ W).filter fun x => (F.ends (insert x W) c).card = 4) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨out, eq⟩ := mem_filter.mp hx
        rw [F.insert_count (mem_sdiff.mp out).2, none] at eq
        split at eq <;> omega
      rw [empty, card_empty, none]
    · have eq : ((univ \ W).filter fun x => (F.ends (insert x W) c).card = 4) =
          ((univ \ W).filter fun x => F.mate c x ∈ W) := by
        refine filter_congr fun x hx => ?_
        rw [F.insert_count (mem_sdiff.mp hx).2, old]
        by_cases h : F.mate c x ∈ W <;> simp [h]
      rw [eq, mates, card_sdiff_of_subset (show F.ends W c ⊆ W from filter_subset ..), size, old]
  have total := sum_congr (s₁ := univ) rfl fun c _ => one c
  rw [← mul_sum, ← mul_sum, F.mass, size, sum_comm] at total
  simp only [doubles, card_filter]
  omega

/-- The contribution from all rooted rainbow five-sets contained in U. -/
noncomputable def surplus (U : Finset V) : ℕ :=
  ∑ W ∈ U.powersetCard 5, if W ∈ F.rainbowFives univ ∧ z ∈ W then
    3 - (F.doubles U).card else 0

theorem surplus_pos (hu : U ∈ (univ : Finset V).powersetCard 6)
    (pos : 0 < surplus F z U) : z ∈ U ∧ F.NoTriple U ∧ (F.doubles U).card ≤ 2 := by
  obtain ⟨W,hw,pos⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos)
  split at pos
  next rain =>
    obtain ⟨sub,five⟩ := mem_powersetCard.mp hw
    refine ⟨sub rain.2, ?_, by omega⟩
    have six := (mem_powersetCard.mp hu).2
    obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (show W.card < U.card by omega)
    have eq : insert x W = U := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hx,sub⟩) (by rw [card_insert_of_notMem out]; omega)
    rw [← eq]
    intro c
    have old := (rainbow_spec F).mp rain.1 |>.2 c
    simp only [F.insert_count out]
    split <;> omega
  omega

theorem surplus_total (nv : Fintype.card V = 16) :
    3 * ((F.rainbowFives univ).filter fun W => z ∈ W).card ≤
      ∑ U ∈ (univ : Finset V).powersetCard 6, surplus F z U := by
  let w (U W : Finset V) := if W ∈ F.rainbowFives univ ∧ z ∈ W then
    3 - (F.doubles U).card else 0
  let R := (F.rainbowFives univ).filter fun W => z ∈ W
  have sub : R ⊆ (univ : Finset V).powersetCard 5 := by
    intro W h
    exact mem_powersetCard.mpr ⟨subset_univ _, ((rainbow_spec F).mp (mem_filter.mp h).1).1⟩
  unfold surplus
  rw [face_sum (S := univ) 5 w]
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  have eq : 3 * R.card = ∑ _ ∈ R, 3 := by simp [mul_comm]
  change 3 * R.card ≤ _
  rw [eq]
  refine sum_le_sum fun W h => ?_
  have rain := mem_filter.mp h
  simp only [w, ite_eq_left rain]
  apply WildStructureCount.extensionMass
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, nv, ((rainbow_spec F).mp rain.1).1]
  · exact extension_total F rain.1

end WildFour.Factorization.Rooted
