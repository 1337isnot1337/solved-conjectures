import StarSharpColumn
import StarSharpMiss
import StarSharpOne
import StarSharpRatio

/-!
# From a failed row selection to numerical inequalities

At a fixed shift, any sufficiently large nonfull column restriction
gives the same-shift comparison on fewer columns. If no such restriction
exists, remove a row with the maximum number of omissions. This lowers
the shift and leaves a nonfull instance above its new threshold.
-/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q : ℕ}

/-- The failure predicate may carry further conditions provided that
both restrictions preserve them. The scalar condition G records the
additional information available at each instance. -/
theorem failure_path {G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {F : Finset V → Finset ι → ℕ → Prop} (rules : Rules C q F)
    (extra : ∀ {I X j s}, F I X j → (¬ ∀ i ∈ X, Disjoint I (C i)) →
      MaxMiss I X C s → Fit q j I.card X.card s → G q j I.card X.card s)
    {j s : ℕ} (fail : F I X j) (bad : ¬ ∀ i ∈ X, Disjoint I (C i))
    (mi : MaxMiss I X C s) (fit : Fit q j I.card X.card s) :
    Path q G j I.card X.card s := by
  induction j generalizing I X s with
  | zero => exact .base fit (extra fail bad mi fit)
  | succ j prior =>
    induction I using Finset.strongInductionOn generalizing X s with
    | _ I ih =>
      have hj : 1 ≤ j+1 := Nat.succ_pos _
      have many := fit.many
      have aux := extra fail bad mi fit
      have none := rules.fail fail
      by_contra absent
      have children (i : ι) (hi : i ∈ X) (x : V) (hx : x ∈ I \ C i)
          (weight : X.card*(I \ C i).card ≤ I.card*(X.filter fun a => x ∉ C a).card)
          (high : (I \ C i).card+q+(j+1) ≤ (X.filter fun a => x ∉ C a).card) :
          ∀ a ∈ (X.filter fun b => x ∉ C b).erase i, Disjoint ((I \ C i).erase x) (C a) := by
        by_contra missing
        have ix : i ∈ X.filter fun a => x ∉ C a := mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
        have cut := card_erase_add_one hx
        have count := card_erase_add_one ix
        have proper : (I \ C i).erase x ⊂ I :=
          Finset.ssubset_of_ssubset_of_subset (erase_ssubset hx) sdiff_subset
        obtain ⟨u, mc, child⟩ := choose_miss (q := q) (j := j+1) (by omega) missing
        have mono := miss_le mi mc proper.1 ((erase_subset ..).trans (filter_subset ..))
        have path := ih _ proper (rules.column fail hi hx) missing mc child
        have pk : 1 ≤ (I \ C i).card := card_pos.mpr ⟨x,hx⟩
        exact absent (.mono fit aux child (column_ratio many fit.ps pk
          (card_le_card sdiff_subset) (mi.2 i hi) high weight cut count child.ps mono) path)
      obtain ⟨width, low⟩ := column_bounds hj many none bad children
      obtain ⟨i, hi, cut⟩ := mi.1
      have bound := width i hi
      have ph := fit.ps.trans fit.sh
      obtain ⟨a, ha, x, hx, weight⟩ := heavy (by omega) (by omega) none
      have step : Step q (j+1) I.card X.card s :=
        ⟨fit, hj, by omega,
          heavy_bound many (card_le_card sdiff_subset) (mi.2 a ha) (low a ha x hx weight) weight,
          fun one => one_omission hj many none bad (fun b hb => by simpa only [one] using mi.2 b hb)⟩
      have count := card_erase_add_one hi
      have prev := rules.row fail hi
      have missing : ¬ ∀ a ∈ X.erase i, Disjoint (I \ C i) (C a) := by
        intro full
        have cap := full_bound hj (rules.fail prev) full
        have := fit.ps
        omega
      obtain ⟨u, mc, child⟩ := choose_miss (q := q) (j := j) (by omega) missing
      have mono := miss_le mi mc sdiff_subset (erase_subset ..)
      exact absent (.row step aux child cut count mono
        (row_ratio hj many fit.ps cut count child.ps mono) (prior prev missing mc child))

end Stars.Extras.Sharp
