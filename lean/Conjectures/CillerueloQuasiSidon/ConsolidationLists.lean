import Conjectures.CillerueloQuasiSidon.StageOptions
import Mathlib.Tactic

/-!
# The sublists of the consolidation as index maps

`exists_consolidation` returns two finite sets of size `k`. A stage needs them as index maps: the
`j`-th new label of the consolidated stage is given the old label `f j` and the new progression
step `step (g j)`. `exists_consolidation_lists` gives such `f`, `g`, injective on `j < k`, with a
common multiplier `λ` such that every old-new pair of digits is decodable. The old digit sets are
`B i` (the integer values of the packed lower positions of the old label `i`).
-/

open Finset

namespace CillerueloQuasiSidon

theorem exists_consolidation_lists (q : ℕ) [hq : Fact q.Prime] (R D k n n' : ℕ) (hR : R ≤ q)
    (B : ℕ → Finset ℤ) (hB : ∀ i < n, (diffSet (B i)).card ≤ D) (step : ℕ → ℕ)
    (hinj : ∀ j < n', ∀ j' < n', step j = step j' → j = j')
    (hT0 : ∀ j < n', (step j : ZMod q) ≠ 0) (hRD : 4 * R * D ≤ q - 1) (hS : 8 * k ≤ n)
    (hT : 3 * k * 8 ^ k ≤ n') :
    ∃ lam : ZMod q, lam ≠ 0 ∧ ∃ f g : ℕ → ℕ, (∀ i < k, f i < n) ∧ (∀ j < k, g j < n') ∧
      (∀ i < k, ∀ i' < k, f i = f i' → i = i') ∧ (∀ j < k, ∀ j' < k, g j = g j' → j = j') ∧
      ∀ i < k, ∀ j < k, ∀ x < R, ∀ x' < R, ∀ b ∈ B (f i), ∀ b' ∈ B (f i),
        (optDigit q lam (step (g j)) x : ℤ) + b = optDigit q lam (step (g j)) x' + b' →
          x = x' ∧ b = b' := by
  classical
  have hTc : ((range n').image step).card = n' := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb h
    exact hinj a (by simpa using ha) b (by simpa using hb) h
  obtain ⟨lam, hlam, S', hS', T', hT', hSc, hTc', hdec⟩ := exists_consolidation q R D k hR
    (range n) B (fun s hs => hB s (by simpa using hs)) ((range n').image step)
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
      exact hT0 j (by simpa using hj)) hRD (by simpa using hS) (by rw [hTc]; exact hT)
  let eS := S'.orderEmbOfFin hSc
  let eT := T'.orderEmbOfFin hTc'
  have hmemT : ∀ j : Fin k, ∃ m < n', step m = eT j := by
    intro j
    have := hT' (T'.orderEmbOfFin_mem hTc' j)
    obtain ⟨m, hm, e⟩ := mem_image.1 this
    exact ⟨m, by simpa using hm, e⟩
  refine ⟨lam, hlam, fun i => if h : i < k then eS ⟨i, h⟩ else 0,
    fun j => if h : j < k then (hmemT ⟨j, h⟩).choose else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    exact mem_range.1 (hS' (S'.orderEmbOfFin_mem hSc _))
  · intro j hj
    simp only [hj, dite_true]
    exact (hmemT ⟨j, hj⟩).choose_spec.1
  · intro i hi i' hi' h
    simp only [hi, hi', dite_true] at h
    exact congrArg Fin.val (eS.injective h)
  · intro j hj j' hj' h
    simp only [hj, hj', dite_true] at h
    have e1 := (hmemT ⟨j, hj⟩).choose_spec.2
    have e2 := (hmemT ⟨j', hj'⟩).choose_spec.2
    rw [h] at e1
    exact congrArg Fin.val (eT.injective (e1.symm.trans e2))
  · intro i hi j hj x hx x' hx' b hb b' hb' h
    simp only [hi, hj, dite_true] at hb hb' h ⊢
    rw [(hmemT ⟨j, hj⟩).choose_spec.2] at h
    exact hdec _ (S'.orderEmbOfFin_mem hSc _) _ (T'.orderEmbOfFin_mem hTc' _) x hx x' hx' b hb b'
      hb' h

end CillerueloQuasiSidon
