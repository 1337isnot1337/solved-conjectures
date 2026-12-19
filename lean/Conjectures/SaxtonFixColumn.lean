import Conjectures.SaxtonInclusion

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [DecidableEq J] {u : Finset J → K} {w : J → K} {m : ℕ}

theorem ZeroSum.freeze (h : ZeroSum D (m+1) w u) {p : J} (hp : p ∈ D)
    (hz : w p = 0) : ZeroSum (D.erase p) m w (fun T => u (insert p T)) := by
  intro T ht hm
  obtain ⟨ht',hn⟩ := subset_erase.mp ht
  have he := h.insert_eq ht' hm hp hn
  rwa [hz,zero_mul,neg_zero] at he

theorem ZeroSum.force [CharZero K] {W : Finset J} (h : ZeroSum D (m+1) w u) {p : J}
    (hp : p ∈ D) (hz : w p = 0) (hw : W ⊆ D) (hw' : ∀ j ∈ W, w j ≠ 0)
    (hn : 2*m < W.card) (hb : B ⊆ D) (hm : B.card = m+1) (hp' : p ∈ B) :
    u B = 0 := by
  have hs := subset_erase.mpr ⟨hw,fun h => hw' _ h hz⟩
  have he := (h.freeze hp hz).vanish hs hn hw' (erase_subset_erase p hb)
    (by rw [card_erase_of_mem hp',hm];omega)
  simpa [insert_erase hp'] using he
end
end Saxton
