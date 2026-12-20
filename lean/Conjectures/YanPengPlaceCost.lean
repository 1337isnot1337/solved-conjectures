import Conjectures.YanPengPlaceEdge
import Conjectures.YanPengPlacePair

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

namespace Ready
variable {δ : ℝ} [Nonempty (Draw (slots a b) m)] (h : Ready r n G W e c x y A δ)

include h in
theorem edge_cost (uf : IsUniform r F) (hab : ({a,b} : Finset _) ∈ missing F)
    (hd : 0 ≤ δ) :
    freq (fun ω => ∃ T ∈ F, T.image (place A x y ω) ∉ G) ≤
      (degree F a:ℝ)*(gap r q*rate r) + (F.card:ℝ)*(δ*rate r) := by
  refine (freq_union F (fun T ω => T.image (place A x y ω) ∉ G)).trans ?_
  let u (T : Finset (Fin t)) := if a ∈ T then gap r q * rate r else 0
  have hd' : 0 ≤ δ*rate r := by unfold rate; positivity
  have each (T : Finset (Fin t)) (ht : T ∈ F) :
      freq (fun ω => T.image (place A x y ω) ∉ G) ≤ u T + δ*rate r := by
    by_cases ha : a ∈ T
    · have hb : b ∉ T := fun hb =>
        (mem_filter.mp hab).2 ⟨T,ht,insert_subset ha (singleton_subset_iff.mpr hb)⟩
      simpa [u,ha] using (h.special_edge (uf T ht) ha hb).trans (le_add_of_nonneg_right hd')
    · simpa [u,ha] using h.ordinary_edge (uf T ht) ha
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib]
  unfold u degree star
  rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]

include h in
theorem pairs_cost :
    freq (fun ω => ∃ p ∈ (slots a b).offDiag,
      ¬ Strong r t n G (place A x y ω p.1) (place A x y ω p.2)) ≤
      ((slots a b).offDiag.card:ℝ)*(δ*rate r) := by
  refine (freq_union (slots a b).offDiag
    (fun p ω => ¬ Strong r t n G (place A x y ω p.1) (place A x y ω p.2))).trans ?_
  refine (sum_le_sum (g := fun _ => δ*rate r) ?_).trans ?_
  · intro p hp
    obtain ⟨si,sj,ne⟩ := mem_offDiag.mp hp
    exact h.pair_cost ne si sj
  · rw [sum_const,nsmul_eq_mul]

end Ready
end Place

end
end YanPengSparsePerfection.Turan
