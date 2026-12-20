import Conjectures.YanPengSecondSupport
import Conjectures.YanPengSecondGap

/-! Transport the polynomial on the positive support to the comparison
host, with an arbitrary prescribed edge deleted. -/

namespace YanPengSparsePerfection

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {r q : ℕ} {x : V → ℝ}
  {G : Finset (Finset V)} {e : Finset (Fin q)}

omit [Fintype V] in
theorem deleted_map (r : ℕ) (e : Finset (Fin q)) (f : Fin q ↪ V) (x : V → ℝ) :
    (r.factorial:ℝ) * ∑ T ∈ ((univ.map f).powersetCard r).erase (e.map f), ∏ i ∈ T, x i =
      lagPoly r (deleted r e) (fun i => x (f i)) := by
  rw [powersetCard_map]
  change (r.factorial:ℝ) * ∑ T ∈ ((complete r q).map (mapEmbedding f).toEmbedding).erase
    ((mapEmbedding f).toEmbedding e), ∏ i ∈ T, x i = _
  rw [← map_erase,sum_map,lagPoly,deleted]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  change (∏ i ∈ T.map f, x i) = _
  rw [prod_map]

theorem support_deleted (hr : 3 ≤ r) (hq : r*r+1 ≤ q) (hfac : r.factorial ≤ q)
    (hG : IsUniform r G) (hx : x ∈ simplex V) (free : ¬ Embeds (complete r q) G)
    (he : e.card = r) (cap : (univ.filter fun i => 0 < x i).card ≤ q) :
    lagPoly r G x ≤ lagrangian r (deleted r e) := by
  rcases cap.eq_or_lt with eq|lt
  · obtain ⟨f,range,miss⟩ := label_missing _ eq free he
    have le := support_poly hG hx miss
    rw [← range,deleted_map] at le
    exact le.trans (lagPoly_le_lagrangian r _ (support_pull hx f range))
  exact (lagPoly_le_complete hG hx.1).trans
    ((clique_bound (by omega : 2 ≤ r) hx.1 hx.2).trans
      ((dval_mono (support_pos hx) (show (univ.filter fun i => 0 < x i).card ≤ q-1 by omega)).trans
        (deleted_threshold hr hq hfac he)))

end YanPengSparsePerfection
