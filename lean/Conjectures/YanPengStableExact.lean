import Conjectures.YanPengStableOrdinary
import Conjectures.YanPengBalanceIso
import Conjectures.YanPengBalanceHigh

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

open Filter

def edgeCounts (r n : ℕ) (F : Graph (Fin t)) : Set ℕ :=
  {m | ∃ G : Graph (Fin n), IsUniform r G ∧ Free F G ∧ G.card = m}

def ExactAt (r n : ℕ) (F : Graph (Fin t)) :=
  ∃ c : Fin n → Fin (t-1), Balanced c univ ∧
    IsGreatest (edgeCounts r n F) (completeParts r c univ).card ∧
    ∀ G : Graph (Fin n), IsUniform r G → Free F G →
      G.card = (completeParts r c univ).card →
        ∃ f : Equiv.Perm (Fin n), ∀ E,
          E ∈ G ↔ E.map f.toEmbedding ∈ completeParts r c univ

theorem exact_of_degree (hr : 3 ≤ r) (ht : r ≤ t-1) (hz : 0 < ζ)
    (high : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {U : Finset V},
      N ≤ U.card → IsUniform r G → On G U → Free F G →
      MinDegree G U ((r*level r (t-1)-ζ)*(U.card:ℝ)^(r-1)) → Partite (t-1) G) :
    ∀ᶠ n : ℕ in atTop, ExactAt r n F := by
  filter_upwards [extremal_partite hr ht hz high,eventually_ge_atTop (t-1)] with n part size
  obtain ⟨c,hc⟩ := exists_balanced (by omega : 0 < t-1) (univ : Finset (Fin n))
  have sz : t-1 ≤ (univ : Finset (Fin n)).card := by simpa using size
  have p : Partite (t-1) (completeParts r c univ) :=
    ⟨c,completeParts_crossing _ _ _⟩
  have onG (G : Graph (Fin n)) : On G univ := fun _ _ => subset_univ _
  refine ⟨c,hc,⟨⟨_,completeParts_uniform _ _ _,partite_free p (by omega) F,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨G,u,free,rfl⟩
    by_cases h : (completeParts r c univ).card ≤ G.card
    · have pc := part (by simp) u (onG G) free hc h
      exact (partite_bound hr ht sz hc u (onG G) pc).1
    exact le_of_not_ge h
  intro G u free eq
  have pc := part (by simp) u (onG G) free hc eq.ge
  exact partite_iso hr ht (by simpa using size) hc rfl u pc eq

end
end YanPengSparsePerfection.Turan
