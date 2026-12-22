import Conjectures.YanPengTuran

/-!
# Incidence identities and the ordinary density for Steiner systems
-/

open Finset Filter Topology

namespace YanPengLinearPerfection

section Incidences

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a Steiner system `S(2, r, |V|)`, each vertex has degree satisfying
`deg(u) * (r - 1) = |V| - 1`. -/
theorem steiner_deg_mul_eq {r : ℕ} {F : Finset (Finset V)}
    (hS : IsSteiner r F) (u : V) :
    (F.filter (fun e => u ∈ e)).card * (r - 1) = Fintype.card V - 1 := by
  rcases hS with ⟨hF, hlin, hcov⟩
  set E := F.filter (fun e => u ∈ e)
  have hdisj : Set.PairwiseDisjoint (E : Set (Finset V)) (fun e => e.erase u) := by
    intro e he f hf hne
    obtain ⟨he', hue⟩ := mem_filter.mp he
    obtain ⟨hf', huf⟩ := mem_filter.mp hf
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hwu, hwe⟩ := mem_erase.mp hw
    exact hne ((isLinear_iff_pair_unique _).mp hlin u w hwu.symm e he' f hf'
      hue hwe huf (mem_erase.mp hw').2)
  have heq : E.biUnion (fun e => e.erase u) = (univ : Finset V).erase u := by
    ext w
    simp only [mem_biUnion, E, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨e, _, hwu, _⟩; exact hwu
    · intro hwu
      obtain ⟨e, heF, hue, hwe⟩ := hcov u w (Ne.symm hwu)
      exact ⟨e, ⟨heF, hue⟩, hwu, hwe⟩
  have hbi : (E.biUnion (fun e => e.erase u)).card = E.card * (r - 1) := by
    rw [card_biUnion hdisj]
    have hconst : ∀ e ∈ E, (e.erase u).card = r - 1 := by
      intro e he
      simp only [E, mem_filter] at he
      rw [card_erase_of_mem he.2, hF e he.1]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  rw [← hbi, heq, card_erase_of_mem (mem_univ u), card_univ]

/-- In a Steiner system `S(2, r, |V|)`, `|F| * r * (r - 1) = |V| * (|V| - 1)`. -/
theorem steiner_card_mul_eq {r : ℕ} {F : Finset (Finset V)}
    (hS : IsSteiner r F) :
    F.card * (r * (r - 1)) = Fintype.card V * (Fintype.card V - 1) := by
  have hsum : ∑ u : V, (F.filter (fun e => u ∈ e)).card = F.card * r := by
    calc ∑ u : V, (F.filter (fun e => u ∈ e)).card
        = ∑ u : V, ∑ e ∈ F, if u ∈ e then 1 else 0 := sum_congr rfl fun u _ => card_filter _ _
      _ = ∑ e ∈ F, ∑ u : V, if u ∈ e then 1 else 0 := sum_comm
      _ = ∑ e ∈ F, e.card := sum_congr rfl fun e _ => by simp
      _ = ∑ _e ∈ F, r := sum_congr rfl fun e he => hS.1 e he
      _ = F.card * r := by rw [sum_const, smul_eq_mul]
  calc F.card * (r * (r - 1))
      = (F.card * r) * (r - 1) := by ring
    _ = (∑ u : V, (F.filter (fun e => u ∈ e)).card) * (r - 1) := by rw [hsum]
    _ = ∑ u : V, (F.filter (fun e => u ∈ e)).card * (r - 1) := sum_mul _ _ _
    _ = ∑ _u : V, (Fintype.card V - 1) := sum_congr rfl fun u _ => steiner_deg_mul_eq hS u
    _ = Fintype.card V * (Fintype.card V - 1) := by rw [sum_const, card_univ, smul_eq_mul]

end Incidences

/-- Pair coverage supplies the extra condition needed for the Turán reduction. -/
theorem steiner_turan_density {r t : ℕ} (ht : 2 ≤ t) {F : Finset (Finset (Fin t))}
    (hS : IsSteiner r F) (heq : lagrangianDensity r t F = dval r (t - 1)) :
    Tendsto (fun n : ℕ => (turanNumber r n F : ℝ) / (n.choose r : ℝ))
      atTop (𝓝 (dval r (t - 1))) :=
  steiner_turan_density_of_perfection ht hS.2.2 heq

end YanPengLinearPerfection
