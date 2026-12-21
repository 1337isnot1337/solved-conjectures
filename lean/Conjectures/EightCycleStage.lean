import Conjectures.EightCycleRouter

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable {d₀ N₀ δ ℓ : ℝ}

theorem anchors (hz : ∀ b ∈ B, ¬bad G A z b) (hs : S ⊆ B)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬bad G A a b) :
    ∀ a ∈ insert z S, ∀ b ∈ insert z S, a ≠ b → ¬bad G A a b := by
  intro a h1 b h2 he
  rcases mem_insert.mp h1 with rfl | ha <;> rcases mem_insert.mp h2 with rfl | hb
  · exact (he rfl).elim
  · exact hz _ (hs hb)
  · exact fun h => hz _ (hs ha) (bad_symm _ _ h)
  · exact hd _ ha _ hb he

variable [Fintype α]

theorem stage {T : Finset α} (j : Sides G A T d₀) (hw : w ∈ A)
    (h : Clean (bad G A) (nbr G T w) B z δ d₀) (hℓ : 2 ≤ ℓ)
    (hδ : 0 < δ) :
    ∃ H ≤ G, Bipartite H ∧ Ordinary H ∧ Incident H ∧
      ℓ * vol G (heavy G A B w ℓ) B ≤ (ℓ+δ) * edges H := by
  have hl : 0 ≤ ℓ := by linarith only [hℓ]
  obtain ⟨S,hs,hd,he⟩ := select (X:=nbr G B) (P:=heavy G A B w ℓ)
    bad_symm hδ.le hl h.few (fun _ _ => filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
  have ha : Disjoint A B := j.sep.mono_right (h.sub.trans (filter_subset _ _))
  have hr := routed ha hw (fun _ hb => (mem_nbr.mp (h.sub hb)).2)
    (insert_subset h.pin hs) (mem_insert_self _ _) h.clear (anchors h.clear hs hd)
  refine ⟨_,cut_le G _ _,cut_bipartite G hr.separate,hr.ordinary,hr.incident,he.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hl hδ.le)
  exact (keep_weight G A B w z S hℓ).trans (cut_edges G hr.separate)

theorem extract_weight {T : Finset α} (j : Sides G A T d₀)
    (hℓ : 2 ≤ ℓ) (hδ : 0 < δ) (hs : δ ≤ d₀/8) (hc : 2 * (Fintype.card α : ℝ) ≤ δ*(d₀/2))
    (hwgt : d₀^2/4 + Fintype.card α * ℓ ≤ (3*d₀/8)*(d₀-1)) (hd : 4 ≤ d₀) :
    ∃ H ≤ G, Bipartite H ∧ Ordinary H ∧ Incident H ∧
      ℓ * (d₀^2/4) ≤ (ℓ + δ) * edges H := by
  obtain ⟨w,hw,hm⟩ := low_cost j
  obtain ⟨B,z,h⟩ := clean (R:=bad G A) (X:=nbr G T w)
    (fun _ h => h.1 rfl) (j.left w hw) (hm.trans hc) hδ hs
  obtain ⟨H,hh,hb,ho,hi,he⟩ := stage j hw h hℓ hδ
  refine ⟨H,hh,hb,ho,hi,le_trans ?_ he⟩
  have hl : 0 ≤ ℓ := by linarith only [hℓ]
  have hm' := mass (G:=G) (B:=B) (A:=A) (d₀:=d₀) w hl
    (fun b hb => j.right b (mem_nbr.mp (h.sub hb)).1)
  have ht := mul_le_mul_of_nonneg_right h.large (show 0 ≤ d₀-1 by linarith only [hd])
  exact mul_le_mul_of_nonneg_left (by linarith only [hwgt,ht,hm']) hl

end
end EightCycle
