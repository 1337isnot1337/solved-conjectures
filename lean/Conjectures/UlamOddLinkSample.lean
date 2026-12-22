import Conjectures.UlamOddSamples
import Conjectures.UlamOddWitness

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem sample (eq : arity d = h+q) (ta : Uniform (arity d) A) (ha : m ≤ A.card)
    (conf : Confined A h s) (hh : h ≤ n) (hs : s ≤ n) (hu : 0 < u)
    (ht : 0 < (n-h).choose q) (hm : 2*m ≤ (n-h).choose q)
    (space : (n:ℝ)^s < exp (u*z)) (mean : 3*(s:ℝ)^q*(2*m/((n-h).choose q:ℝ))*exp z ≤ u) :
    Witness d n m u := by
  obtain ⟨P,_,c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := h)
    (by simpa only [card_univ,Fintype.card_fin] using hh)
  obtain ⟨B,tb,sb,key,small⟩ := link_tail c hs hu ht hm space mean
  refine thin ta (eq.symm ▸ tb) ha sb.ge ?_
  intro F p l hp hl
  let a := l.symm.trans p
  obtain ⟨J,size,g⟩ := conf (P.map a.toEmbedding) (by rwa [card_map])
  let U := J.map a.symm.toEmbedding
  have sub : F.image (fun e => e.map l.toEmbedding) ⊆ B := image_subset_iff.mpr hl
  have f := small U (by unfold U; rwa [card_map]) _ sub
  rw [card_image_of_injective _ (Finset.map_injective l.toEmbedding)] at f
  apply f
  intro a' h'
  obtain ⟨e,he,rfl⟩ := mem_image.mp h'
  have cp : P.map a.toEmbedding ⊆ e.map p.toEmbedding := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp (key _ (hl e he) hv)
    exact mem_map.mpr ⟨w,hw,by simp [a]⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
  exact mem_map.mpr ⟨p v,g _ (hp e he) cp (mem_map.mpr ⟨v,hv,rfl⟩),by simp [a]⟩

end
end Ulam.Odd.Construction
