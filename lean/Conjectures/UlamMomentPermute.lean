import Conjectures.UlamPairPartite

/-! Simultaneous permutation of three coordinates on a partite family. -/

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

open UnavoidablePartite UnavoidableBranching

private theorem match_values {E : Type} (a b : E → Fin n)
    (h : ∀ e f, a e = a f ↔ b e = b f) : ∃ p : Equiv.Perm (Fin n), ∀ e, p (a e) = b e := by
  let D := Set.range a
  choose s hs using fun x : ↥D => (show ∃ e, a e = x.val from x.property)
  have hi : Injective (fun x : ↥D => b (s x)) := by
    intro x y eq
    exact Subtype.ext ((hs x).symm.trans (((h _ _).mpr eq).trans (hs y)))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val _ Subtype.val_injective hi
  refine ⟨p,fun e => ?_⟩
  let x : ↥D := ⟨a e,e,rfl⟩
  exact (hp x).trans ((h _ e).mp (hs x))

private theorem edge_apply {V : Type} (a b : Fin 3 → V) (p : Equiv.Perm V)
    (hp : ∀ i, p (a i) = b i) : (edge a).map p.toEmbedding = edge b := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨i,mem_univ _,(hp i).symm⟩
  intro hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_map.mpr ⟨a i,mem_image_of_mem _ (mem_univ _),hp i⟩

theorem map_coordinates {E : Type} {S T : Finset (Fin 3 → Fin n)}
    (ps : Partite S) (pt : Partite T)
    (a b : E → Fin 3 → Fin n) (ha : ∀ e, a e ∈ S) (hb : ∀ e, b e ∈ T)
    (h : ∀ e f i, a e i = a f i ↔ b e i = b f i) :
    ∃ p : Equiv.Perm (Fin n), ∀ e, (edge (a e)).map p.toEmbedding = edge (b e) := by
  have eq (e f : E × Fin 3) : a e.1 e.2 = a f.1 f.2 ↔ b e.1 e.2 = b f.1 f.2 := by
    by_cases ne : e.2 = f.2
    · rw [ne,h]
    exact iff_of_false (fun x => ne (ps _ (ha _) _ (ha _) _ _ x))
      (fun x => ne (pt _ (hb _) _ (hb _) _ _ x))
  obtain ⟨p,hp⟩ := match_values (fun e : E × Fin 3 => a e.1 e.2) (fun e => b e.1 e.2) eq
  exact ⟨p, fun e => edge_apply _ _ _ (fun i => hp (e,i))⟩

end
end Ulam.Moment
