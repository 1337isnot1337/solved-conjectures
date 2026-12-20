import Conjectures.PCFMask

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

def incidents (x : V) (S : Finset V) := ({x} ×ˢ S) ∪ (S ×ˢ {x})

def touching (S : Finset V) (x : V) : Finset (Witness V) :=
  (incidents x S ×ˢ (S ×ˢ S)) ∪ ((S ×ˢ S) ×ˢ incidents x S)

def full (B : Finset (Finset V)) :=
  (B.biUnion fun S => (S ×ˢ S) ×ˢ (S ×ˢ S)).filter Distinct

def along (B : Finset (Finset V)) (T : Finset V) :=
  (full B).filter fun t => ∃ x ∈ T, x ∈ feet t

theorem mem_full {t : Witness V} {B : Finset (Finset V)} :
    t ∈ full B ↔ (∃ S ∈ B, feet t ⊆ S) ∧ Distinct t := by
  simp [full,feet,subset_iff,and_assoc]

theorem touching_size (S : Finset V) (x : V) :
    (touching S x).card ≤ 4*S.card^3 := by
  have a : (incidents x S).card ≤ 2*S.card := by
    refine (card_union_le _ _).trans ?_
    simp [two_mul]
  refine (card_union_le _ _).trans ?_
  simp only [card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_left _ a)).trans_eq
    (by ring)

theorem touching_mem {S : Finset V} {t : Witness V} {x : V} (m : x ∈ feet t) (h : feet t ⊆ S) :
    t ∈ touching S x := by
  have a : t.1.1 ∈ S := h (by simp [feet])
  have b : t.1.2 ∈ S := h (by simp [feet])
  have c : t.2.1 ∈ S := h (by simp [feet])
  have d : t.2.2 ∈ S := h (by simp [feet])
  rcases mem_feet.mp m with rfl|rfl|rfl|rfl <;> simp only [touching,incidents,mem_union,mem_product,mem_singleton,a,b,c,d,true_and,and_true,or_true,true_or]

theorem along_size {B : Finset (Finset V)} {L M : ℕ}
    (small : ∀ S ∈ B, S.card ≤ L) (inc : ∀ x, (incidence B x).card ≤ M)
    (T : Finset V) : (along B T).card ≤ T.card * (M * (4*L^3)) := by
  have sub : along B T ⊆ T.biUnion (fun x =>
      (incidence B x).biUnion fun S => touching S x) := by
    intro t ht
    obtain ⟨h,x,hx,m⟩ := mem_filter.mp ht
    obtain ⟨S,hS,hs⟩ := (mem_full.mp h).1
    exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,hs m⟩,touching_mem m hs⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => M*(4*L^3)) ?_).trans_eq (by simp)
  intro x _
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 4*L^3) ?_).trans ?_)
  · intro S hS
    exact (touching_size S x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (small S (mem_filter.mp hS).1) _))
  simpa using Nat.mul_le_mul_right (4*L^3) (inc x)

end
end PCF
