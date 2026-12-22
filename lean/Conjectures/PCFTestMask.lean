import Conjectures.PCFTestNear

/-! The singleton, hole and unused-mask bounds only inspect the
test itself. Every witness for overload is within one near step. -/

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}

omit [Fintype C] in
theorem Sufficient.transfer {P : V → W → Finset C} {u v : V → W}
    {f g : V → Option C} {ε : ℝ} (h : Sufficient P u f S ε)
    (eq : ∀ x ∈ S, u x = v x) (valid : ∀ x ∈ S, f x = g x) : Sufficient P v g S ε := by
  have a : PCF.singles f S = PCF.singles g S := by
    ext x
    simp only [PCF.singles,mem_filter]
    refine and_congr_right fun hx => ?_
    refine and_congr (by rw [valid _ hx]) (forall_congr' fun y => forall_congr' fun hy => ?_)
    rw [valid _ hx,valid _ hy]
  have b : PCF.holes f S = PCF.holes g S := by
    refine filter_congr fun x hx => ?_
    rw [valid _ hx]
  have c : S ∩ outOfMask P u f = S ∩ outOfMask P v g := by
    ext x
    by_cases hx : x ∈ S
    · simp only [mem_inter,outOfMask,mem_filter,valid _ hx,eq _ hx]
    simp [hx]
  exact ⟨by rw [← a]; exact h.singles,by rw [← b]; exact h.holes,by rw [← c]; exact h.unused⟩

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem overload_reads (N : V → Finset V) (B : Finset (Finset V)) (S : Finset V)
    (P : V → W → Finset C) (ε : ℝ) : Reads (near N B S) (overload B P S ε) := by
  refine packed_local _ _ _ (fun _ _ => hit_local _ _) ?_ _
  intro t ht y hy
  obtain ⟨m,x,hx,hxt⟩ := mem_filter.mp ht
  obtain ⟨Z,hZ,sub⟩ := (mem_full.mp m).1
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,
    mem_biUnion.mpr ⟨Z,mem_filter.mpr ⟨hZ,sub hxt⟩,sub hy⟩⟩)

end
end PCF
