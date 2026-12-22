import Conjectures.PCFMaskTail

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [DecidableEq V] {B : Finset (Finset V)} {P : V → W → Finset C}
  {ω : V → W} {F : Finset (Witness V)} {T : Finset V} {ε : ℝ}

theorem mask_cover (B : Finset (Finset V)) (P : V → W → Finset C) (ω : V → W) :
    ∃ F ∈ pack (full B) feet (hit P) ω, ∀ t ∈ full B, hit P t ω →
      ∃ x ∈ feet t, x ∈ F.biUnion feet := by
  have ne : (pack (full B) feet (hit P) ω).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,by simp⟩⟩
    intro i hi
    simp at hi
  obtain ⟨F,m,mx⟩ := exists_max_image _ card ne
  refine ⟨F,m,?_⟩
  intro t ht h
  by_contra! hn
  have out (s) (hs : s ∈ F) : Disjoint (feet t) (feet s) :=
    disjoint_left.mpr fun x e g => hn x e (mem_biUnion.mpr ⟨s,hs,g⟩)
  have nt : t ∉ F := fun f => disjoint_left.mp (out t f)
    (show t.1.1 ∈ feet t by simp [feet]) (by simp [feet])
  obtain ⟨s,d,p⟩ := mem_filter.mp m
  have f : insert t F ∈ pack (full B) feet (hit P) ω := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht (mem_powerset.mp s)),?_,
      by rw [forall_mem_insert]; exact ⟨h,p⟩⟩
    intro i hi j hj ne'
    rcases mem_insert.mp hi with ei|hi
    · subst i
      exact out j ((mem_insert.mp hj).resolve_left (Ne.symm ne'))
    rcases mem_insert.mp hj with ej|hj
    · subst j
      exact (out _ hi).symm
    · exact d hi hj ne'
  have l := mx _ f
  simp [card_insert_of_notMem nt] at l

theorem cover_size (h : F ∈ pack (full B) feet (hit P) ω) (g : ¬ overload B P T ε ω) :
    ((T ∩ F.biUnion feet).card:ℝ) ≤ 4*ε*T.card := by
  obtain ⟨s,d,p⟩ := mem_filter.mp h
  let G := F.filter fun t => ∃ x ∈ T, x ∈ feet t
  have sub : G ⊆ F := filter_subset _ _
  have m : G ∈ pack (along B T) feet (hit P) ω := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,fun _ ha _ hb => d (sub ha) (sub hb),
      fun i hi => p i (sub hi)⟩
    exact fun _ e => mem_filter.mpr ⟨mem_powerset.mp s (sub e),(mem_filter.mp e).2⟩
  have l : (G.card:ℝ) ≤ ε*T.card := le_of_not_gt fun e => g ⟨G,m,e⟩
  have a : T ∩ F.biUnion feet ⊆ G.biUnion feet := by
    intro x hx
    obtain ⟨t,ht,b⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,x,(mem_inter.mp hx).1,b⟩,b⟩
  have b := ((card_le_card a).trans card_biUnion_le).trans (sum_le_sum (fun t _ => feet_size t))
  simp only [sum_const,smul_eq_mul] at b
  have c : ((T ∩ F.biUnion feet).card:ℝ) ≤ G.card * (4:ℝ) := by exact_mod_cast b
  linarith

end
end PCF
