import Conjectures.YanPengCoreCount

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

theorem sum_degree (u : IsUniform r G) (onU : On G U) :
    ∑ x ∈ U, degree G x = G.card * r := by
  calc
    _ = ∑ x ∈ U, ∑ e ∈ G, if x ∈ e then (1:ℕ) else 0 := by
      simp only [degree,star,← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ = ∑ _ ∈ G, r := by
      rw [sum_comm]
      refine sum_congr rfl fun e h => ?_
      have eq : U.filter (· ∈ e) = e := by
        ext x
        exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨onU e h a,a⟩⟩
      rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,u e h]
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem small_degree (u : IsUniform r F) (ht : 0 < t) :
    ∃ a, degree F a * t ≤ F.card * r := by
  have s := sum_degree u (U := univ) (fun _ _ => subset_univ _)
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset (Fin t)) (degree F)
    ⟨⟨0,ht⟩,mem_univ _⟩
  refine ⟨a,?_⟩
  have h := sum_le_sum (s:=univ) ha
  simpa only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,s,mul_comm] using h

theorem missing_of_degree (u : IsUniform r F) {a : Fin t}
    (low : degree F a * r < t-1) : ∃ b, ({a,b} : Finset _) ∈ missing F := by
  let N := (star F a).biUnion id
  have few : N.card ≤ degree F a * r := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _ ∈ star F a, r := sum_congr rfl fun e he => u e (mem_star.mp he).1
      _ ≤ degree F a * r := by rw [degree,sum_const,smul_eq_mul]
  have ns : ¬ (univ.erase a) ⊆ N := by
    intro h
    have h' := card_le_card h
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h'
    exact (not_le.mpr low) (h'.trans few)
  obtain ⟨b,hb,hn⟩ := not_subset.mp ns
  have ne := (mem_erase.mp hb).1.symm
  refine ⟨b,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩,?_⟩⟩
  rintro ⟨e,he,ab⟩
  exact hn (mem_biUnion.mpr ⟨e,mem_star.mpr ⟨he,ab (by simp)⟩,ab (by simp)⟩)

end
end YanPengSparsePerfection.Turan
