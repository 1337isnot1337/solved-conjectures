import Conjectures.YanPengCoreBuild

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

variable {D : Finset (Finset (Fin t))} {d : Finset (Fin t) → Finset V}
  {p : Finset (Fin t)}

theorem Chosen.finish (u : IsUniform r G) (onU : On G U) (core : Core F G φ)
    (h : Chosen G φ D d) (sub : D ⊆ missing F)
    (rest : ∀ i j, i ≠ j → {i,j} ∈ missing F → {i,j} ∉ D →
      Strong r t U.card G (φ i) (φ j)) : Extended F G := by
  suffices a : ∀ n : ℕ, ∀ E : Finset (Finset (Fin t)), ∀ a : Finset (Fin t) → Finset V,
      D ⊆ E → E ⊆ missing F → Chosen G φ E a → (missing F \ E).card ≤ n →
      Extended F G by
    exact a _ _ _ Subset.rfl sub h le_rfl
  intro n
  induction n with
  | zero =>
    intro E a _ m g he
    have e := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero he))
    exact ⟨φ,core,a,(m.antisymm e) ▸ g⟩
  | succ n ih =>
    intro E a old m g he
    by_cases mm : missing F ⊆ E
    · exact ⟨φ,core,a,(m.antisymm mm) ▸ g⟩
    obtain ⟨p,hp,ne⟩ := not_subset.mp mm
    obtain ⟨i,j,ij,rfl⟩ := missing_pair hp
    obtain ⟨b,gb⟩ := g.step u onU m core ij ne (rest i j ij hp fun e => ne (old e))
    refine ih _ b (old.trans (subset_insert _ _)) (insert_subset hp m) gb ?_
    have w : missing F \ insert {i,j} E = (missing F \ E).erase {i,j} := by
      ext x
      simp [and_left_comm,and_comm,and_assoc]
    rw [w,card_erase_of_mem (mem_sdiff.mpr ⟨hp,ne⟩)]
    omega

theorem extend_all (u : IsUniform r G) (onU : On G U) (core : Core F G φ)
    (s : ∀ i j, i ≠ j → Strong r t U.card G (φ i) (φ j)) : Extended F G := by
  have h : Chosen G φ ∅ (fun _ => ∅) := by
    refine ⟨by simp,?_⟩
    intro i hi
    simp at hi
  exact h.finish u onU core (empty_subset _) fun i j ne _ _ => s i j ne

theorem extend_one (u : IsUniform r G) (onU : On G U) (core : Core F G φ)
    {a b : Fin t} (hab : ({a,b} : Finset _) ∈ missing F) (he : e ∈ G)
    (over : e ∩ univ.image φ = ({a,b} : Finset _).image φ)
    (s : ∀ i j, i ≠ j → ({i,j} : Finset _) ≠ {a,b} →
      Strong r t U.card G (φ i) (φ j)) : Extended F G := by
  have h : Chosen G φ {{a,b}} (fun _ => e) := by
    constructor
    · simpa using And.intro he over
    intro i hi j hj ne
    exact False.elim (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm))
  exact h.finish u onU core (singleton_subset_iff.mpr hab)
    fun i j ne _ n => s i j ne (fun e => n (mem_singleton.mpr e))

end
end YanPengSparsePerfection.Turan
