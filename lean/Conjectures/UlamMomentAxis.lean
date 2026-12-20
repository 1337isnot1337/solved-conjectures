import Conjectures.UlamMomentRaw

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {x y z : I → Fin n}

def agrees (x y : I → Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  σ ∘ x = y

omit [Fintype I] in
theorem agrees_target {σ : Equiv.Perm (Fin n)} (h : Injective x) (e : agrees x y σ) :
    Injective y := e ▸ σ.injective.comp h

theorem agrees_eq (x : I → Fin n) (hy : Injective y) (hz : Injective z) :
    prob (agrees x y) = prob (agrees x z) := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair y z hy hz
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun q => q.trans p,fun q => q.trans p.symm,fun q => by ext; simp,
      fun q => by ext; simp⟩
  have eq : agrees x y = (fun q => agrees x z (e q)) := by
    funext q
    apply propext
    constructor
    · intro h
      funext i
      change p (q (x i)) = z i
      exact (congrArg p (congrFun h i)).trans (hp i)
    intro h
    funext i
    exact p.injective ((congrFun h i).trans (hp i).symm)
  rw [eq]
  exact prob_equiv e _

theorem agrees_mass (x : I → Fin n) : ∑ y, prob (agrees x y) = 1 := by
  unfold prob
  rw [← avg_sum]
  refine Eq.trans ?_ (avg_const (S:=Equiv.Perm (Fin n)) 1)
  congr 1
  funext σ
  rw [sum_eq_single_of_mem (σ ∘ x) (mem_univ _)]
  · exact ite_eq_left rfl
  intro y _ ne
  exact ite_eq_right (fun e => ne (Eq.symm e))

theorem agrees_count (hx : Injective x) (hy : Injective y) :
    (((univ.filter (Injective : (I → Fin n) → Prop)).card:ℝ) * prob (agrees x y)) = 1 := by
  rw [← agrees_mass x]
  let S := univ.filter (Injective : (I → Fin n) → Prop)
  have e : (∑ z ∈ S, prob (agrees x z)) = ∑ _ ∈ S, prob (agrees x y) :=
    sum_congr rfl fun _ h => agrees_eq x (mem_filter.mp h).2 hy
  rw [sum_const,nsmul_eq_mul] at e
  refine Eq.trans e.symm ?_
  apply sum_subset (subset_univ S)
  intro z _ ne
  have no (σ) : ¬agrees x z σ :=
    fun h => ne (mem_filter.mpr ⟨mem_univ _,agrees_target hx h⟩)
  simp [prob,no,avg_const]

theorem agrees_low (hx : Injective x) (hy : Injective y) :
    1 ≤ (n:ℝ)^Fintype.card I * prob (agrees x y) := by
  have q := card_filter_le univ (Injective : (I → Fin n) → Prop)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at q
  rw [← agrees_count hx hy]
  refine mul_le_mul_of_nonneg_right ?_ (prob_nonneg _)
  exact_mod_cast q

end
end Ulam.Moment
