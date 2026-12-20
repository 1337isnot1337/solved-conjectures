import Conjectures.YanPengBalanceDefs

namespace YanPengSparsePerfection.Turan
open Finset

variable {q : ℕ} {x y : Fin q → ℕ}

private theorem common_sizes (hq : 0 < q) (hs : ∑ i, x i = ∑ i, y i)
    (hx : ∀ i j, x i ≤ x j+1) (hy : ∀ i j, y i ≤ y j+1) :
    ∃ m : ℕ, (∀ i, m ≤ x i ∧ x i ≤ m+1) ∧ ∀ i, m ≤ y i ∧ y i ≤ m+1 := by
  obtain ⟨a,_,hmin⟩ := exists_min_image (univ : Finset (Fin q)) x ⟨⟨0,hq⟩,mem_univ _⟩
  have lo (i) := hmin i (mem_univ _)
  refine ⟨x a,fun i => ⟨lo i,hx i a⟩,fun i => ⟨?_,?_⟩⟩
  · by_contra! h
    apply hs.symm.not_lt
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,h.trans_le (lo i)⟩
    have := hy j i
    exact le_trans (by omega) (lo j)
  · by_contra! h
    apply hs.not_lt
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,(hx i a).trans_lt h⟩
    have := hy i j
    exact le_trans (hx j a) (by omega)

private theorem high_sizes (x : Fin q → ℕ) (m : ℕ) (hx : ∀ i, m ≤ x i ∧ x i ≤ m+1) :
    ∑ i, x i = q*m + Fintype.card {i // x i = m+1} := by
  calc
    _ = ∑ i, (m + if x i = m+1 then 1 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      have := hx i
      split_ifs <;> omega
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Fintype.card_subtype]
      simp

theorem match_sizes (hq : 0 < q) (hs : ∑ i, x i = ∑ i, y i)
    (hx : ∀ i j, x i ≤ x j+1) (hy : ∀ i j, y i ≤ y j+1) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, y (e i) = x i := by
  classical
  obtain ⟨m,hxm,hym⟩ := common_sizes hq hs hx hy
  rw [high_sizes x m hxm,high_sizes y m hym] at hs
  have hh := Nat.add_left_cancel hs
  let p (i : Fin q) := x i = m+1
  let s (i : Fin q) := y i = m+1
  let u : {i // p i} ≃ {i // s i} := Fintype.equivOfCardEq hh
  let v : {i // ¬p i} ≃ {i // ¬s i} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl p s hh)
  let e := (Equiv.sumCompl p).symm.trans ((u.sumCongr v).trans (Equiv.sumCompl s))
  refine ⟨e,fun i => ?_⟩
  by_cases h : p i
  · have he : e i = (u ⟨i,h⟩).val := by simp [e,Equiv.sumCompl,h]
    rw [he]
    exact (u ⟨i,h⟩).property.trans h.symm
  · have he : e i = (v ⟨i,h⟩).val := by simp [e,Equiv.sumCompl,h]
    rw [he]
    have h' : y (v ⟨i,h⟩).val ≠ m+1 := (v ⟨i,h⟩).property
    have hxi := hxm i
    have := hym (v ⟨i,h⟩).val
    change x i ≠ m+1 at h
    omega

end YanPengSparsePerfection.Turan
