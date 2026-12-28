import Conjectures.SubmaximalMinorsGin.Dimension
import Conjectures.SubmaximalMinorsGin.Facets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Free monomials and the monomials outside the generic initial ideal

We compare two sets of monomials of degree `d` in `n * n` variables: the monomials outside the
explicit ideal in the main theorem, and the free monomials in the entries of the generic matrix.
There is a degree preserving injection of the first set into the second one.
-/

namespace SubmaximalMinorsGin

open Finset

theorem four_le_sq {n : ℕ} (hn : 3 ≤ n) : 4 ≤ n * n := by nlinarith

/-- The index of the variable `Y (k + 1)` for `k < 4`. -/
def idx {n : ℕ} (hn : 3 ≤ n) (k : Fin 4) : Fin (n * n) := ⟨k, k.2.trans_le (four_le_sq hn)⟩

/-- The sum of the exponents of the first three variables. -/
noncomputable def deg3 {n : ℕ} (hn : 3 ≤ n) (ν : Fin (n * n) →₀ ℕ) : ℕ :=
  ν (idx hn 0) + ν (idx hn 1) + ν (idx hn 2)

theorem degree_eq {n : ℕ} (hn : 3 ≤ n) (ν : Fin (n * n) →₀ ℕ) :
    ν.degree = deg3 hn ν + ν (idx hn 3) + ∑ j : Fin (n * n) with 4 ≤ j.1, ν j := by
  classical
  rw [Finsupp.degree_eq_sum,
    ← sum_filter_add_sum_filter_not univ (fun j : Fin (n * n) => 4 ≤ j.1), add_comm]
  congr 1
  have : (univ.filter fun j : Fin (n * n) => ¬ 4 ≤ j.1) = univ.image (idx hn) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, not_le]
    exact ⟨fun h => ⟨⟨j, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
  rw [this, sum_image (f := ν) (g := idx hn) fun i _ j _ h => Fin.ext (by simpa [idx] using h),
    Fin.sum_univ_four, deg3]

/-- The monomials outside the ideal of the main theorem: with `e` the degree in the first three
variables, `e ≤ n - 2` and the exponent of the fourth variable is at most `2 (n - 2 - e)`. -/
def GinStd {n : ℕ} (hn : 3 ≤ n) (ν : Fin (n * n) →₀ ℕ) : Prop :=
  deg3 hn ν ≤ n - 2 ∧ ν (idx hn 3) ≤ 2 * (n - 2 - deg3 hn ν)

variable {n : ℕ}

/-- The number of cells that are not removed. -/
theorem card_not_removed {p q k l : ℕ} (hpk : p ≤ k) (hkq : k < q) (hlq : l < q)
    (hq : q < n) :
    Fintype.card {z : Fin n × Fin n // ¬ Removed p q k l z.1 z.2} =
      Fintype.card {j : Fin (n * n) // 4 ≤ j.1} := by
  classical
  have h1 : (univ.filter fun z : Fin n × Fin n => Removed p q k l z.1 z.2) =
      {(⟨p, by omega⟩, ⟨p, by omega⟩), (⟨q, hq⟩, ⟨q, hq⟩), (⟨k + 1, by omega⟩, ⟨k, by omega⟩),
        (⟨l, by omega⟩, ⟨l + 1, by omega⟩)} := by
    ext ⟨x, y⟩
    rw [mem_filter]
    simp only [mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq, Fin.ext_iff, Removed]
  have h2 : #(univ.filter fun z : Fin n × Fin n => Removed p q k l z.1 z.2) = 4 := by
    rw [h1, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      omega
  have h3 : Fintype.card {z : Fin n × Fin n // ¬ Removed p q k l z.1 z.2} = n * n - 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, h2]
  have h4 : 4 ≤ n * n := by
    have : 2 ≤ n := by omega
    nlinarith
  rw [h3, Fintype.card_subtype]
  have e : (univ.filter fun i : Fin (n * n) => 4 ≤ i.1) =
      univ \ (univ.filter fun i : Fin (n * n) => i.1 < 4) := by ext i; simp
  rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt, min_eq_right h4]

/-- The squarefree part of the image. -/
def core (p q k l x y : ℕ) : ℕ :=
  (if x = y ∧ (x < p ∨ q < x) then 1 else 0) + (if x = y + 1 ∧ p ≤ y ∧ y < k then 1 else 0) +
    if y = x + 1 ∧ p ≤ x ∧ x < l then 1 else 0

theorem core_eq_zero {p q k l x y : ℕ} : core p q k l x y = 0 ↔
    ¬ (x = y ∧ (x < p ∨ q < x)) ∧ ¬ (x = y + 1 ∧ p ≤ y ∧ y < k) ∧
      ¬ (y = x + 1 ∧ p ≤ x ∧ x < l) := by
  unfold core
  constructor
  · intro h
    refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
    all_goals
      rw [ite_eq_left c] at h
      omega
  · rintro ⟨h1, h2, h3⟩
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem core_of_removed {p q k l x y : ℕ} (hpk : p ≤ k) (hkq : k < q) (hpl : p ≤ l) (hlq : l < q)
    (h : Removed p q k l x y) : core p q k l x y = 0 := by
  rw [core_eq_zero]
  unfold Removed at h
  omega

theorem sum_core {p q k l : ℕ} (hpk : p ≤ k) (hkq : k < q) (hlq : l < q)
    (hq : q < n) :
    ∑ z : Fin n × Fin n, core p q k l z.1 z.2 = p + (n - 1 - q) + (k - p) + (l - p) := by
  have h1 : ∑ z : Fin n × Fin n, core p q k l z.1 z.2 =
      ∑ x ∈ range n, ∑ y ∈ range n, core p q k l x y := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range
      (fun x => ∑ y ∈ range n, core p q k l x y)]
    exact sum_congr rfl fun x _ => Fin.sum_univ_eq_sum_range (fun y => core p q k l x y) n
  have ind : ∀ (a b : ℕ), b ≤ n → ∑ y ∈ range n, (if a ≤ y ∧ y < b then 1 else 0) = b - a := by
    intro a b hb
    rw [← card_filter, ← Nat.card_Ico]
    congr 1
    ext y
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have e1 : ∑ x ∈ range n, ∑ y ∈ range n, (if x = y ∧ (x < p ∨ q < x) then 1 else 0) =
      p + (n - 1 - q) := by
    have : ∀ x ∈ range n, ∑ y ∈ range n, (if x = y ∧ (x < p ∨ q < x) then 1 else 0) =
        (if 0 ≤ x ∧ x < p then 1 else 0) + (if q + 1 ≤ x ∧ x < n then 1 else 0) := by
      intro x hx
      rw [sum_eq_single x (fun y _ hy => ite_eq_right fun h => hy h.1.symm)
        fun h => absurd hx h]
      have := mem_range.mp hx
      split_ifs <;> omega
    rw [sum_congr rfl this, sum_add_distrib, ind _ _ (by omega), ind _ _ le_rfl]
    omega
  have e2 : ∑ x ∈ range n, ∑ y ∈ range n, (if x = y + 1 ∧ p ≤ y ∧ y < k then 1 else 0) =
      k - p := by
    rw [sum_comm, ← ind p k (by omega)]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : p ≤ y ∧ y < k
    · rw [sum_eq_single (y + 1) (fun x _ hx => ite_eq_right fun h => hx h.1)
        fun h => absurd (mem_range.mpr (by omega)) h]
      simp [hy]
    · rw [ite_eq_right hy]
      exact sum_eq_zero fun x _ => ite_eq_right fun h => hy h.2
  have e3 : ∑ x ∈ range n, ∑ y ∈ range n, (if y = x + 1 ∧ p ≤ x ∧ x < l then 1 else 0) =
      l - p := by
    rw [← ind p l (by omega)]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : p ≤ x ∧ x < l
    · rw [sum_eq_single (x + 1) (fun y _ hy => ite_eq_right fun h => hy h.1)
        fun h => absurd (mem_range.mpr (by omega)) h]
      simp [hx]
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun y _ => ite_eq_right fun h => hx h.2
  rw [h1]
  simp only [core, sum_add_distrib]
  rw [e1, e2, e3]

/-- The four parameters are determined by the squarefree part and the removed cells. -/
theorem params_injective {p q k l p' q' k' l' : ℕ} (h1 : p ≤ k) (h2 : k < q) (h3 : p ≤ l)
    (h4 : l < q) (h5 : q < n) (h1' : p' ≤ k') (h2' : k' < q') (h3' : p' ≤ l') (h4' : l' < q')
    (h5' : q' < n) (key : ∀ x y, x < n → y < n → Removed p q k l x y → core p' q' k' l' x y = 0)
    (key' : ∀ x y, x < n → y < n → Removed p' q' k' l' x y → core p q k l x y = 0) :
    p = p' ∧ q = q' ∧ k = k' ∧ l = l' := by
  have a1 := (core_eq_zero.mp (key p p (by omega) (by omega) (.inl ⟨rfl, rfl⟩))).1
  have a2 := (core_eq_zero.mp (key q q (by omega) (by omega) (.inr (.inl ⟨rfl, rfl⟩)))).1
  have a3 := (core_eq_zero.mp (key (k + 1) k (by omega) (by omega)
    (.inr (.inr (.inl ⟨rfl, rfl⟩))))).2.1
  have a4 := (core_eq_zero.mp (key l (l + 1) (by omega) (by omega)
    (.inr (.inr (.inr ⟨rfl, rfl⟩))))).2.2
  have b1 := (core_eq_zero.mp (key' p' p' (by omega) (by omega) (.inl ⟨rfl, rfl⟩))).1
  have b2 := (core_eq_zero.mp (key' q' q' (by omega) (by omega) (.inr (.inl ⟨rfl, rfl⟩)))).1
  have b3 := (core_eq_zero.mp (key' (k' + 1) k' (by omega) (by omega)
    (.inr (.inr (.inl ⟨rfl, rfl⟩))))).2.1
  have b4 := (core_eq_zero.mp (key' l' (l' + 1) (by omega) (by omega)
    (.inr (.inr (.inr ⟨rfl, rfl⟩))))).2.2
  clear key key'
  refine ⟨?_, ?_, ?_, ?_⟩
  · clear a2 a3 a4 b2 b3 b4; omega
  · clear a1 a3 a4 b1 b3 b4; omega
  · clear a2 a4 b2 b4; omega
  · clear a2 a3 b2 b3; omega

/-- The four parameters of the image of a monomial. -/
noncomputable def params (hn : 3 ≤ n) (ν : Fin (n * n) →₀ ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (ν (idx hn 0), n - 1 - ν (idx hn 1),
    ν (idx hn 0) + ν (idx hn 2) + (ν (idx hn 3) - (n - 2 - deg3 hn ν)),
    ν (idx hn 0) + min (ν (idx hn 3)) (n - 2 - deg3 hn ν))

theorem params_spec (hn : 3 ≤ n) {ν : Fin (n * n) →₀ ℕ} (h : GinStd hn ν) {p q k l : ℕ}
    (hp : params hn ν = (p, q, k, l)) : p ≤ k ∧ k < q ∧ p ≤ l ∧ l < q ∧ q < n ∧
      p + (n - 1 - q) + (k - p) + (l - p) = deg3 hn ν + ν (idx hn 3) := by
  obtain ⟨h1, h2⟩ := h
  simp only [params, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
  unfold deg3 at *
  omega

/-- There are at least as many free monomials of degree `d` as monomials of degree `d` outside the
ideal of the main theorem. -/
theorem card_ginStd_le (hn : 3 ≤ n) (d : ℕ) [DecidablePred (GinStd hn)]
    [DecidablePred (Free n)] :
    #((mons (Fin (n * n)) d).filter (GinStd hn)) ≤ #((mons (Fin n × Fin n) d).filter (Free n)) := by
  classical
  -- bijections between the cells that are not removed and the last variables
  have hbij : ∀ P : ℕ × ℕ × ℕ × ℕ, ∃ g : Fin n × Fin n → Fin (n * n),
      P.1 ≤ P.2.2.1 ∧ P.2.2.1 < P.2.1 ∧ P.1 ≤ P.2.2.2 ∧ P.2.2.2 < P.2.1 ∧ P.2.1 < n →
      ∃ e : {z : Fin n × Fin n // ¬ Removed P.1 P.2.1 P.2.2.1 P.2.2.2 z.1 z.2} ≃
        {j : Fin (n * n) // 4 ≤ j.1}, ∀ z, g z.1 = (e z).1 := by
    intro P
    by_cases h : P.1 ≤ P.2.2.1 ∧ P.2.2.1 < P.2.1 ∧ P.1 ≤ P.2.2.2 ∧ P.2.2.2 < P.2.1 ∧ P.2.1 < n
    · let e := Fintype.equivOfCardEq (card_not_removed h.1 h.2.1 h.2.2.2.1 h.2.2.2.2)
      refine ⟨fun z => if hz : ¬ Removed P.1 P.2.1 P.2.2.1 P.2.2.2 z.1 z.2 then
        (e ⟨z, hz⟩).1 else idx hn 0, fun _ => ⟨e, fun z => ?_⟩⟩
      exact dite_eq_left z.2
    · exact ⟨fun _ => idx hn 0, fun hc => absurd hc h⟩
  choose g hg using hbij
  let F : (Fin (n * n) →₀ ℕ) → (Fin n × Fin n →₀ ℕ) := fun ν =>
    Finsupp.equivFunOnFinite.symm fun z =>
      core (params hn ν).1 (params hn ν).2.1 (params hn ν).2.2.1 (params hn ν).2.2.2 z.1 z.2 +
        if Removed (params hn ν).1 (params hn ν).2.1 (params hn ν).2.2.1 (params hn ν).2.2.2
          z.1 z.2 then 0 else ν (g (params hn ν) z)
  have hF : ∀ ν p q k l, params hn ν = (p, q, k, l) → ∀ x y : Fin n, F ν (x, y) =
      core p q k l x y + if Removed p q k l x y then 0 else ν (g (p, q, k, l) (x, y)) := by
    intro ν p q k l h x y
    simp only [F, Finsupp.equivFunOnFinite_symm_apply_apply, h]
  refine card_le_card_of_injOn F (fun ν hν => ?_) fun ν hν ν' hν' hνν' => ?_
  · obtain ⟨hd, hs⟩ := mem_filter.mp hν
    rw [mem_mons] at hd
    obtain ⟨p, q, k, l, hP⟩ : ∃ p q k l, params hn ν = (p, q, k, l) := ⟨_, _, _, _, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := params_spec hn hs hP
    refine mem_filter.mpr ⟨mem_mons.mpr ?_, p, q, k, l, h1, h2, h3, h4, h5, fun x y hr => ?_⟩
    · obtain ⟨e, he⟩ := hg (p, q, k, l) ⟨h1, h2, h3, h4, h5⟩
      have h7 : ∑ z : Fin n × Fin n,
          (if Removed p q k l z.1 z.2 then 0 else ν (g (p, q, k, l) z)) =
          ∑ j : Fin (n * n) with 4 ≤ j.1, ν j := by
        have h8 : ∑ z : Fin n × Fin n,
            (if Removed p q k l z.1 z.2 then 0 else ν (g (p, q, k, l) z)) =
            ∑ z : Fin n × Fin n with ¬ Removed p q k l z.1 z.2, ν (g (p, q, k, l) z) := by
          rw [sum_filter]
          exact sum_congr rfl fun z _ => (ite_not _ _ _).symm
        rw [h8, sum_subtype (p := fun z : Fin n × Fin n => ¬ Removed p q k l z.1 z.2) _
          (fun z => by rw [mem_filter]; simp), sum_subtype (p := fun j : Fin (n * n) => 4 ≤ j.1) _
          (fun j => by rw [mem_filter]; simp)]
        exact Fintype.sum_equiv e _ _ fun z => by rw [he z]
      rw [Finsupp.degree_eq_sum, sum_congr rfl fun z _ => hF ν p q k l hP z.1 z.2,
        sum_add_distrib, sum_core h1 h2 h4 h5, h7, h6, ← degree_eq hn, hd]
    · rw [hF ν p q k l hP, ite_eq_left hr, add_zero, core_of_removed h1 h2 h3 h4 hr]
  · obtain ⟨-, hs⟩ := mem_filter.mp hν
    obtain ⟨-, hs'⟩ := mem_filter.mp hν'
    obtain ⟨p, q, k, l, hP⟩ : ∃ p q k l, params hn ν = (p, q, k, l) := ⟨_, _, _, _, rfl⟩
    obtain ⟨p', q', k', l', hP'⟩ : ∃ p q k l, params hn ν' = (p, q, k, l) := ⟨_, _, _, _, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := params_spec hn hs hP
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := params_spec hn hs' hP'
    have hEq : ∀ x y : Fin n,
        (core p q k l x y + if Removed p q k l x y then 0 else ν (g (p, q, k, l) (x, y))) =
        core p' q' k' l' x y +
          if Removed p' q' k' l' x y then 0 else ν' (g (p', q', k', l') (x, y)) := by
      intro x y
      rw [← hF ν p q k l hP, ← hF ν' p' q' k' l' hP', hνν']
    have key : ∀ x y, x < n → y < n → Removed p q k l x y → core p' q' k' l' x y = 0 := by
      intro x y hx hy hr
      have := hEq ⟨x, hx⟩ ⟨y, hy⟩
      rw [ite_eq_left hr, core_of_removed h1 h2 h3 h4 hr] at this
      exact (Nat.add_eq_zero_iff.mp this.symm).1
    have key' : ∀ x y, x < n → y < n → Removed p' q' k' l' x y → core p q k l x y = 0 := by
      intro x y hx hy hr
      have := hEq ⟨x, hx⟩ ⟨y, hy⟩
      rw [ite_eq_left (c := Removed p' q' k' l' x y) hr, core_of_removed h1' h2' h3' h4' hr] at this
      exact (Nat.add_eq_zero_iff.mp this).1
    obtain ⟨rfl, rfl, rfl, rfl⟩ : p = p' ∧ q = q' ∧ k = k' ∧ l = l' := by
      exact params_injective h1 h2 h3 h4 h5 h1' h2' h3' h4' h5' key key'
    have hfour : ν (idx hn 0) = ν' (idx hn 0) ∧ ν (idx hn 1) = ν' (idx hn 1) ∧
        ν (idx hn 2) = ν' (idx hn 2) ∧ ν (idx hn 3) = ν' (idx hn 3) := by
      obtain ⟨a1, a2⟩ := hs
      obtain ⟨a3, a4⟩ := hs'
      rw [← hP'] at hP
      simp only [params, Prod.mk.injEq] at hP
      unfold deg3 at *
      omega
    ext j
    by_cases hj : 4 ≤ j.1
    · obtain ⟨e, he⟩ := hg (p, q, k, l) ⟨h1, h2, h3, h4, h5⟩
      have := hEq (e.symm ⟨j, hj⟩).1.1 (e.symm ⟨j, hj⟩).1.2
      rw [ite_eq_right (e.symm ⟨j, hj⟩).2, ite_eq_right (e.symm ⟨j, hj⟩).2] at this
      have h7 := he (e.symm ⟨j, hj⟩)
      rw [e.apply_symm_apply] at h7
      rw [Prod.mk.eta, h7] at this
      exact Nat.add_left_cancel this
    · have : j = idx hn ⟨j, by omega⟩ := rfl
      rw [this]
      generalize (⟨j, by omega⟩ : Fin 4) = i
      fin_cases i
      · exact hfour.1
      · exact hfour.2.1
      · exact hfour.2.2.1
      · exact hfour.2.2.2

end SubmaximalMinorsGin
