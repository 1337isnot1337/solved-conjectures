import Conjectures.GraphicalDistFamily.Clique
import Conjectures.GraphicalDistFamily.Count
import Conjectures.GraphicalDistPolynomial

/-! The 71-vertex graph and its graphical dist polynomial. -/

namespace GraphicalDistFamily

open Polynomial

/-- The edges of the 71-vertex graph, written with `a < b`. The core has hubs 42 and
43 with pages 2 to 21 and 22 to 41. The clique consists of 0 and 44 to 52, and the
vertices 53 to 70 are joined to the whole clique. -/
def witnessEdge (a b : ℕ) : Prop :=
  (a=0 ∧ (b=1 ∨ (2 ≤ b ∧ b ≤ 43) ∨ 44 ≤ b)) ∨
  (a=1 ∧ (b=42 ∨ b=43)) ∨
  (2 ≤ a ∧ a < 22 ∧ b=42) ∨ (22 ≤ a ∧ a < 42 ∧ b=43) ∨
  (44 ≤ a ∧ a ≤ 52 ∧ a < b)

/-- The 71-vertex graph. -/
def witness : SimpleGraph (Fin 71) where
  Adj u v := u ≠ v ∧ witnessEdge (min u.val v.val) (max u.val v.val)
  symm := ⟨by intro u v h; simpa only [ne_comm, min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem witnessEdge_lt {a b : ℕ} (h : witnessEdge a b) : a < b := by
  unfold witnessEdge at h
  omega

theorem witness_adj (u v : Fin 71) :
    witness.Adj u v ↔ witnessEdge u.val v.val ∨ witnessEdge v.val u.val := by
  change (u ≠ v ∧ witnessEdge (min u.val v.val) (max u.val v.val)) ↔ _
  constructor
  · rintro ⟨-,h⟩
    rcases le_total u.val v.val with l | l
    · rw [min_eq_left l, max_eq_right l] at h; exact Or.inl h
    · rw [min_eq_right l, max_eq_left l] at h; exact Or.inr h
  · rintro (h | h)
    · have l := witnessEdge_lt h
      rw [min_eq_left l.le, max_eq_right l.le]
      exact ⟨fun e => l.ne (congrArg Fin.val e), h⟩
    · have l := witnessEdge_lt h
      rw [min_eq_right l.le, max_eq_left l.le]
      exact ⟨fun e => l.ne' (congrArg Fin.val e), h⟩

/-! ### The two parts -/

/-- Twenty pages at each hub. -/
abbrev twenty : Fin 2 → ℕ := fun _ => 20

/-- The label of a core vertex. -/
def coreLabel : Core 2 twenty → ℕ
  | .u => 0
  | .v => 1
  | .y i j => 2 + 20*i.val + j.val
  | .h i => 42 + i.val

theorem coreLabel_lt (x : Core 2 twenty) : coreLabel x < 44 := by
  rcases x with _|_|⟨i,j⟩|i
  · simp [coreLabel]
  · simp [coreLabel]
  · have hi : i.val < 2 := i.isLt
    have hj : j.val < 20 := j.isLt
    simp only [coreLabel]; omega
  · have hi : i.val < 2 := i.isLt
    simp only [coreLabel]; omega

/-- The label of a vertex of the clique part. -/
def cliqueLabel (k : ℕ) : ℕ := if k = 0 then 0 else 43 + k

/-- The core inside the 71-vertex graph. -/
def coreIn (x : Core 2 twenty) : Fin 71 := ⟨coreLabel x, (coreLabel_lt x).trans (by norm_num)⟩

/-- The clique part inside the 71-vertex graph. -/
def cliqueIn (k : Fin 28) : Fin 71 :=
  ⟨cliqueLabel k.val, by have := k.isLt; unfold cliqueLabel; split_ifs <;> omega⟩

theorem coreIn_strictMono : StrictMono coreIn := by
  intro a b h
  rw [Fin.lt_def]
  change coreLabel a < coreLabel b
  rw [Core.lt_iff] at h
  rcases a with _|_|⟨i,j⟩|i <;> rcases b with _|_|⟨i',j'⟩|i' <;>
    simp only [Core.key, Prod.Lex.toLex_lt_toLex, coreLabel] at h ⊢
  all_goals try have hi : i.val < 2 := i.isLt
  all_goals try have hj : j.val < 20 := j.isLt
  all_goals try have hi' : i'.val < 2 := i'.isLt
  all_goals try have hj' : j'.val < 20 := j'.isLt
  all_goals omega

theorem witness_isWedge : IsWedge witness (Core.graph 2 twenty) (cliqueGraph 28)
    coreIn cliqueIn .u 0 where
  mono₁ := coreIn_strictMono
  mono₂ a b h := by
    rw [Fin.lt_def] at h ⊢
    change cliqueLabel a.val < cliqueLabel b.val
    unfold cliqueLabel
    split_ifs <;> omega
  least₁ := Core.u_le
  least₂ := Fin.zero_le
  root := rfl
  meet a b e := by
    have e' : coreLabel a = cliqueLabel b.val := congrArg Fin.val e
    have ha := coreLabel_lt a
    have hb : b = 0 := by
      apply Fin.ext
      by_contra ne
      have ne' : b.val ≠ 0 := ne
      rw [cliqueLabel, ite_eq_right_of_eq_false _ _ (eq_false ne')] at e'
      omega
    refine ⟨?_, hb⟩
    subst hb
    exact coreIn_strictMono.injective e
  cover x := by
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · exact Or.inl ⟨.u, Fin.ext h0.symm⟩
    by_cases h1 : x.val = 1
    · exact Or.inl ⟨.v, Fin.ext h1.symm⟩
    by_cases h2 : x.val < 42
    · exact Or.inl ⟨.y ⟨(x.val-2)/20, by omega⟩ ⟨(x.val-2)%20, Nat.mod_lt _ (by norm_num)⟩,
        Fin.ext (by simp only [coreIn, coreLabel]; omega)⟩
    by_cases h3 : x.val < 44
    · exact Or.inl ⟨.h ⟨x.val-42, by omega⟩, Fin.ext (by simp only [coreIn, coreLabel]; omega)⟩
    · refine Or.inr ⟨⟨x.val-43, by omega⟩, Fin.ext ?_⟩
      simp only [cliqueIn, cliqueLabel]
      split_ifs <;> omega
  adj₁ a b := by
    rw [witness_adj]
    simp only [coreIn, witnessEdge, Core.graph]
    rcases a with _|_|⟨i,j⟩|i <;> rcases b with _|_|⟨i',j'⟩|i' <;>
      simp only [Core.edge, coreLabel, Fin.ext_iff, or_false, false_or, or_true, true_or,
        iff_true, iff_false]
    all_goals try have hi : i.val < 2 := i.isLt
    all_goals try have hj : j.val < 20 := j.isLt
    all_goals try have hi' : i'.val < 2 := i'.isLt
    all_goals try have hj' : j'.val < 20 := j'.isLt
    all_goals first | omega | (simp; done) | (simp; omega)
  adj₂ a b := by
    have ha := a.isLt
    have hb := b.isLt
    rw [witness_adj]
    simp only [ne_eq, Fin.ext_iff, cliqueIn, witnessEdge, cliqueGraph, cliqueLabel]
    split_ifs <;> first | omega | (simp; done) | (simp; omega)
  cross a b e := by
    by_contra h
    obtain ⟨na,nb⟩ := not_or.mp h
    have ha := coreLabel_lt a
    have hb : b.val ≠ 0 := fun h => nb (Fin.ext h)
    have ha0 : coreLabel a ≠ 0 := by
      cases a <;> simp [coreLabel] at na ⊢
    have := (witness_adj _ _).mp e
    simp only [witnessEdge, coreIn, cliqueIn, cliqueLabel, ite_eq_right_of_eq_false _ _ (eq_false hb)]
      at this
    omega

theorem clique_values_low {n : ℕ} {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) :
    positiveValues E ⊆ low := by
  intro k hk
  obtain ⟨k0,i,rfl⟩ := (mem_positiveValues _ _).mp hk
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero k0, ?_⟩
  refine (Finset.card_le_card ?_).trans ((card_first n).le.trans (min_le_right _ _))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have a := (h.adj hj.2).2
  have := Fin.lt_def.mp hj.1
  omega

/-! ### Unions of supports -/

theorem sum_supersets {B U : Finset ℕ} (h : B ⊆ U) :
    ∑ T ∈ U.powerset, (if B ⊆ T then (X^T.card * (1-X)^(U.card - T.card) : ℂ[X]) else 0) =
      X^B.card := by
  rw [← Finset.sum_filter]
  have e : ∑ T ∈ U.powerset.filter (B ⊆ ·), (X^T.card * (1-X)^(U.card - T.card) : ℂ[X]) =
      ∑ T ∈ (U \ B).powerset, X^B.card * (X^T.card * (1-X)^((U \ B).card - T.card)) := by
    refine Finset.sum_nbij' (fun T => T \ B) (fun T => B ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact Finset.sdiff_subset_sdiff hT.1 subset_rfl
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact ⟨Finset.union_subset h (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro T hT
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2
    · intro T hT
      have : Disjoint B T := (Finset.disjoint_sdiff).mono_right (Finset.mem_powerset.mp hT)
      exact Finset.union_sdiff_cancel_left this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have c1 := Finset.card_sdiff_add_card_eq_card hT.2
      have c2 := Finset.card_sdiff_add_card_eq_card h
      have c3 := Finset.card_le_card hT.1
      rw [← mul_assoc, ← pow_add]
      congr 2 <;> omega
  rw [e, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

theorem union_expand (S₁ S₂ : Finset ℕ) (h : S₂ ⊆ low) : (X^(S₁ ∪ S₂).card : ℂ[X]) =
    ∑ T ∈ low.powerset, (X^T.card * (1-X)^(10 - T.card)) *
      ((if S₁ ∩ low ⊆ T then X^(S₁ \ low).card else 0) * (if S₂ ⊆ T then 1 else 0)) := by
  have c : (S₁ ∪ S₂).card = (S₁ \ low).card + ((S₁ ∩ low) ∪ S₂).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      have := @h k
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro k hk hk'
      rcases Finset.mem_union.mp hk' with a | a
      · exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mp a).2
      · exact (Finset.mem_sdiff.mp hk).2 (h a)
  rw [c, pow_add, ← sum_supersets (Finset.union_subset Finset.inter_subset_right h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [show low.card = 10 from rfl]
  simp only [Finset.union_subset_iff]
  by_cases a : S₁ ∩ low ⊆ T <;> by_cases b : S₂ ⊆ T <;> simp [a, b]
  ring

/-- The core sum over choices whose positive values up to ten lie in `T`. -/
noncomputable def coreSum {r : ℕ} (M : Fin r → ℕ) (T : Finset ℕ) : ℂ[X] := ∑ ω : CoreData r M,
  if coreValues ω ∩ low ⊆ T then X^(coreValues ω \ low).card else 0

theorem clique_part (n : ℕ) (S₁ : Finset ℕ) :
    ∑ E ∈ goodSet (cliqueGraph n), (X^(S₁ ∪ positiveValues E).card : ℂ[X]) =
      ∑ T ∈ low.powerset, (X^T.card * (1-X)^(10 - T.card)) *
        (((∏ k ∈ Finset.range n, (1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) : ℕ) : ℂ[X]) *
          (if S₁ ∩ low ⊆ T then X^(S₁ \ low).card else 0)) := by
  rw [Finset.sum_congr rfl fun E hE => union_expand S₁ (positiveValues E)
    (clique_values_low ((mem_goodSet _ _).mp hE)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, clique_count, mul_comm (Nat.cast _)]

theorem dist_expand {N r n : ℕ} {M : Fin r → ℕ} {G : SimpleGraph (Fin N)}
    {f₁ : Core r M → Fin N} {f₂ : Fin n → Fin N} {z : Fin n}
    (h : IsWedge G (Core.graph r M) (cliqueGraph n) f₁ f₂ .u z) :
    distPolynomial G = ∑ T ∈ low.powerset, (X^T.card * (1-X)^(10 - T.card)) *
      (((∏ k ∈ Finset.range n, (1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) : ℕ) : ℂ[X]) *
        coreSum M T) := by
  rw [distPolynomial_eq, sum_wedge h (fun S => (X^S.card : ℂ[X])),
    sum_core (fun S => ∑ E₂ ∈ goodSet (cliqueGraph n), (X^(S ∪ positiveValues E₂).card : ℂ[X])),
    Finset.sum_congr rfl fun ω _ => clique_part n (coreValues ω), Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, coreSum]

/-! ### The core sum -/

/-- The number of admissible choices at one hub with value `a`, for hubs with
`n` pages. -/
def weight (n : ℕ) (T : Finset ℕ) (A : Bool) (a : ℕ) : ℕ :=
  if a = 0 ∨ 10 < a ∨ a ∈ T then hubCount n A (decide (1 ∈ T)) a else 0

theorem sum_weight (n : ℕ) (T : Finset ℕ) (A : Bool) (g : ℕ → ℂ[X]) :
    ∑ x : Hub n, (if Allowed A (decide (1 ∈ T)) x ∧
      (hubValue A x = 0 ∨ 10 < hubValue A x ∨ hubValue A x ∈ T) then g (hubValue A x) else 0) =
      ∑ a ∈ Finset.range (n+3), (weight n T A a : ℂ[X]) * g a := by
  have := sum_hub n A (decide (1 ∈ T)) (fun a => if a = 0 ∨ 10 < a ∨ a ∈ T then g a else 0)
  simp only [ite_and]
  rw [this]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold weight
  split_ifs <;> simp

theorem core_condition {n : ℕ} {T : Finset ℕ} (A : Bool) (H : Fin 2 → Hub n) :
    coreValues (r := 2) (M := fun _ => n) (A,H) ∩ low ⊆ T ↔ (A = true → 1 ∈ T) ∧
      ∀ i, Allowed A (decide (1 ∈ T)) (H i) ∧
        (hubValue A (H i) = 0 ∨ 10 < hubValue A (H i) ∨ hubValue A (H i) ∈ T) := by
  have one : (1:ℕ) ∈ low := by decide
  constructor
  · intro h
    have get : ∀ k, k ∈ low → (k = A.toNat ∨ (∃ i, hubValue A (H i) = k) ∨
        ∃ i j, (pageD (hubB A (H i).1) ((H i).2 j)).toNat = k) → k ∈ T := by
      intro k hk hv
      refine h (Finset.mem_inter.mpr ⟨(mem_coreValues _ _).mpr ⟨?_, hv⟩, hk⟩)
      have := (Finset.mem_Icc.mp hk).1
      omega
    refine ⟨fun a => get 1 one (Or.inl (by simp [a])), fun i => ⟨fun j => ?_, ?_⟩⟩
    · rw [decide_eq_true_eq, or_iff_not_imp_right]
      intro d
      exact get 1 one (Or.inr (Or.inr ⟨i,j,by simp [Bool.eq_true_of_not_eq_false d]⟩))
    · by_cases z : hubValue A (H i) = 0
      · exact Or.inl z
      by_cases l : 10 < hubValue A (H i)
      · exact Or.inr (Or.inl l)
      · exact Or.inr (Or.inr (get _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (Or.inr (Or.inl ⟨i,rfl⟩))))
  · rintro ⟨h1,h2⟩ k hk
    obtain ⟨hv,hk⟩ := Finset.mem_inter.mp hk
    obtain ⟨k0,hv⟩ := (mem_coreValues _ _).mp hv
    have k10 := (Finset.mem_Icc.mp hk).2
    rcases hv with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · cases A
      · exact absurd rfl k0
      · exact h1 rfl
    · have k10' : hubValue A (H i) ≤ 10 := k10
      exact ((h2 i).2.resolve_left k0).resolve_left (by omega)
    · have := (h2 i).1 j
      rw [decide_eq_true_eq] at this
      cases d : pageD (hubB A (H i).1) ((H i).2 j)
      · simp [d] at k0
      · exact this.resolve_right (by simp [d])

theorem core_high {n : ℕ} (A : Bool) (H : Fin 2 → Hub n) :
    coreValues (r := 2) (M := fun _ => n) (A,H) \ low =
      ({hubValue A (H 0), hubValue A (H 1)} : Finset ℕ).filter (10 < ·) := by
  ext k
  simp only [Finset.mem_sdiff, mem_coreValues, low, Finset.mem_Icc, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two]
  constructor
  · rintro ⟨⟨k0,h⟩,l⟩
    have k10 : 10 < k := by omega
    refine ⟨?_, k10⟩
    rcases h with h | h | h
    · have := Bool.toNat_le A; omega
    · exact h.imp Eq.symm Eq.symm
    · rcases h with ⟨j,h⟩ | ⟨j,h⟩ <;>
        exact absurd (h ▸ Bool.toNat_le _ : k ≤ 1) (by omega)
  · rintro ⟨h,l⟩
    exact ⟨⟨by omega, Or.inr (Or.inl (h.imp Eq.symm Eq.symm))⟩, by omega⟩

theorem pair_power (a b : ℕ) : (X^(({a,b} : Finset ℕ).filter (10 < ·)).card : ℂ[X]) =
    (if 10 < a then 0 else 1) * (if 10 < b then 0 else 1) +
    ((if 10 < a then 0 else 1) * (if 10 < b then 1 else 0) +
      (if 10 < a then 1 else 0) * (if 10 < b then 0 else 1)) * X +
    (if 10 < a then 1 else 0) * (if 10 < b then 1 else 0) * X^2 +
    (if a = b then (if 10 < a then 1 else 0) else 0) * (X - X^2) := by
  by_cases e : a = b
  · subst e
    by_cases h : 10 < a <;> simp [h, Finset.filter_singleton]
  · by_cases ha : 10 < a <;> by_cases hb : 10 < b <;>
      simp [ha, hb, e, Finset.filter_insert, Finset.filter_singleton]

theorem weight_low {T : Finset ℕ} (hT : T ⊆ low) (A : Bool) :
    ∑ a ∈ Finset.range 23, (weight 20 T A a : ℂ[X]) * (if 10 < a then 0 else 1) =
      (lowCount A (decide (1 ∈ T)) T : ℂ[X]) := by
  have n0 : 0 ∉ T := fun h => by simpa [low] using hT h
  rw [lowCount, ← Finset.sum_insert n0]
  push_cast
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    · have := (Finset.mem_Icc.mp (hT ha)).2
      exact Finset.mem_range.mpr (by omega)
  · intro a ha
    obtain ⟨-,ha⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨h0,h1⟩ := not_or.mp (mt Finset.mem_insert.mpr ha)
    by_cases l : 10 < a <;> simp [weight, l, h0, h1]
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [weight]
    · have := (Finset.mem_Icc.mp (hT ha)).2
      simp [weight, ha, not_lt.mpr this]

theorem range_high (g : ℕ → ℂ[X]) :
    ∑ a ∈ Finset.range 23, (if 10 < a then g a else 0) = ∑ a ∈ Finset.Ico 11 23, g a := by
  rw [← Finset.sum_filter]
  congr 1

theorem weight_high (T : Finset ℕ) (A : Bool) :
    ∑ a ∈ Finset.range 23, (weight 20 T A a : ℂ[X]) * (if 10 < a then 1 else 0) =
      (highCount A (decide (1 ∈ T)) : ℂ[X]) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [range_high, highCount]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have : 10 < a := (Finset.mem_Ico.mp ha).1
  simp [weight, this]

theorem weight_pairs (T : Finset ℕ) (A : Bool) :
    ∑ a ∈ Finset.range 23, (weight 20 T A a : ℂ[X])^2 * (if 10 < a then 1 else 0) =
      (highPairs A (decide (1 ∈ T)) : ℂ[X]) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [range_high, highPairs]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have : 10 < a := (Finset.mem_Ico.mp ha).1
  simp [weight, this]

theorem double_sum (N : Finset ℕ) (w l h : ℕ → ℂ[X]) :
    ∑ a ∈ N, ∑ b ∈ N, w a * (w b * (l a * l b + (l a * h b + h a * l b) * X +
      h a * h b * X^2 + (if a = b then h a else 0) * (X - X^2))) =
    (∑ a ∈ N, w a * l a)^2 + 2 * (∑ a ∈ N, w a * l a) * (∑ a ∈ N, w a * h a) * X +
      (∑ a ∈ N, w a * h a)^2 * X^2 + (∑ a ∈ N, w a^2 * h a) * (X - X^2) := by
  have split : ∀ a ∈ N, ∑ b ∈ N, w a * (w b * (l a * l b + (l a * h b + h a * l b) * X +
      h a * h b * X^2 + (if a = b then h a else 0) * (X - X^2))) =
      w a * l a * (∑ b ∈ N, w b * l b) + (w a * l a * (∑ b ∈ N, w b * h b) +
        w a * h a * (∑ b ∈ N, w b * l b)) * X + w a * h a * (∑ b ∈ N, w b * h b) * X^2 +
        w a^2 * h a * (X - X^2) := by
    intro a ha
    have diag : ∑ b ∈ N, w a * w b * (if a = b then h a else 0) = w a^2 * h a := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, ha, ite_true]; ring
    rw [← diag]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl split]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem sum_pair {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : α → α → ℂ[X]) : ∑ x, ∑ y, (if P x ∧ P y then g x y else 0) =
      ∑ x, if P x then (∑ y, if P y then g x y else 0) else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

theorem coreSum_direction (n : ℕ) (T : Finset ℕ) (A : Bool) :
    (∑ H : Fin 2 → Hub n, if coreValues (r := 2) (M := fun _ => n) (A,H) ∩ low ⊆ T then
        (X^(coreValues (r := 2) (M := fun _ => n) (A,H) \ low).card : ℂ[X]) else 0) =
      if A = true → 1 ∈ T then ∑ a ∈ Finset.range (n+3), ∑ b ∈ Finset.range (n+3),
        (weight n T A a : ℂ[X]) * ((weight n T A b : ℂ[X]) *
          X^(({a,b} : Finset ℕ).filter (10 < ·)).card) else 0 := by
  simp only [core_condition, core_high]
  by_cases hA : A = true → 1 ∈ T
  · rw [ite_eq_left hA, ← (finTwoArrowEquiv (Hub n)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [eq_true hA, true_and, Fin.forall_fin_two, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sum_pair (fun x : Hub n => Allowed A (decide (1 ∈ T)) x ∧
      (hubValue A x = 0 ∨ 10 < hubValue A x ∨ hubValue A x ∈ T))
      (fun x y => X^(({hubValue A x, hubValue A y} : Finset ℕ).filter (10 < ·)).card)]
    simp only [fun x : Hub n => sum_weight n T A
      (fun b => (X^(({hubValue A x,b} : Finset ℕ).filter (10 < ·)).card : ℂ[X]))]
    rw [sum_weight n T A (fun a => ∑ b ∈ Finset.range (n+3), (weight n T A b : ℂ[X]) *
      X^(({a,b} : Finset ℕ).filter (10 < ·)).card)]
    simp only [Finset.mul_sum]
  · simp [hA]

theorem coreSum_split (n m : ℕ) (hm : m = n+3) (T : Finset ℕ) : coreSum (fun _ : Fin 2 => n) T =
    ∑ A : Bool, if A = true → 1 ∈ T then ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
      (weight n T A a : ℂ[X]) * ((weight n T A b : ℂ[X]) *
        X^(({a,b} : Finset ℕ).filter (10 < ·)).card) else 0 := by
  subst hm
  rw [coreSum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun A _ => coreSum_direction n T A

theorem direct_cast (F : Bool → Bool → ℕ) (T : Finset ℕ) : (direct F T : ℂ[X]) =
    ∑ A : Bool, if A = true → 1 ∈ T then (F A (decide (1 ∈ T)) : ℂ[X]) else 0 := by
  by_cases h : 1 ∈ T <;> simp [direct, h]

theorem coreSum_eq {T : Finset ℕ} (hT : T ⊆ low) : coreSum twenty T =
    (coreCoeff T 0 : ℂ[X]) + (coreCoeff T 1 : ℂ[X]) * X + (coreCoeff T 2 : ℂ[X]) * X^2 -
      (coreCoeff T 3 : ℂ[X]) * X^2 := by
  have quad : ∀ A : Bool, ∑ a ∈ Finset.range 23, ∑ b ∈ Finset.range 23,
      (weight 20 T A a : ℂ[X]) * ((weight 20 T A b : ℂ[X]) *
        X^(({a,b} : Finset ℕ).filter (10 < ·)).card) =
      (lowCount A (decide (1 ∈ T)) T : ℂ[X])^2 +
        2 * (lowCount A (decide (1 ∈ T)) T : ℂ[X]) * (highCount A (decide (1 ∈ T)) : ℂ[X]) * X +
        (highCount A (decide (1 ∈ T)) : ℂ[X])^2 * X^2 +
        (highPairs A (decide (1 ∈ T)) : ℂ[X]) * (X - X^2) := by
    intro A
    simp only [pair_power]
    rw [double_sum (Finset.range 23) (fun a => (weight 20 T A a : ℂ[X]))
      (fun a => if 10 < a then 0 else 1) (fun a => if 10 < a then 1 else 0),
      weight_low hT, weight_high, weight_pairs]
  rw [coreSum_split 20 23 rfl T]
  change _ = ((direct (fun A f => lowCount A f T^2) T : ℕ) : ℂ[X]) +
    ((direct (fun A f => 2*lowCount A f T*highCount A f + highPairs A f) T : ℕ) : ℂ[X]) * X +
    ((direct (fun A f => highCount A f^2) T : ℕ) : ℂ[X]) * X^2 -
    ((direct highPairs T : ℕ) : ℂ[X]) * X^2
  simp only [direct_cast, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [quad]
  split_ifs
  · push_cast
    ring
  · ring

/-! ### The polynomial -/

theorem dist_table : distPolynomial witness = ∑ k ∈ Finset.range 11, (X^k * (1-X)^(10-k)) *
    (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 0 : ℕ) : ℂ[X]) +
      (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 1 : ℕ) : ℂ[X])) * X +
      (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 2 : ℕ) : ℂ[X])) * X^2 -
      (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 3 : ℕ) : ℂ[X])) * X^2) := by
  rw [dist_expand witness_isWedge, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hT
  rw [card, coreSum_eq sub, cliqueCount_eq sub]
  push_cast
  ring

theorem table_cast (i : Fin 4) (k : ℕ) (hk : k < 11) :
    ∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T i : ℕ) : ℂ[X]) =
      ((table i ⟨k,hk⟩ : ℕ) : ℂ[X]) := by
  rw [← Nat.cast_sum]
  exact congrArg _ (table_eq i ⟨k,hk⟩)

/-- The graphical dist polynomial of the 71-vertex graph is the computed polynomial. -/
theorem dist_witness :
    distPolynomial witness = GraphicalDist.countPolynomial.map Complex.ofRealHom := by
  rw [dist_table]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [table_cast _ 0 (by norm_num), table_cast _ 1 (by norm_num),
    table_cast _ 2 (by norm_num), table_cast _ 3 (by norm_num), table_cast _ 4 (by norm_num),
    table_cast _ 5 (by norm_num), table_cast _ 6 (by norm_num), table_cast _ 7 (by norm_num),
    table_cast _ 8 (by norm_num), table_cast _ 9 (by norm_num), table_cast _ 10 (by norm_num)]
  simp only [table, GraphicalDist.countPolynomial]
  simp
  simp only [map_ofNat]
  ring

end GraphicalDistFamily
