import Conjectures.EdgeCriticalTreeTriples.Place
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Selecting vertices that are far apart

A dense relation contains a fixed number of left vertices, pairwise far apart in a graph of bounded
degree, with many common right partners.
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

section balls
variable {V : Type*} [DecidableEq V]

/-- The ball of radius two for a neighbourhood function. -/
def ball (N : V → Finset V) (x : V) : Finset V := insert x (N x ∪ (N x).biUnion N)

/-- The vertices whose balls of radius two meet the one of `x`. -/
def farBall (N : V → Finset V) (x : V) : Finset V := (ball N x).biUnion (ball N)

variable {N : V → Finset V} {K : ℕ}

lemma mem_ball_symm (hN : ∀ x y, y ∈ N x → x ∈ N y) {x y : V} (h : y ∈ ball N x) :
    x ∈ ball N y := by
  simp only [ball, mem_insert, mem_union, mem_biUnion] at h ⊢
  rcases h with h | h | ⟨z, h1, h2⟩
  · exact .inl h.symm
  · exact .inr (.inl (hN _ _ h))
  · exact .inr (.inr ⟨z, hN _ _ h2, hN _ _ h1⟩)

lemma mem_farBall_symm (hN : ∀ x y, y ∈ N x → x ∈ N y) {x y : V} (h : y ∈ farBall N x) :
    x ∈ farBall N y := by
  simp only [farBall, mem_biUnion] at h ⊢
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, mem_ball_symm hN h2, mem_ball_symm hN h1⟩

lemma self_mem_ball (x : V) : x ∈ ball N x := mem_insert_self _ _

lemma nbr_mem_ball {x y : V} (h : y ∈ N x) : y ∈ ball N x :=
  mem_insert_of_mem (mem_union_left _ h)

lemma nbr2_mem_ball {x y z : V} (h : y ∈ N x) (h' : z ∈ N y) : z ∈ ball N x :=
  mem_insert_of_mem (mem_union_right _ (mem_biUnion.2 ⟨y, h, h'⟩))

lemma ball_subset_farBall (x : V) : ball N x ⊆ farBall N x := fun _ h =>
  mem_biUnion.2 ⟨x, self_mem_ball x, h⟩

lemma mem_farBall_of_common (hN : ∀ x y, y ∈ N x → x ∈ N y) {x y z : V} (h : z ∈ ball N x)
    (h' : z ∈ ball N y) : y ∈ farBall N x :=
  mem_biUnion.2 ⟨z, h, mem_ball_symm hN h'⟩

lemma card_ball_le (hK : ∀ x, #(N x) ≤ K) (x : V) : #(ball N x) ≤ 1 + K + K * K := by
  have h1 := card_insert_le x (N x ∪ (N x).biUnion N)
  have h2 := card_union_le (N x) ((N x).biUnion N)
  have h3 : #((N x).biUnion N) ≤ K * K :=
    (card_biUnion_le_card_mul _ _ K fun y _ => hK y).trans (Nat.mul_le_mul_right _ (hK x))
  have := hK x
  unfold ball; omega

lemma card_farBall_le (hK : ∀ x, #(N x) ≤ K) (x : V) :
    #(farBall N x) ≤ (1 + K + K * K) * (1 + K + K * K) :=
  (card_biUnion_le_card_mul _ _ _ fun y _ => card_ball_le hK y).trans
    (Nat.mul_le_mul_right _ (card_ball_le hK x))

end balls

section dense
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Successive selection, inside `Z`, with a common set of right partners. -/
theorem dense_select [Nonempty V] (Γ : ι → V → V → Prop) [∀ i x y, Decidable (Γ i x y)]
    (Far : V → Finset V) (hsym : ∀ x y, y ∈ Far x → x ∈ Far y) (c : ℕ) (hc : ∀ x, #(Far x) ≤ c)
    (Z Y₀ : Finset V) (a : ℕ)
    (hZ : ∀ i, ∀ y ∈ Y₀, ∀ x, Γ i x y → x ∈ Z) (h : ∀ i, ∀ y ∈ Y₀, a ≤ #{x | Γ i x y})
    (ha : 2 * (c * Fintype.card ι) ≤ a) (ha₀ : 0 < a) (hY₀ : Y₀.Nonempty) :
    ∃ (f : ι → V) (Y : Finset V), Y ⊆ Y₀ ∧ (∀ i, ∀ y ∈ Y, Γ i (f i) y) ∧
      (∀ i j, i ≠ j → f j ∉ Far (f i)) ∧
      #Y₀ * a ^ Fintype.card ι ≤ #Y * (2 * #Z) ^ Fintype.card ι := by
  have main : ∀ B : Finset ι, ∃ (f : ι → V) (Y : Finset V), Y ⊆ Y₀ ∧
      (∀ i ∈ B, ∀ y ∈ Y, Γ i (f i) y) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → f j ∉ Far (f i)) ∧
      #Y₀ * a ^ #B ≤ #Y * (2 * #Z) ^ #B := by
    intro B
    induction B using Finset.induction with
    | empty => exact ⟨fun _ => Classical.arbitrary V, Y₀, subset_rfl, by simp, by simp, by simp⟩
    | insert b B hb ih =>
      obtain ⟨f, Y, hY, h1, h2, h3⟩ := ih
      let Bad := B.biUnion fun i => Far (f i)
      have hBad : #Bad ≤ c * Fintype.card ι := by
        refine (card_biUnion_le_card_mul _ _ c fun i _ => hc _).trans ?_
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_le_univ _)
      have hYpos : 0 < #Y := by
        by_contra h0
        have h0 : #Y = 0 := by omega
        rw [h0, zero_mul] at h3
        have : 0 < #Y₀ * a ^ #B := Nat.mul_pos (card_pos.2 hY₀) (pow_pos ha₀ _)
        omega
      -- average over the possible new left vertices
      obtain ⟨x, hxBad, hx⟩ : ∃ x, x ∉ Bad ∧
          #Y * a ≤ #{y ∈ Y | Γ b x y} * (2 * #Z) := by
        by_contra! hcon
        have e1 : ∑ y ∈ Y, #{x | x ∉ Bad ∧ Γ b x y} = ∑ x ∈ Z with x ∉ Bad, #{y ∈ Y | Γ b x y} := by
          have e0 : ∀ y ∈ Y, #{x | x ∉ Bad ∧ Γ b x y} = #{x ∈ Z | x ∉ Bad ∧ Γ b x y} := by
            intro y hy
            congr 1; ext x
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h' => ⟨hZ b y (hY hy) x h'.2, h'⟩, fun h' => h'.2⟩
          rw [sum_congr rfl e0]
          simp only [card_filter]
          rw [Finset.sum_comm, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ Bad <;> simp [hx]
        have e2 : ∀ y ∈ Y, a ≤ 2 * #{x | x ∉ Bad ∧ Γ b x y} := by
          intro y hy
          have := h b y (hY hy)
          have hsub : ({x | Γ b x y} : Finset V) ⊆
              Bad ∪ ({x | x ∉ Bad ∧ Γ b x y} : Finset V) := by
            intro x hx
            simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
            tauto
          have := (card_le_card hsub).trans (card_union_le _ _)
          omega
        have e3 : #Y * a ≤ 2 * ∑ y ∈ Y, #{x | x ∉ Bad ∧ Γ b x y} := by
          rw [mul_sum, ← smul_eq_mul, ← sum_const]; exact sum_le_sum e2
        rw [e1] at e3
        have hne : ({x ∈ Z | x ∉ Bad} : Finset V).Nonempty := by
          obtain ⟨y, hy⟩ := card_pos.1 hYpos
          have := e2 y hy
          obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #{x | x ∉ Bad ∧ Γ b x y})
          have h' := (mem_filter.1 hx).2
          exact ⟨x, mem_filter.2 ⟨hZ b y (hY hy) x h'.2, h'.1⟩⟩
        have e4 : (∑ x ∈ Z with x ∉ Bad, #{y ∈ Y | Γ b x y}) * (2 * #Z) <
            #Y * a * #Z := by
          rw [sum_mul]
          refine (sum_lt_sum_of_nonempty hne fun x hx => hcon x (mem_filter.1 hx).2).trans_le ?_
          rw [sum_const, smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
        have e5 := Nat.mul_le_mul_right (#Z) e3
        nlinarith
      have hne : ∀ i ∈ B, i ≠ b := fun i hi h => hb (h ▸ hi)
      refine ⟨Function.update f b x, {y ∈ Y | Γ b x y}, (filter_subset _ _).trans hY, ?_, ?_, ?_⟩
      · intro i hi y hy
        rw [mem_filter] at hy
        rcases mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]; exact hy.2
        · rw [Function.update_of_ne (hne i hi)]; exact h1 i hi y hy.1
      · have hb' : ∀ i ∈ B, x ∉ Far (f i) := fun i hi h =>
          hxBad (mem_biUnion.2 ⟨i, hi, h⟩)
        intro i hi j hj hij
        rcases mem_insert.1 hi with hi | hi <;> rcases mem_insert.1 hj with hj | hj
        · exact absurd (hi.trans hj.symm) hij
        · rw [hi, Function.update_self, Function.update_of_ne (hne j hj)]
          exact fun h => hb' j hj (hsym _ _ h)
        · rw [hj, Function.update_self, Function.update_of_ne (hne i hi)]
          exact hb' i hi
        · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)]
          exact h2 i hi j hj hij
      · rw [card_insert_of_notMem hb, pow_succ, pow_succ]
        calc #Y₀ * (a ^ #B * a) = (#Y₀ * a ^ #B) * a := by ring
          _ ≤ #Y * (2 * #Z) ^ #B * a := Nat.mul_le_mul_right _ h3
          _ = (2 * #Z) ^ #B * (#Y * a) := by ring
          _ ≤ (2 * #Z) ^ #B * (#{y ∈ Y | Γ b x y} * (2 * #Z)) :=
            Nat.mul_le_mul_left _ hx
          _ = _ := by ring
  obtain ⟨f, Y, h1, h2, h3, h4⟩ := main univ
  exact ⟨f, Y, h1, fun i => h2 i (mem_univ _), fun i j => h3 i (mem_univ _) j (mem_univ _),
    by simpa using h4⟩

/-- The selection with positive densities: any prescribed number of common partners. -/
theorem dense_select' (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) (hβ : 0 < β) (c m : ℕ) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (Γ : ι → V → V → Prop) [∀ i x y, Decidable (Γ i x y)] (Far : V → Finset V),
      (∀ x y, y ∈ Far x → x ∈ Far y) → (∀ x, #(Far x) ≤ c) → ∀ Y₀ : Finset V,
      β * Fintype.card V ≤ #Y₀ → (∀ i, ∀ y ∈ Y₀, β * Fintype.card V ≤ #{x | Γ i x y}) →
      ∃ (f : ι → V) (Y : Finset V), Y ⊆ Y₀ ∧ (∀ i, ∀ y ∈ Y, Γ i (f i) y) ∧
        (∀ i j, i ≠ j → f j ∉ Far (f i)) ∧ m ≤ #Y := by
  set L := Fintype.card ι
  have hγ : 0 < β * (β / 2) ^ L := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((m : ℝ) / (β * (β / 2) ^ L))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((2 * (c * L) + 1 : ℝ) / β)
  refine ⟨n₁ + n₂ + 1, fun V _ _ hn Γ _ Far hsym hc Y₀ hY₀ hΓ => ?_⟩
  set n := Fintype.card V
  have hn1 : (n₁ : ℝ) ≤ n := by exact_mod_cast (by omega : n₁ ≤ n)
  have hn2 : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
  have k1 : (m : ℝ) ≤ β * (β / 2) ^ L * n := by
    rw [mul_comm]; exact (div_le_iff₀ hγ).1 (hn₁.trans hn1)
  have k2 : (2 * (c * L) + 1 : ℝ) ≤ β * n := by
    have := (div_le_iff₀ hβ).1 (hn₂.trans hn2); linarith
  have k2' : 2 * (c * L) + 1 ≤ ⌈β * n⌉₊ := by
    have := k2.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hYpos : Y₀.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #Y₀ := lt_of_lt_of_le (by positivity) hY₀
    exact_mod_cast this
  obtain ⟨f, Y, h1, h2, h3, h4⟩ := dense_select Γ Far hsym c hc univ Y₀ ⌈β * n⌉₊
    (fun _ _ _ x _ => mem_univ x)
    (fun i y hy => Nat.ceil_le.2 (hΓ i y hy)) ((Nat.le_succ _).trans k2') (by omega) hYpos
  refine ⟨f, Y, h1, h2, h3, ?_⟩
  have h5 : (#Y₀ : ℝ) * (⌈β * n⌉₊ : ℝ) ^ L ≤ #Y * (2 * n) ^ L := by
    rw [card_univ] at h4; exact_mod_cast h4
  have h6 : β * n * (β * n) ^ L ≤ #Y * (2 * n : ℝ) ^ L := by
    refine le_trans ?_ h5
    gcongr
    exact Nat.le_ceil _
  have h7 : β * (β / 2) ^ L * n ≤ #Y := by
    have h8 : (0 : ℝ) < (2 * n) ^ L := by positivity
    refine le_of_mul_le_mul_right ?_ h8
    refine le_trans (le_of_eq ?_) h6
    have e : (β * n) ^ L = (β / 2) ^ L * (2 * n) ^ L := by rw [← mul_pow]; congr 1; ring
    rw [e]; ring
  exact_mod_cast k1.trans h7

end dense

/-- A dense set of pairs has many right vertices of large degree. -/
lemma exists_dense_right {V : Type*} [Fintype V] [DecidableEq V] (Γ : Finset (V × V)) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : δ * (Fintype.card V : ℝ) ^ 2 ≤ #Γ) :
    δ / 2 * Fintype.card V ≤
      #{y | δ / 2 * Fintype.card V ≤ (#{x | (x, y) ∈ Γ} : ℝ)} := by
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  set Y : Finset V := {y | δ / 2 * n ≤ (#{x | (x, y) ∈ Γ} : ℝ)}
  have e1 : (#Γ : ℝ) = ∑ y, (#{x | (x, y) ∈ Γ} : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by simp)]
    refine sum_congr rfl fun y _ => ?_
    refine card_bij' (fun p _ => p.1) (fun x _ => (x, y)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [mem_filter] at h; obtain ⟨h, rfl⟩ := h; simpa using h
    · intro a h; simpa using h
    · rintro ⟨a, b⟩ h; simp only [mem_filter] at h; obtain ⟨h, rfl⟩ := h; rfl
    · intro a _; rfl
  have e2 : ∑ y, (#{x | (x, y) ∈ Γ} : ℝ) ≤ ∑ y, ((if y ∈ Y then (n : ℝ) else 0) + δ / 2 * n) := by
    refine sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ Y
    · rw [ite_eq_left hy]
      have : (#{x | (x, y) ∈ Γ} : ℝ) ≤ n := by exact_mod_cast card_le_univ _
      have : 0 ≤ δ / 2 * n := by positivity
      linarith
    · rw [ite_eq_right hy]
      simp only [Y, mem_filter, mem_univ, true_and, not_le] at hy
      linarith
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul, ← e1] at e2
  have e3 := h.trans e2
  refine le_of_mul_le_mul_right ?_ hn
  change δ * (n : ℝ) ^ 2 ≤ #Y * n + n * (δ / 2 * n) at e3
  nlinarith

end EdgeCriticalTreeTriples
