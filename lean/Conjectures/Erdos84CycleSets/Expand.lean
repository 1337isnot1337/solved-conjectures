import Conjectures.Erdos84CycleSets.Robust
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A region that stays connected after deletions

A dense graph contains a set of vertices with large minimum degree in which any two vertices are
joined by a short path after the deletion of a moderate number of other vertices. This is the first
part of Section 1 of `THINNING.md`.
-/

set_option linter.style.header false

open Finset SimpleGraph

namespace Erdos84CycleSets

section Walks

variable {V : Type*} {H : SimpleGraph V} {A A' : Set V} {u v w : V} {i j : ℕ}

/-- There is a walk from `u` to `v` of length at most `i` with all its vertices in `A`. -/
def NearIn (H : SimpleGraph V) (A : Set V) (u v : V) (i : ℕ) : Prop :=
  ∃ p : H.Walk u v, p.length ≤ i ∧ ∀ x ∈ p.support, x ∈ A

lemma NearIn.symm (h : NearIn H A u v i) : NearIn H A v u i := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p.reverse, by simpa, by simpa using h2⟩

lemma NearIn.trans (h : NearIn H A u v i) (h' : NearIn H A v w j) : NearIn H A u w (i + j) := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨q, h3, h4⟩ := h'
  refine ⟨p.append q, by rw [Walk.length_append]; omega, fun x hx => ?_⟩
  rw [Walk.mem_support_append_iff] at hx
  exact hx.elim (h2 x) (h4 x)

lemma NearIn.mono (h : NearIn H A u v i) (hij : i ≤ j) : NearIn H A u v j := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1.trans hij, h2⟩

lemma NearIn.mono_set (h : NearIn H A u v i) (hA : A ⊆ A') : NearIn H A' u v i := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1, fun x hx => hA (h2 x hx)⟩

lemma NearIn.of_adj (h : H.Adj u v) (hu : u ∈ A) (hv : v ∈ A) : NearIn H A u v 1 :=
  ⟨.cons h .nil, by simp, by simp [hu, hv]⟩

lemma NearIn.exists_path (h : NearIn H A u v i) : ∃ ℓ ≤ i, PathIn H A u v ℓ := by
  classical
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨_, p.length_bypass_le_length.trans h1, p.bypass, p.bypass_isPath, rfl,
    fun x hx => h2 x (p.support_bypass_subset_support hx)⟩

end Walks

variable {V : Type*}

/-- The numerical fact behind expansion. -/
private lemma density_drop {a p l : ℝ} (hl : 1 ≤ l) (hp : p = 1 + 1 / l) (ha : 0 < a)
    (ha2 : a ≤ 1 / 2) : ((1 + 1 / (8 * l)) * a) ^ p + (1 - a) ^ p < 1 := by
  have hl0 : 0 < l := by linarith
  have h1 : (1 - a) ^ p ≤ 1 - a := by
    calc (1 - a) ^ p ≤ (1 - a) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith)
            (by rw [hp]; linarith [show 0 < 1 / l by positivity])
      _ = 1 - a := Real.rpow_one _
  have h2 : a ^ p ≤ a * (1 / 2) ^ (1 / l) := by
    rw [hp, Real.rpow_add ha, Real.rpow_one]
    gcongr
  have h3 : (1 + 1 / (8 * l)) ^ p ≤ 1 + 1 / (2 * l) := by
    calc (1 + 1 / (8 * l)) ^ p ≤ (1 + 1 / (8 * l)) ^ (2 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [show 0 < 1 / (8 * l) by positivity]) ?_
          rw [hp]
          have : 1 / l ≤ 1 := (div_le_one hl0).2 hl
          linarith
      _ = (1 + 1 / (8 * l)) ^ 2 := by norm_cast
      _ ≤ _ := by
          have e : 1 / (8 * l) = (1 / l) / 8 := by field_simp
          have e' : 1 / (2 * l) = (1 / l) / 2 := by field_simp
          rw [e, e']
          have h4 : 1 / l ≤ 1 := (div_le_one hl0).2 hl
          have h5 : 0 < 1 / l := by positivity
          nlinarith
  have h4 : 1 + 1 / (2 * l) < 2 ^ (1 / l) := by
    have h5 : (2 : ℝ) ^ (1 / l) = Real.exp (Real.log 2 * (1 / l)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
    rw [h5]
    have h8 : 0 < 1 / l := by positivity
    have h7 := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    have h6 := Real.add_one_lt_exp (x := Real.log 2 * (1 / l))
      (mul_pos (by linarith) h8).ne'
    have e' : 1 / (2 * l) = (1 / l) / 2 := by field_simp
    rw [e']
    nlinarith
  have h5 : (1 + 1 / (2 * l)) * (1 / 2) ^ (1 / l) < 1 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, mul_one_div,
      div_lt_one (by positivity)]
    exact h4
  rw [Real.mul_rpow (by positivity) ha.le]
  calc (1 + 1 / (8 * l)) ^ p * a ^ p + (1 - a) ^ p
      ≤ (1 + 1 / (2 * l)) * (a * (1 / 2) ^ (1 / l)) + (1 - a) := by gcongr
    _ = a * ((1 + 1 / (2 * l)) * (1 / 2) ^ (1 / l)) + (1 - a) := by ring
    _ < a * 1 + (1 - a) := by gcongr
    _ = 1 := by ring

open Classical in
/-- A dense part with large minimum degree and expansion. -/
lemma exists_region (H : SimpleGraph V) {U : Finset V} {L D : ℕ} (hL : 1 ≤ L) (hU : #U ≤ 2 ^ L)
    (hw : 2 * D * #U < pairs H U) :
    ∃ X ⊆ U, X.Nonempty ∧ D * #X ≤ pairs H X ∧ (∀ x ∈ X, D ≤ 2 * #(X.filter (H.Adj x))) ∧
      ∀ A ⊆ X, A.Nonempty → 2 * #A ≤ #X →
        #A < 8 * L * #((X \ A).filter fun y => ∃ a ∈ A, H.Adj a y) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (L : ℝ) := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by rw [hl]; exact_mod_cast hL
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 + 1 / l := ⟨_, rfl⟩
  have hp1 : 1 < p := by rw [hp]; linarith [show 0 < 1 / l by positivity]
  have hUne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp [pairs] at hw
  obtain ⟨X, hX, hmax⟩ := exists_max_image (U.powerset.filter Finset.Nonempty)
    (fun X => (pairs H X : ℝ) / (#X : ℝ) ^ p) ⟨U, mem_filter.2 ⟨mem_powerset_self U, hUne⟩⟩
  obtain ⟨hXU, hXne⟩ := mem_filter.1 hX
  rw [mem_powerset] at hXU
  clear hX
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (#X : ℝ) = m := ⟨_, rfl⟩
  simp only [hm] at hmax
  have hm1 : 1 ≤ m := by rw [← hm]; exact_mod_cast hXne.card_pos
  have hm0 : 0 < m := by linarith
  have hmp : 0 < m ^ p := by positivity
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, (pairs H X : ℝ) / m ^ p = γ := ⟨_, rfl⟩
  have hbd : ∀ Y ⊆ U, 0 < (#Y : ℝ) → (pairs H Y : ℝ) ≤ γ * (#Y : ℝ) ^ p := by
    intro Y hY h2
    have h1 := hmax Y (mem_filter.2 ⟨mem_powerset.2 hY, card_pos.1 (by exact_mod_cast h2)⟩)
    rwa [hγ, div_le_iff₀ (Real.rpow_pos_of_pos h2 p)] at h1
  clear hmax
  have hl0 : 0 < l := by linarith
  have hγX : (pairs H X : ℝ) = γ * m ^ p := by rw [← hγ]; field_simp
  have hγ0 : 0 ≤ γ := by rw [← hγ]; positivity
  have hle : ∀ Y ⊆ X, (pairs H Y : ℝ) ≤ γ * (#Y : ℝ) ^ p := by
    intro Y hY
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · simp [pairs]; positivity
    exact hbd Y (hY.trans hXU) (by exact_mod_cast hne.card_pos)
  have hγD : (D : ℝ) ≤ γ := by
    have h2 : 0 < (#U : ℝ) := by exact_mod_cast hUne.card_pos
    have h1 := hbd U subset_rfl h2
    have h5 := Real.rpow_pos_of_pos h2 p
    refine le_of_mul_le_mul_right (le_trans ?_ h1) h5
    rw [hp, Real.rpow_add h2, Real.rpow_one]
    have h3 : (#U : ℝ) ^ (1 / l) ≤ 2 := by
      calc (#U : ℝ) ^ (1 / l) ≤ ((2 : ℝ) ^ L) ^ (1 / l) := 
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hU) (by positivity)
        _ = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← hl, mul_one_div_cancel
              (by positivity), Real.rpow_one]
    have h4 : (2 * D * #U : ℝ) < pairs H U := by exact_mod_cast hw
    calc (D : ℝ) * (#U * (#U : ℝ) ^ (1 / l)) ≤ D * (#U * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h2.le) (Nat.cast_nonneg _)
      _ = 2 * D * #U := by ring
      _ ≤ _ := h4.le
  have hmpm : m ≤ m ^ p := by
    calc m = m ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm1 hp1.le
  refine ⟨X, hXU, hXne, ?_, fun x hx => ?_, fun A hA hAne hA2 => ?_⟩
  · have : (D * #X : ℝ) ≤ pairs H X := by
      rw [hγX, hm]; gcongr
    exact_mod_cast this
  · have h1 := hle (X.erase x) (erase_subset _ _)
    have h2 : (#(X.erase x) : ℝ) = m - 1 := by
      have := card_erase_add_one hx
      rw [← hm, ← this]; push_cast; ring
    have h3 : (pairs H X : ℝ) ≤ pairs H (X.erase x) + 2 * #(X.filter (H.Adj x)) := by
      exact_mod_cast pairs_erase H hx
    have h4 : (m - 1) ^ p ≤ m ^ p - 1 := by
      have h5 : ((m - 1) / m) ^ p ≤ (m - 1) / m := by
        calc ((m - 1) / m) ^ p ≤ ((m - 1) / m) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge_of_imp (by apply div_nonneg <;> linarith)
                (by rw [div_le_one (by positivity)]; linarith) hp1.le (fun _ h => absurd h (by linarith))
          _ = _ := Real.rpow_one _
      rw [Real.div_rpow (by linarith) (by positivity), div_le_iff₀ hmp] at h5
      have h6 : (m - 1) / m * m ^ p = m ^ p - m ^ p / m := by field_simp
      have h7 : 1 ≤ m ^ p / m := by rwa [one_le_div (by positivity)]
      linarith
    have h5 : (D : ℝ) ≤ 2 * #(X.filter (H.Adj x)) := by
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_left h4 hγ0
      nlinarith
    exact_mod_cast h5
  · by_contra! hcon
    set N := (X \ A).filter fun y => ∃ a ∈ A, H.Adj a y with hN
    have h1 : pairs H X ≤ pairs H (A ∪ N) + pairs H (X \ A) := by
      unfold pairs
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      rintro ⟨a, b⟩ hab
      obtain ⟨h2, h3⟩ := mem_filter.1 hab
      obtain ⟨ha, hb⟩ := mem_product.1 h2
      by_cases hA1 : a ∈ A
      · refine mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨mem_union_left _ hA1, ?_⟩, h3⟩)
        by_cases hA3 : b ∈ A
        · exact mem_union_left _ hA3
        · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hb, hA3⟩, a, hA1, h3⟩)
      by_cases hA3 : b ∈ A
      · refine mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨?_, mem_union_left _ hA3⟩, h3⟩)
        exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨ha, hA1⟩, b, hA3, h3.symm⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_product.2
          ⟨mem_sdiff.2 ⟨ha, hA1⟩, mem_sdiff.2 ⟨hb, hA3⟩⟩, h3⟩)
    have hNX : N ⊆ X := (filter_subset _ _).trans sdiff_subset
    have h2 := hle (A ∪ N) (union_subset hA hNX)
    have h3 := hle (X \ A) sdiff_subset
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = #A / m := ⟨_, rfl⟩
    have hA0 : 0 < (#A : ℝ) := by exact_mod_cast hAne.card_pos
    have ham : (#A : ℝ) = a * m := by rw [ha, div_mul_cancel₀ _ hm0.ne']
    have h4 : (#(X \ A) : ℝ) = (1 - a) * m := by
      rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA), ham, hm]; ring
    have h5 : (#(A ∪ N) : ℝ) ≤ (1 + 1 / (8 * l)) * a * m := by
      have h6 : (#(A ∪ N) : ℝ) ≤ #A + #N := by exact_mod_cast card_union_le _ _
      have h7 : (8 * l * #N : ℝ) ≤ #A := by rw [hl]; exact_mod_cast hcon
      have h8 : (#N : ℝ) ≤ #A / (8 * l) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc (#(A ∪ N) : ℝ) ≤ #A + #A / (8 * l) := by linarith
        _ = (1 + 1 / (8 * l)) * #A := by ring
        _ = _ := by rw [ham]; ring
    have ha2 : a ≤ 1 / 2 := by
      rw [ha, div_le_iff₀ (by positivity)]
      have : (2 * #A : ℝ) ≤ #X := by exact_mod_cast hA2
      rw [hm] at this
      linarith
    have ha0 : 0 < a := by rw [ha]; exact div_pos hA0 hm0
    have h6 := density_drop hl1 hp ha0 ha2
    have hγpos : 0 < γ * m ^ p := by
      rw [← hγX]
      rcases Nat.eq_zero_or_pos (pairs H X) with h0 | h0
      · -- then no pairs at all
        exfalso
        have hγz : γ = 0 := by rw [← hγ, h0]; simp
        have h7 := hbd U subset_rfl (by exact_mod_cast hUne.card_pos)
        have h8 : 0 < (pairs H U : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hw
        rw [hγz, zero_mul] at h7
        linarith
      · exact_mod_cast h0
    have h7 : (pairs H X : ℝ) ≤ γ * m ^ p * (((1 + 1 / (8 * l)) * a) ^ p + (1 - a) ^ p) := by
      calc (pairs H X : ℝ) ≤ pairs H (A ∪ N) + pairs H (X \ A) := by exact_mod_cast h1
        _ ≤ γ * ((1 + 1 / (8 * l)) * a * m) ^ p + γ * ((1 - a) * m) ^ p := by
            rw [← h4]
            exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) h5 (by linarith)) hγ0)) h3
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (x := 1 - a) (by linarith) hm0.le]
            ring
    rw [← hγX] at h7 hγpos
    nlinarith

private lemma two_mul_pow_le {c : ℕ} (hc : 0 < c) : 2 * c ^ c ≤ (c + 1) ^ c := by
  have h : ∀ n, (c + n) * c ^ n ≤ c * (c + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (c + (n + 1)) * c ^ (n + 1) ≤ (c + 1) * ((c + n) * c ^ n) := by
            rw [pow_succ]
            have : (c + (n + 1)) * c ≤ (c + 1) * (c + n) := by nlinarith
            calc _ = (c + (n + 1)) * c * c ^ n := by ring
              _ ≤ (c + 1) * (c + n) * c ^ n := Nat.mul_le_mul_right _ this
              _ = _ := by ring
        _ ≤ (c + 1) * (c * (c + 1) ^ n) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  refine Nat.le_of_mul_le_mul_left (c := c) ?_ hc
  calc c * (2 * c ^ c) = (c + c) * c ^ c := by ring
    _ ≤ _ := h c

open Classical in
/-- In such a part any two vertices stay close after deletions. -/
lemma near_of_expansion {H : SimpleGraph V} {X Z : Finset V} {L D z : ℕ} (hL : 1 ≤ L)
    (hX : #X ≤ 2 ^ L) (hdeg : ∀ x ∈ X, D ≤ 2 * #(X.filter (H.Adj x)))
    (hexp : ∀ A ⊆ X, A.Nonempty → 2 * #A ≤ #X →
      #A < 8 * L * #((X \ A).filter fun y => ∃ a ∈ A, H.Adj a y))
    (hZ : #Z ≤ z) (hz : 1 ≤ z) (hD : 34 * L * z ≤ D) {x y : V} (hx : x ∈ X) (hxZ : x ∉ Z)
    (hy : y ∈ X) (hyZ : y ∉ Z) : NearIn H {v | v ∈ X ∧ v ∉ Z} x y (40 * L ^ 2) := by
  set S : Set V := {v | v ∈ X ∧ v ∉ Z} with hS
  have key : ∀ x ∈ X, x ∉ Z → ∃ b ⊆ X \ Z, #X < 2 * #b ∧ ∀ v ∈ b, NearIn H S x v (16 * L ^ 2 + 1) := by
    intro x hx hxZ
    have h1 : ∀ i, ∃ b ⊆ X \ Z, (#X < 2 * #b ∨ (16 * L + 1) ^ i * (16 * L * z) ≤ (16 * L) ^ i * #b) ∧
        ∀ v ∈ b, NearIn H S x v (i + 1) := by
      intro i
      induction i with
      | zero =>
        refine ⟨(X.filter (H.Adj x)) \ Z, fun v hv => ?_, .inr ?_, fun v hv => ?_⟩
        · obtain ⟨h2, h3⟩ := mem_sdiff.1 hv
          exact mem_sdiff.2 ⟨(mem_filter.1 h2).1, h3⟩
        · have h2 := hdeg x hx
          have h3 := le_card_sdiff Z (X.filter (H.Adj x))
          have h4 : z ≤ L * z := Nat.le_mul_of_pos_left _ hL
          have h5 : 34 * L * z = 34 * (L * z) := by ring
          have h6 : 16 * L * z = 16 * (L * z) := by ring
          simp only [pow_zero, one_mul]
          omega
        · obtain ⟨h2, h3⟩ := mem_sdiff.1 hv
          obtain ⟨h4, h5⟩ := mem_filter.1 h2
          exact .of_adj h5 ⟨hx, hxZ⟩ ⟨h4, h3⟩
      | succ i ih =>
        obtain ⟨b, hb, h2, h3⟩ := ih
        by_cases h4 : #X < 2 * #b
        · exact ⟨b, hb, .inl h4, fun v hv => (h3 v hv).mono (by omega)⟩
        have h2 := h2.resolve_left h4
        have hbX : b ⊆ X := hb.trans sdiff_subset
        have h2' : 16 * L * z ≤ #b := by
          have h5 : (16 * L) ^ i * (16 * L * z) ≤ (16 * L) ^ i * #b :=
            le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) h2
          exact Nat.le_of_mul_le_mul_left h5 (by positivity)
        have hbne : b.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) h2')
        have h5 := hexp b hbX hbne (by omega)
        set N := (X \ b).filter fun y => ∃ a ∈ b, H.Adj a y with hN
        refine ⟨b ∪ (N \ Z), union_subset hb fun v hv => ?_, .inr ?_, fun v hv => ?_⟩
        · obtain ⟨h6, h7⟩ := mem_sdiff.1 hv
          exact mem_sdiff.2 ⟨(mem_sdiff.1 (mem_filter.1 h6).1).1, h7⟩
        · have h6 : #(b ∪ (N \ Z)) = #b + #(N \ Z) := card_union_of_disjoint
            (disjoint_left.2 fun v hv hv' =>
              (mem_sdiff.1 (mem_filter.1 (mem_sdiff.1 hv').1).1).2 hv)
          have h7 := le_card_sdiff Z N
          have h8 : (16 * L + 1) * #b ≤ 16 * L * #(b ∪ (N \ Z)) := by
            have h9 : #N ≤ #(N \ Z) + z := by omega
            have h10 : 16 * L * #N ≤ 16 * L * (#(N \ Z) + z) := Nat.mul_le_mul_left _ h9
            rw [h6]
            have e1 : 16 * L * #N = 2 * (8 * L * #N) := by ring
            have e2 : 16 * L * (#(N \ Z) + z) = 16 * L * #(N \ Z) + 16 * L * z := by ring
            have e3 : (16 * L + 1) * #b = 16 * L * #b + #b := by ring
            have e4 : 16 * L * (#b + #(N \ Z)) = 16 * L * #b + 16 * L * #(N \ Z) := by ring
            omega
          calc (16 * L + 1) ^ (i + 1) * (16 * L * z)
              = (16 * L + 1) * ((16 * L + 1) ^ i * (16 * L * z)) := by ring
            _ ≤ (16 * L + 1) * ((16 * L) ^ i * #b) := Nat.mul_le_mul_left _ h2
            _ = (16 * L) ^ i * ((16 * L + 1) * #b) := by ring
            _ ≤ (16 * L) ^ i * (16 * L * #(b ∪ (N \ Z))) := Nat.mul_le_mul_left _ h8
            _ = _ := by ring
        · rcases mem_union.1 hv with h6 | h6
          · exact (h3 v h6).mono (by omega)
          · obtain ⟨h7, h8⟩ := mem_sdiff.1 h6
            obtain ⟨h9, a, ha, h10⟩ := mem_filter.1 h7
            have h11 := mem_sdiff.1 (hb ha)
            exact (h3 a ha).trans (.of_adj h10 h11 ⟨(mem_sdiff.1 h9).1, h8⟩)
    obtain ⟨b, hb, h2, h3⟩ := h1 (16 * L ^ 2)
    refine ⟨b, hb, h2.resolve_right fun h4 => ?_, h3⟩
    have h5 := two_mul_pow_le (c := 16 * L) (by omega)
    have h6 : 2 ^ L * (16 * L) ^ (16 * L ^ 2) ≤ (16 * L + 1) ^ (16 * L ^ 2) := by
      have e : 16 * L ^ 2 = 16 * L * L := by ring
      rw [e, pow_mul (16 * L) (16 * L) L, pow_mul (16 * L + 1) (16 * L) L, ← mul_pow]
      exact Nat.pow_le_pow_left h5 _
    have h7 : (16 * L) ^ (16 * L ^ 2) * (2 ^ L * (16 * L * z)) ≤ (16 * L) ^ (16 * L ^ 2) * #b := by
      refine le_trans ?_ h4
      calc _ = 2 ^ L * (16 * L) ^ (16 * L ^ 2) * (16 * L * z) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h6
    have h8 := Nat.le_of_mul_le_mul_left h7 (by positivity)
    have h9 := card_le_card (hb.trans sdiff_subset)
    have h10 : 2 ≤ 16 * L * z := by nlinarith
    have h11 : 2 ^ L * 2 ≤ 2 ^ L * (16 * L * z) := Nat.mul_le_mul_left _ h10
    have h12 : 0 < 2 ^ L := by positivity
    omega
  obtain ⟨b, hb1, hb2, hb3⟩ := key x hx hxZ
  obtain ⟨b', hb1', hb2', hb3'⟩ := key y hy hyZ
  have h1 : ¬ Disjoint b b' := fun h => by
    have h2 := card_union_of_disjoint h
    have h3 := card_le_card (union_subset (hb1.trans sdiff_subset) (hb1'.trans sdiff_subset))
    omega
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 h1
  refine ((hb3 v hv).trans (hb3' v hv').symm).mono ?_
  have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  omega

end Erdos84CycleSets
