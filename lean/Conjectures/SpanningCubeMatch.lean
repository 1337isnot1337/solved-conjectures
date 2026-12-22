import Conjectures.SpanningCubeLevels
import Conjectures.SpanningCubeLists

/-! # The two permutations

The random first permutation leaves large lists, few words that miss a test,
and enough lists through every column, each with probability close to one.
Hall's theorem then gives the second permutation.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 9.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

private lemma closer {y z : W n} (h : y ≠ z) :
    ∃ o, hammingDist (ngb y o) z + 1 ≤ hammingDist y z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨some i, card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩⟩
  · have hj := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases hij : j = i
    · subst hij; exact hi
    · simpa [ngb, Function.update_of_ne hij] using hj
  · have := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i, hi⟩))).2
    refine this ?_
    simp only [ngb, Function.update_self]
    revert hi; cases y i <;> cases z i <;> simp

private lemma ball_two (y : W n) : #{z | hammingDist y z ≤ 2} ≤ (n + 1) ^ 2 := by
  have sub : ({z | hammingDist y z ≤ 2} : Finset (W n)) ⊆
      univ.image fun o : Option (Fin n) × Option (Fin n) => ngb (ngb y o.1) o.2 := by
    intro z hz
    have hz := (mem_filter.mp hz).2
    refine mem_image.mpr ?_
    by_cases h0 : y = z
    · exact ⟨(none, none), mem_univ _, h0⟩
    obtain ⟨o, ho⟩ := closer h0
    by_cases h1 : ngb y o = z
    · exact ⟨(o, none), mem_univ _, h1⟩
    obtain ⟨o', ho'⟩ := closer h1
    have : hammingDist (ngb (ngb y o) o') z = 0 := by omega
    exact ⟨(o, o'), mem_univ _, eq_of_hammingDist_eq_zero this⟩
  refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
  simp [sq]

namespace Big
variable (B : Big n D L K Q η)
include B

private lemma miss : η * D ≤ 1 / 1000 ∧ η ≤ 1 / 1000 := by
  have D1 := B.D1
  have a := B.hη
  have η0 := B.η0
  have b : D * η ≤ (D : ℝ) ^ 8 * η :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) η0
  have c : 1 / (8 * (D : ℝ) ^ 2) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have d : 1 * η ≤ D * η := mul_le_mul_of_nonneg_right (by linarith) η0
  constructor <;> linarith

private lemma root_le : exp (-((n : ℝ) / D / 2)) ≤ (1 - 2 * η) ^ (n + 1) := by
  have η0 := B.η0
  have b := B.miss.1
  have a : exp (-(4 * η)) ≤ 1 - 2 * η := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have := add_one_le_exp (4 * η)
    have := B.miss.2
    nlinarith
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le a _)
  rw [← exp_nat_mul]
  refine exp_le_exp.mpr ?_
  have b0 : 0 ≤ (n : ℝ) / D := by positivity
  have n1 := B.n_big
  push_cast
  have c1 : ((n : ℝ) + 1) * (4 * η) ≤ 2 * n * (4 * η) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have c2 : 2 * (n : ℝ) * (4 * η) = 8 * (η * D) * ((n : ℝ) / D) := by
    conv_lhs => rw [B.n_eq]
    ring
  have c3 : 8 * (η * D) * ((n : ℝ) / D) ≤ 8 * (1 / 1000) * ((n : ℝ) / D) :=
    mul_le_mul_of_nonneg_right (by linarith) b0
  linarith

private lemma root_gap :
    dd n D + 2 * del n D ≤ 99 / 100 * exp (-((n : ℝ) / D / 2)) := by
  have D1 := B.D1
  have r := B.ratio
  set s := exp (-((n : ℝ) / D / 2)) with hs
  have s0 : 0 < s := exp_pos _
  have a : (D : ℝ) ≤ 2 * exp ((n : ℝ) / D / 2) := by linarith [add_one_le_exp ((n : ℝ) / D / 2)]
  have b : s * D ≤ 2 := by
    calc _ ≤ s * (2 * exp ((n : ℝ) / D / 2)) := mul_le_mul_of_nonneg_left a s0.le
      _ = 2 * (s * exp ((n : ℝ) / D / 2)) := by ring
      _ = 2 := by rw [hs, ← exp_add]; simp
  have c : s * 1000 ≤ s * D := mul_le_mul_of_nonneg_left (by linarith) s0.le
  have ds : dd n D = s * s := by rw [hs, dd, ← exp_add]; congr 1; ring
  have Δs : del n D ≤ s * s := by rw [← ds]; exact exp_le_exp.mpr (by linarith)
  have e : s * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right (by linarith) s0.le
  linarith

end Big

section columns
variable {w : Equiv.Perm (W n) → ℝ} (hw : Weight w) {S : Finset (W n)} {e : ℝ}
  (he : e ≤ 1 / 1000) (hη' : η ≤ 1 / 1000)
  {R : W n → W n → Prop} {v : W n} (hR : (#{a | ¬R a v} : ℝ) ≤ η * 2 ^ n)
  (hsw : ∀ (T : Finset (W n)) (A : Equiv.Perm (W n) → Prop) (x a : W n), (#T : ℝ) ≤ e * 2 ^ n →
    Reads T A → x ∉ S → x ∉ T → (1 - 4 * e) * 2 ^ n * Pr w (fun σ => A σ ∧ σ x = a) ≤ Pr w A)
include hw he hη' hR hsw

private lemma hit_ball {T : Finset (W n)} {A : Equiv.Perm (W n) → Prop} (hA : Reads T A)
    (P : Finset (W n)) : (∀ x ∈ P, x ∉ S ∧ x ∉ T) → (#(P ∪ T) : ℝ) ≤ e * 2 ^ n →
    (1 - 2 * η) ^ #P * Pr w A ≤ Pr w fun σ => A σ ∧ ∀ x ∈ P, R (σ x) v := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  induction P using Finset.induction_on with
  | empty => intro _ _; simp
  | insert x P hx ih =>
    intro hP hc
    have hc' : (#(P ∪ T) : ℝ) ≤ e * 2 ^ n := le_trans (by
      exact_mod_cast card_le_card (union_subset_union_left (subset_insert _ _))) hc
    have a := ih (fun z hz => hP z (mem_insert_of_mem hz)) hc'
    let A' (σ : Equiv.Perm (W n)) : Prop := A σ ∧ ∀ x ∈ P, R (σ x) v
    have hA' : Reads (P ∪ T) A' := fun σ τ h hσ =>
      ⟨hA σ τ (fun z hz => h z (mem_union_right _ hz)) hσ.1, fun z hz => by
        rw [← h z (mem_union_left _ hz)]; exact hσ.2 z hz⟩
    have xT : x ∉ P ∪ T := by
      rw [mem_union, not_or]; exact ⟨hx, (hP x (mem_insert_self _ _)).2⟩
    have miss : Pr w (fun σ => A' σ ∧ ¬R (σ x) v) ≤ 2 * η * Pr w A' := by
      have b : Pr w (fun σ => A' σ ∧ ¬R (σ x) v) ≤
          ∑ a with ¬R a v, Pr w (fun σ => A' σ ∧ σ x = a) := by
        refine (Pr_mono hw fun σ _ h => ?_).trans
          (Pr_exists hw {a | ¬R a v} fun a σ => A' σ ∧ σ x = a)
        exact ⟨σ x, mem_filter.mpr ⟨mem_univ _, h.2⟩, h.1, rfl⟩
      have p0 := Pr_nonneg hw A'
      have c : ∀ a ∈ ({a | ¬R a v} : Finset (W n)),
          Pr w (fun σ => A' σ ∧ σ x = a) ≤ 2 * Pr w A' / 2 ^ n := by
        intro a _
        have := hsw (P ∪ T) A' x a hc' hA' (hP x (mem_insert_self _ _)).1 xT
        have q0 := Pr_nonneg hw fun σ => A' σ ∧ σ x = a
        rw [le_div_iff₀ m0]
        have : 1 / 2 * (2 ^ n * Pr w fun σ => A' σ ∧ σ x = a) ≤ Pr w A' := by
          refine le_trans ?_ this
          rw [mul_assoc]
          gcongr
          linarith
        linarith
      refine b.trans ((sum_le_card_nsmul _ _ _ c).trans ?_)
      rw [nsmul_eq_mul]
      calc
        _ ≤ η * 2 ^ n * (2 * Pr w A' / 2 ^ n) := by gcongr
        _ = _ := by field_simp
    have total : Pr w A' ≤ Pr w (fun σ => A' σ ∧ ¬R (σ x) v) +
        Pr w fun σ => A σ ∧ ∀ z ∈ insert x P, R (σ z) v := by
      refine (Pr_mono hw fun σ _ h => ?_).trans (Pr_or hw _ _)
      by_cases hx : R (σ x) v
      · refine Or.inr ⟨h.1, fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        exacts [hx, h.2 z hz]
      · exact Or.inl ⟨h, hx⟩
    rw [card_insert_of_notMem hx, pow_succ']
    have p : 0 ≤ 1 - 2 * η := by linarith
    calc
      _ = (1 - 2 * η) * ((1 - 2 * η) ^ #P * Pr w A) := by ring
      _ ≤ (1 - 2 * η) * Pr w A' := by gcongr
      _ ≤ _ := by linarith

private lemma miss_joint {H : W n → Prop} (hH : ∀ y, H y → ∀ o, ngb y o ∉ S) {s : ℝ} (hs : s ≤ 1)
    (hs' : s ≤ (1 - 2 * η) ^ (n + 1)) (Y : Finset (W n)) :
    (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z) → (#Y : ℝ) * (n + 1) ≤ e * 2 ^ n →
    Pr w (fun σ => ∀ y ∈ Y, v ∉ row R σ y) ≤ ∏ y ∈ Y, if H y then 1 - s else 1 := by
  induction Y using Finset.induction_on with
  | empty => intro _ _; simpa using Pr_le_one hw _
  | insert y Y hy ih =>
    intro hY hc
    have cY : ((#(insert y Y) : ℕ) : ℝ) = #Y + 1 := by rw [card_insert_of_notMem hy]; push_cast; rfl
    rw [cY] at hc
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have a := ih (fun u hu z hz => hY u (mem_insert_of_mem hu) z (mem_insert_of_mem hz))
      (le_trans (by gcongr; linarith) hc)
    let T : Finset (W n) := Y.biUnion fun z => univ.image (ngb z)
    let P : Finset (W n) := univ.image (ngb y)
    let A (σ : Equiv.Perm (W n)) : Prop := ∀ z ∈ Y, v ∉ row R σ z
    have cb (z : W n) : #(univ.image (ngb z)) = n + 1 := by
      rw [card_image_of_injective _ (ngb_injective z)]; simp
    have hA : Reads T A := by
      intro σ τ h hσ z hz hv
      refine hσ z hz (mem_filter.mpr ⟨mem_univ _, fun o => ?_⟩)
      change R (σ (ngb z o)) v
      rw [h _ (mem_biUnion.mpr ⟨z, hz, mem_image_of_mem _ (mem_univ o)⟩)]
      exact (mem_filter.mp hv).2 o
    have drop : Pr w (fun σ => ∀ z ∈ insert y Y, v ∉ row R σ z) ≤ Pr w A :=
      Pr_mono hw fun σ _ h z hz => h z (mem_insert_of_mem hz)
    rw [prod_insert hy]
    have pr0 : 0 ≤ Pr w A := Pr_nonneg hw _
    split_ifs with hHy
    swap
    · rw [one_mul]; exact drop.trans a
    have ball := hit_ball hw he hη' hR hsw hA P (fun x hx => by
      obtain ⟨o, _, rfl⟩ := mem_image.mp hx
      refine ⟨hH y hHy o, fun hT => ?_⟩
      obtain ⟨z, hz, hT⟩ := mem_biUnion.mp hT
      obtain ⟨o', _, ho'⟩ := mem_image.mp hT
      have h1 := hY y (mem_insert_self _ _) z (mem_insert_of_mem hz) (by rintro rfl; exact hy hz)
      have h2 := hammingDist_triangle y (ngb y o) z
      have h3 := dist_ngb y o
      have h4 := dist_ngb z o'
      rw [ho', hammingDist_comm] at h4
      omega) (by
      refine le_trans ?_ hc
      have c1 : #(P ∪ T) ≤ (n + 1) + #Y * (n + 1) := by
        refine (card_union_le _ _).trans (add_le_add (cb y).le (card_biUnion_le.trans ?_))
        exact (sum_le_card_nsmul _ _ (n + 1) fun z _ => (cb z).le).trans_eq (by simp)
      calc (#(P ∪ T) : ℝ) ≤ ((n : ℝ) + 1) + #Y * (n + 1) := by exact_mod_cast c1
        _ = _ := by ring)
    rw [cb y] at ball
    have total : Pr w A ≥ Pr w (fun σ => ∀ z ∈ insert y Y, v ∉ row R σ z) +
        Pr w fun σ => A σ ∧ ∀ x ∈ P, R (σ x) v := by
      rw [Pr, Pr, Pr, ← E_add]
      refine E_mono hw fun σ => ?_
      by_cases h : ∀ x ∈ P, R (σ x) v
      · have : ¬∀ z ∈ insert y Y, v ∉ row R σ z := fun hn => hn y (mem_insert_self _ _)
          (mem_filter.mpr ⟨mem_univ _, fun o => h _ (mem_image_of_mem _ (mem_univ o))⟩)
        rw [ind_neg this, zero_add]
        exact ind_mono fun h => h.1
      · have : ¬(A σ ∧ ∀ x ∈ P, R (σ x) v) := fun hn => h hn.2
        rw [ind_neg this, add_zero]
        exact ind_mono fun h z hz => h z (mem_insert_of_mem hz)
    calc
      _ ≤ Pr w A - s * Pr w A := by
        have := mul_le_mul_of_nonneg_right hs' pr0
        linarith
      _ = (1 - s) * Pr w A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by linarith)

end columns

/-- Two permutations placing the cube in a dense relation. -/
theorem exists_pair (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop}
    (hR : DenseRel η R) (c : Columns R D L) :
    ∃ f g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y) := by
  have D1 := B.D1
  have n1 := B.n_big
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have Δ0 : 0 < del n D := exp_pos _
  have cW : ((Fintype.card (W n) : ℕ) : ℝ) = 2 ^ n := by simp
  have L1 : 1 ≤ L := by
    by_contra h
    have := B.hL'; have := B.hn
    have h : L = 0 := by omega
    subst h
    have : D ^ 1 ≤ D ^ 2 := Nat.pow_le_pow_right (by have := B.hD; omega) (by norm_num)
    simp only [zero_add] at *; omega
  obtain ⟨V, hC, hF, hF0⟩ := exists_samples (Q := Q) B X hR.1 c
  obtain ⟨w, r, S, hw, r0, hl, hsw, hj, hG, hS⟩ := exists_first B hR.2 hC (fun j hj => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hF0.2.2 (by norm_num)
    · exact (hF 1 le_rfl L1).2.2 le_rfl)
  set h := X.height R V with hh
  have e1 : 1 / (D : ℝ) ^ 2 ≤ 1 / 1000 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have Ke : (K : ℝ) * (n + 1) ≤ 1 / (D : ℝ) ^ 2 * 2 ^ n := by
    have a : (K : ℝ) * (n + 1) ≤ K * (n + 1) ^ 2 := by
      gcongr; nlinarith
    have b : del n D ≤ 1 / (D : ℝ) ^ 2 := B.del_small.trans
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (D : ℝ)]))
    exact a.trans (B.ball.trans (by gcongr))
  have tests := B.tests
  have K1 : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      rw [h] at tests
      have : (1 : ℝ) ≤ 2 ^ (n * ((n + 1) * Q)) := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, mul_zero, neg_zero, exp_zero, mul_one] at tests
      nlinarith
    · exact_mod_cast h
  let E1 := exp (-(del n D * K))
  have E0 : 0 < E1 := exp_pos _
  have tE : (2 : ℝ) ^ (n * ((n + 1) * Q)) * E1 ≤ 1 / 1000 := by
    refine le_trans ?_ tests
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have mE : (2 : ℝ) ^ n * E1 ≤ 1 / 1000 := by
    refine le_trans ?_ tE
    gcongr
    · norm_num
    · have := B.Qpos
      nlinarith [Nat.zero_le n, Nat.mul_le_mul (Nat.le_add_left 1 n) this]
  have comp (A : W n → (Option (Fin n) → W n) → Prop) (Y : Finset (W n)) (hc : #Y ≤ K)
      (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 < hammingDist y z) :
      Pr w (fun σ => ∀ y ∈ Y, A y fun o => σ (ngb y o)) ≤
        ∏ y ∈ Y, rate R (gam n D (h y)) (A y) (X.F (h y) y) V :=
    compare_rate hw r0 hj hG Y hY (le_trans (by gcongr) Ke) A (fun y => X.F (h y) y) V hl
  have deg (y : W n) : (#{z | hammingDist y z ≤ 2} : ℝ) * K ≤ del n D * (Fintype.card (W n) : ℝ) := by
    rw [cW, mul_comm]
    refine le_trans ?_ B.ball
    gcongr
    exact_mod_cast ball_two y
  -- the rows
  have p1 : Pr w (fun σ => ∃ y, Small R D fun o => σ (ngb y o)) ≤ 1 / 1000 := by
    have := Pr_exists_le hw (fun y σ => Small R D fun o => σ (ngb y o)) (c := exp (-(3 * n)))
      fun y => ?_
    · rw [cW] at this
      refine this.trans (le_trans ?_ B.rows)
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · have a := comp (fun _ => Small R D) {y} (by rw [card_singleton]; exact_mod_cast K1) (by simp)
      simp only [mem_singleton, forall_eq, prod_singleton] at a
      refine a.trans ?_
      rcases Nat.eq_zero_or_pos (h y) with h0 | h0
      · rw [h0]; exact hF0.1 y ((X.l_le_height R V y).trans h0.le)
      · exact (hF (h y) h0 (X.height_le hC (xi_top B.hD B.hL' (by
          have := B.hn; have := B.hD; nlinarith)) y)).1 y (X.l_le_height R V y)
  -- the tests
  let bad (T : Fin Q → Option (Fin n) → W n) (σ : Equiv.Perm (W n)) : Prop :=
    dd n D * 2 ^ n ≤ #(cover R T) ∧ (#(cover R T) : ℝ) ≤ 2 ^ n - dd n D * 2 ^ n ∧
      #(cover R T) < #{y | Meets R D (cover R T) fun o => σ (ngb y o)}
  have p2 : Pr w (fun σ => ∃ T, bad T σ) ≤ 1 / 1000 := by
    have := Pr_exists_le hw (fun T σ => bad T σ) (c := E1) fun T => ?_
    · refine this.trans (le_trans (le_of_eq ?_) tE)
      congr 1
      simp [← pow_mul, mul_assoc]
    · by_cases hT : dd n D * 2 ^ n ≤ #(cover R T) ∧ (#(cover R T) : ℝ) ≤ 2 ^ n - dd n D * 2 ^ n
      swap
      · refine (Pr_mono hw (B := fun _ => False) fun σ _ hσ => hT ⟨hσ.1, hσ.2.1⟩).trans ?_
        rw [Pr]; simp only [ind_neg not_false]
        rw [E_const hw]; exact E0.le
      have a := separated_tail (conf := fun y z : W n => hammingDist y z ≤ 2)
        (X := fun y σ => ind (Meets R D (cover R T) fun o => σ (ngb y o))) hw
        (fun y => rate R (gam n D (h y)) (Meets R D (cover R T)) (X.F (h y) y) V) K (del n D)
        (fun _ _ => ind_nonneg _) (fun _ _ => ind_le_one _)
        (fun y => rate_nonneg (gam_pos _ _ _).le _ _ _) (fun y => by simp)
        (fun y z h => by rwa [hammingDist_comm]) Δ0 (fun y => by convert deg y) fun Y hc hY => by
          have := comp (fun _ => Meets R D (cover R T)) Y hc fun y hy z hz hyz =>
            not_le.mp (hY y hy z hz hyz)
          simpa only [Pr, ind_forall] using this
      refine (Pr_mono hw fun σ _ hσ => ?_).trans a
      rw [cW, sum_ind]
      refine (sum_levels B X hC hF hF0 T hT.1 hT.2).trans ?_
      exact_mod_cast hσ.2.2.le
  -- the columns
  let s := exp (-((n : ℝ) / D / 2))
  have s1 : s ≤ 1 := exp_le_one_iff.mpr (by have := B.ratio; linarith)
  have p3 : Pr w (fun σ => ∃ v, (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n) ≤ 1 / 1000 := by
    have := Pr_exists_le hw (fun v σ => (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n) (c := E1)
      fun v => ?_
    · rw [cW] at this; exact this.trans mE
    · have a := separated_tail (conf := fun y z : W n => hammingDist y z ≤ 2)
        (X := fun y (σ : Equiv.Perm (W n)) => ind (v ∉ row R σ y)) hw
        (fun y => if h y = 0 then 1 - s else 1) K (del n D)
        (fun _ _ => ind_nonneg _) (fun _ _ => ind_le_one _)
        (fun y => by split_ifs <;> linarith) (fun y => by simp)
        (fun y z h => by rwa [hammingDist_comm]) Δ0 (fun y => by convert deg y) fun Y hc hY => by
          have := miss_joint hw e1 B.miss.2 (hR.2 v) hsw (H := fun y => h y = 0) hS s1 B.root_le Y
            (fun y hy z hz hyz => not_le.mp (hY y hy z hz hyz)) (le_trans (by gcongr) Ke)
          simp only [Pr, ind_forall] at this
          convert this
      refine (Pr_mono hw fun σ _ hσ => ?_).trans a
      rw [cW, sum_ind]
      have cu : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
      have t1 : (#{y | v ∈ row R σ y} : ℝ) + #{y | v ∉ row R σ y} = 2 ^ n := by
        rw [← cu]
        exact_mod_cast card_filter_add_card_filter_not (s := univ) fun y => v ∈ row R σ y
      have t2 : ∑ y, (if h y = 0 then 1 - s else 1) = 2 ^ n - #{y | h y = 0} * s := by
        have (y : W n) : (if h y = 0 then 1 - s else 1) = 1 - s * ind (h y = 0) := by
          unfold ind; split_ifs <;> ring
        simp only [this]
        rw [sum_sub_distrib, ← mul_sum, sum_ind, sum_const, nsmul_eq_mul, cu]; ring
      have k1 := mul_le_mul_of_nonneg_right B.root_gap m0.le
      have k2 := mul_le_mul_of_nonneg_right (X.zero_count B.hD hC) (exp_pos (-((n : ℝ) / D / 2))).le
      rw [t2]
      linarith
  obtain ⟨σ, _, hσ⟩ := exists_good hw (A := fun σ => (∃ y, Small R D fun o => σ (ngb y o)) ∨
      (∃ T, bad T σ) ∨ ∃ v, (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n) (by
    refine (Pr_or hw _ _).trans_lt ?_
    have := Pr_or hw (fun σ => ∃ T, bad T σ)
      fun σ => ∃ v, (#{y | v ∈ row R σ y} : ℝ) < dd n D * 2 ^ n
    linarith)
  simp only [not_or, not_exists] at hσ
  obtain ⟨q1, q2, q3⟩ := hσ
  obtain ⟨g, hg⟩ := second_placement R σ (d := dd n D * 2 ^ n) (q := qq n D * 2 ^ n) Q
    (mul_pos (exp_pos _) m0)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [B.ratio])) m0.le)
    (by rw [← mul_assoc]; exact le_mul_of_one_le_left m0.le B.hQ)
    (fun y => not_lt.mp (q1 y)) (fun v => not_lt.mp (q3 v)) fun T h1 h2 => by
      by_contra hn
      exact q2 T ⟨h1, h2, not_le.mp hn⟩
  exact ⟨σ, g, hg⟩

end SpanningCube
