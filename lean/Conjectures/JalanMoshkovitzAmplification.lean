import Conjectures.JalanMoshkovitzCore
import Conjectures.JalanMoshkovitzGroups

/-!
# Jalan–Moshkovitz: Variable-Error Schedule, Collision Avoidance, and Involution Symmetrization

Formalizes the core combinatorial and Fourier theorems of
`results/jalan-moshkovitz-abelian-bias/amplification.md`:
1. The double conflict-free register schedule `regSchedule`
   (`regSchedule_sublist_hasUniqueAdjPair`, `amplification.md` §"Parameters and the walk"):
   every contiguous interval of length at least `2` contains two adjacent elements each occurring
   once in that interval.
2. Projection-expansion exponent inequality (`projExponent_ge`): every one of the `2^t`
   expansion terms in `D_t V_t (P + Z) ⋯ V_1 (P + Z)` yields `λ`-exponent at least `t - 1`.
3. Parameter word-count inequalities (`amplification_word_count_ineqs`).
4. Collision-free variable assignment (`exists_collision_free_assignment`) for `N > 16 M²`
   via finite counting over independent variables in `H`.
5. `T_2 = ker(2 : H → H)` involution symmetrization: distinctness of all `2 M` outputs,
   symmetry, exact Fourier identity, `1_{T_2}` annihilator character expansion, and bias bound
   `charBias χ S ≤ ε` (`amplification_symmetrize_bias`).
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Double conflict-free register schedule (`amplification.md`) -/

/-- Recursive register schedule from `amplification.md`:
    `regSchedule 0 = []`, `regSchedule (j + 1) = regSchedule j ++ [2*j + 1, 2*j + 2] ++ regSchedule j`. -/
def regSchedule : ℕ → List ℕ
  | 0 => []
  | j + 1 => regSchedule j ++ [2 * j + 1, 2 * j + 2] ++ regSchedule j

theorem regSchedule_length (j : ℕ) : (regSchedule j).length = 2 * (2 ^ j - 1) := by
  induction j with
  | zero => simp [regSchedule]
  | succ j ih =>
    simp only [regSchedule, List.length_append, List.length_cons, List.length_nil, ih]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega

theorem regSchedule_mem_le (j x : ℕ) (hx : x ∈ regSchedule j) : 1 ≤ x ∧ x ≤ 2 * j := by
  induction j with
  | zero => simp [regSchedule] at hx
  | succ j ih =>
    simp only [regSchedule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | (rfl | rfl)) | h
    · have ⟨h1, h2⟩ := ih h; omega
    · omega
    · omega
    · have ⟨h1, h2⟩ := ih h; omega

/-- Predicate asserting that `w` has two adjacent elements each occurring with count `1` in `w`. -/
def HasUniqueAdjPair (w : List ℕ) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < w.length,
    w.count (w[i]'(Nat.lt_of_succ_lt hi)) = 1 ∧
    w.count (w[i + 1]'hi) = 1

theorem hasUniqueAdjPair_of_length_two {a b : ℕ} (hab : a ≠ b) :
    HasUniqueAdjPair [a, b] := by
  refine ⟨0, by simp, ?_, ?_⟩
  · simp [hab]
  · simp [hab]

private theorem hasUniqueAdjPair_append_right {u v : List ℕ}
    (hu : HasUniqueAdjPair u) (hdisj : ∀ x ∈ u, x ∉ v) :
    HasUniqueAdjPair (u ++ v) := by
  rcases hu with ⟨i, hi, hc1, hc2⟩
  refine ⟨i, by simp; omega, ?_, ?_⟩
  · have hmem : u[i]'(Nat.lt_of_succ_lt hi) ∈ u := List.getElem_mem _
    have hnot : u[i]'(Nat.lt_of_succ_lt hi) ∉ v := hdisj _ hmem
    rw [List.getElem_append_left (Nat.lt_of_succ_lt hi), List.count_append,
      List.count_eq_zero.mpr hnot, add_zero]
    exact hc1
  · have hmem : u[i + 1]'hi ∈ u := List.getElem_mem _
    have hnot : u[i + 1]'hi ∉ v := hdisj _ hmem
    rw [List.getElem_append_left hi, List.count_append,
      List.count_eq_zero.mpr hnot, add_zero]
    exact hc2

private theorem hasUniqueAdjPair_append_left {u v : List ℕ}
    (hv : HasUniqueAdjPair v) (hdisj : ∀ x ∈ v, x ∉ u) :
    HasUniqueAdjPair (u ++ v) := by
  rcases hv with ⟨i, hi, hc1, hc2⟩
  refine ⟨u.length + i, by simp; omega, ?_, ?_⟩
  · have hmem : v[i]'(Nat.lt_of_succ_lt hi) ∈ v := List.getElem_mem _
    have hnot : v[i]'(Nat.lt_of_succ_lt hi) ∉ u := hdisj _ hmem
    have hge : u.length ≤ u.length + i := Nat.le_add_right _ _
    rw [List.getElem_append_right hge]
    have hsub : u.length + i - u.length = i := by omega
    simp only [hsub, List.count_append, List.count_eq_zero.mpr hnot, zero_add]
    exact hc1
  · have hmem : v[i + 1]'hi ∈ v := List.getElem_mem _
    have hnot : v[i + 1]'hi ∉ u := hdisj _ hmem
    have hge : u.length ≤ u.length + i + 1 := by omega
    rw [List.getElem_append_right hge]
    have hsub : u.length + i + 1 - u.length = i + 1 := by omega
    simp only [hsub, List.count_append, List.count_eq_zero.mpr hnot, zero_add]
    exact hc2

/-- **Double conflict-free property** (`amplification.md`): every contiguous sublist of
    `regSchedule j` of length at least `2` contains two adjacent elements each occurring once. -/
theorem regSchedule_sublist_hasUniqueAdjPair (j : ℕ) :
    ∀ {lo hi : ℕ}, lo + 2 ≤ hi → hi ≤ (regSchedule j).length →
      HasUniqueAdjPair (((regSchedule j).drop lo).take (hi - lo)) := by
  induction j with
  | zero =>
    intro lo hi h2 hle
    simp [regSchedule] at hle; omega
  | succ j ih =>
    intro lo hi h2 hle
    set L := regSchedule j
    set n := L.length
    set a := 2 * j + 1
    set b := 2 * j + 2
    have ha_not : a ∉ L := fun h => by have := (regSchedule_mem_le j a h).2; omega
    have hb_not : b ∉ L := fun h => by have := (regSchedule_mem_le j b h).2; omega
    have hab : a ≠ b := by omega
    have hsched : regSchedule (j + 1) = L ++ ([a, b] ++ L) := by
      simp [regSchedule, L, a, b, List.append_assoc]
    have hlen_eq : (regSchedule (j + 1)).length = n + 2 + n := by
      rw [hsched]; simp [n]; omega
    rw [hlen_eq] at hle
    -- Helper: extract slice from `u ++ v`
    have hmem_slice : ∀ (xs : List ℕ) (p q x : ℕ), x ∈ (xs.drop p).take q → x ∈ xs :=
      fun xs p q x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
    by_cases hhi_le : hi ≤ n
    · -- Case 1: completely inside the left copy of `L`
      have hslice : (((regSchedule (j + 1)).drop lo).take (hi - lo)) = (L.drop lo).take (hi - lo) := by
        rw [hsched, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      rw [hslice]
      exact ih h2 hhi_le
    · by_cases hlo_ge : n + 2 ≤ lo
      · -- Case 2: completely inside the right copy of `L`
        have hslice : (((regSchedule (j + 1)).drop lo).take (hi - lo)) =
            (L.drop (lo - (n + 2))).take ((hi - (n + 2)) - (lo - (n + 2))) := by
          have hrew : regSchedule (j + 1) = (L ++ [a, b]) ++ L := rfl
          have hlen_ab : (L ++ [a, b]).length = n + 2 := by simp [n]
          rw [hrew, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen_ab]
          congr 1; omega
        rw [hslice]
        exact ih (by omega) (by omega)
      · by_cases hboth : lo ≤ n ∧ n + 2 ≤ hi
        · -- Case 3: contains the central pair `[a, b]`
          set pre := (L.drop lo).take (n - lo)
          set suf := L.take (hi - (n + 2))
          have hslice : (((regSchedule (j + 1)).drop lo).take (hi - lo)) = pre ++ ([a, b] ++ suf) := by
            have hdrop : (regSchedule (j + 1)).drop lo = L.drop lo ++ ([a, b] ++ L) := by
              rw [hsched, List.drop_append_of_le_length (by omega)]
            rw [hdrop]
            have hpre_eq : pre = L.drop lo := by
              dsimp [pre]; rw [List.take_of_length_le (by simp [n])]
            rw [hpre_eq, List.take_append, List.take_of_length_le (by simp; omega),
              List.length_drop]
            have hrem : hi - lo - (n - lo) = 2 + (hi - (n + 2)) := by omega
            rw [show L.length = n from rfl, hrem, List.take_append,
              List.take_of_length_le (by simp), List.length_cons, List.length_cons, List.length_nil]
            have hsub2 : 2 + (hi - (n + 2)) - 2 = hi - (n + 2) := by omega
            rw [hsub2]
          rw [hslice]
          refine ⟨pre.length, by simp, ?_, ?_⟩
          · have hidx1 : (pre ++ ([a, b] ++ suf))[pre.length]'(by simp) = a := by
              rw [List.getElem_append_right le_rfl]
              simp
            rw [hidx1, List.count_append, List.count_append,
              List.count_eq_zero.mpr (fun h => ha_not (hmem_slice L lo (n - lo) a h)),
              List.count_eq_zero.mpr (fun h => ha_not (List.mem_of_mem_take h))]
            simp [hab]
          · have hidx2 : (pre ++ ([a, b] ++ suf))[pre.length + 1]'(by simp) = b := by
              rw [List.getElem_append_right (Nat.le_succ _)]
              have hsub : pre.length + 1 - pre.length = 1 := by omega
              simp [hsub]
            rw [hidx2, List.count_append, List.count_append,
              List.count_eq_zero.mpr (fun h => hb_not (hmem_slice L lo (n - lo) b h)),
              List.count_eq_zero.mpr (fun h => hb_not (List.mem_of_mem_take h))]
            simp [hab]
        · -- Remaining boundary cases: either `lo ≤ n ∧ hi = n + 1`, or `lo = n + 1 ∧ n + 2 ≤ hi`
          by_cases hcase4 : lo ≤ n
          · have hhi_eq : hi = n + 1 := by omega
            have hslice : (((regSchedule (j + 1)).drop lo).take (hi - lo)) =
                (L.drop lo).take (n - lo) ++ [a] := by
              have hdrop : (regSchedule (j + 1)).drop lo = L.drop lo ++ ([a, b] ++ L) := by
                rw [hsched, List.drop_append_of_le_length (by omega)]
              rw [hdrop, List.take_append, List.take_of_length_le (by simp; omega),
                List.length_drop, show L.length = n from rfl]
              have hrem : hi - lo - (n - lo) = 1 := by omega
              have hpre : (L.drop lo).take (n - lo) = L.drop lo :=
                List.take_of_length_le (by simp [n])
              rw [hpre, hrem]
              simp
            rw [hslice]
            by_cases hlen2 : lo + 2 ≤ n
            · exact hasUniqueAdjPair_append_right (ih hlen2 le_rfl) (fun x hx => by
                simp only [List.mem_singleton]
                intro hxa; subst hxa
                exact ha_not (hmem_slice L lo (n - lo) a hx))
            · have hlo_eq : lo + 1 = n := by omega
              have hpre1 : (L.drop lo).take (n - lo) = [L[lo]'(by omega)] := by
                have h1 : n - lo = 1 := by omega
                rw [h1]
                have hlen_drop : (L.drop lo).length = 1 := by simp; omega
                match hEq : L.drop lo with
                | [] => rw [hEq] at hlen_drop; simp at hlen_drop
                | x :: xs =>
                  have hx : x = L[lo]'(by omega) := by
                    have := congrArg (fun l => l[0]?) hEq
                    simp [show lo < L.length by omega] at this
                    exact this.symm
                  simp [hx]
              rw [hpre1]
              have hne : L[lo]'(by omega) ≠ a := fun h => ha_not (h ▸ List.getElem_mem _)
              exact hasUniqueAdjPair_of_length_two hne
          · have hlo_eq : lo = n + 1 := by omega
            have hhi_ge : n + 3 ≤ hi := by omega
            have hslice : (((regSchedule (j + 1)).drop lo).take (hi - lo)) =
                [b] ++ L.take (hi - (n + 2)) := by
              have hrew : regSchedule (j + 1) = (L ++ [a]) ++ ([b] ++ L) := by
                rw [hsched]; simp [List.append_assoc]
              have hdrop : (regSchedule (j + 1)).drop lo = [b] ++ L := by
                rw [hrew, List.drop_append_of_le_length (by simp; omega)]
                simp [n, hlo_eq]
              rw [hdrop, List.take_append, List.take_of_length_le (by simp; omega)]
              have hrem : hi - lo - 1 = hi - (n + 2) := by omega
              simp [hrem]
            rw [hslice]
            by_cases hlen2 : n + 4 ≤ hi
            · have hsub := ih (lo := 0) (hi := hi - (n + 2)) (by omega) (by omega)
              simp only [List.drop_zero, Nat.sub_zero] at hsub
              exact hasUniqueAdjPair_append_left hsub (fun x hx => by
                simp only [List.mem_singleton]
                intro hxb; subst hxb
                exact hb_not (List.mem_of_mem_take hx))
            · have hhi_eq : hi - (n + 2) = 1 := by omega
              have hLpos : 0 < L.length := by omega
              have hsuf1 : L.take (hi - (n + 2)) = [L[0]'hLpos] := by
                rw [hhi_eq]
                match L, hLpos with
                | x :: _, _ => simp
              rw [hsuf1]
              have hne : b ≠ L[0]'hLpos := fun h => hb_not (h.symm ▸ List.getElem_mem _)
              exact hasUniqueAdjPair_of_length_two hne

/-! ## 2. Projection expansion exponent inequality (`amplification.md`) -/

/-- Exact exponent earned by a binary projection pattern `mask : List Bool` (reading `true = P`,
    `false = Z`) followed by the terminal projection `P`, matching `amplification.md` and
    `check_walk.py`. -/
def projExponentAux (run : ℕ) (gap : ℕ) (seenP : Bool) : List Bool → ℕ
  | [] =>
      -- Terminal P at the end
      if !seenP then gap
      else if gap = 0 then 4 * ((run + 1) / 2)
      else 4 * (run / 2) + (gap + 4)
  | true :: rest =>
      if !seenP then gap + projExponentAux 0 0 true rest
      else if gap = 0 then projExponentAux (run + 1) 0 true rest
      else 4 * (run / 2) + (gap + 4) + projExponentAux 0 0 true rest
  | false :: rest =>
      projExponentAux run (gap + 1) seenP rest

/-- Total `λ`-exponent of a projection expansion term of length `t`. -/
def projExponent (mask : List Bool) : ℕ :=
  projExponentAux 0 0 false mask

private theorem projExponentAux_ge_true :
    ∀ (rest : List Bool) (run gap : ℕ),
      (if gap = 0 then run + rest.length else 4 * (run / 2) + gap + 3 + rest.length) ≤
        projExponentAux run gap true rest := by
  intro rest
  induction rest with
  | nil =>
    intro run gap
    simp only [projExponentAux, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_nil]
    split_ifs with h
    · omega
    · omega
  | cons b rest ih =>
    intro run gap
    cases b
    · -- `false`: increments `gap`
      simp only [projExponentAux, List.length_cons]
      have h := ih run (gap + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
      split_ifs with hg
      · subst hg
        omega
      · omega
    · -- `true`: hits a projection `P`
      simp only [projExponentAux, List.length_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hg
      · subst hg
        have h := ih (run + 1) 0
        simp only [↓reduceIte] at h
        omega
      · have h := ih 0 0
        simp only [↓reduceIte] at h
        omega

/-- **Projection expansion exponent bound** (`amplification.md`): for every `mask : List Bool`
    of length `t`, the earned `λ`-exponent is at least `t - 1`. -/
theorem projExponent_ge (mask : List Bool) : mask.length - 1 ≤ projExponent mask := by
  unfold projExponent
  have haux : ∀ (rest : List Bool) (gap : ℕ),
      gap + rest.length - 1 ≤ projExponentAux 0 gap false rest := by
    intro rest
    induction rest with
    | nil =>
      intro gap
      simp [projExponentAux]
    | cons b rest ih =>
      intro gap
      cases b
      · simp only [projExponentAux, List.length_cons]
        have h := ih (gap + 1)
        omega
      · simp only [projExponentAux, List.length_cons, Bool.not_false, ↓reduceIte]
        have h := projExponentAux_ge_true rest 0 0
        simp only [↓reduceIte, zero_add] at h
        omega
  simpa using haux mask 0

/-! ## 3. Parameter word-count inequalities (`amplification.md`) -/

/-- Minimality of `t ≥ 2` with `2^t * (5/p)^(t-1) ≤ ε/2` implies
    `(p / 10)^t ≤ (p / 10)^2 * (4 / ε)` and `(p * (p + 1))^t ≤ (p / 10)^(2*t) * 200^t`
    (`amplification.md` §"Number of words"). -/
theorem amplification_word_count_ineqs {p : ℝ} {ε : ℝ} {t : ℕ}
    (hp : 10 < p) (hε0 : 0 < ε) (hε1 : ε < 1) (ht2 : 2 ≤ t)
    (hmin : 2 < t → ε / 2 < (2 : ℝ) ^ (t - 1) * (5 / p) ^ (t - 2)) :
    (p / 10) ^ t ≤ (p / 10) ^ 2 * (4 / ε) ∧
    (p * (p + 1)) ^ t ≤ (p / 10) ^ (2 * t) * (200 : ℝ) ^ t := by
  have hp0 : 0 < p := by linarith
  have hp10 : 0 < p / 10 := by linarith
  constructor
  · by_cases ht : t = 2
    · subst ht
      have h4 : 1 ≤ 4 / ε := by rw [one_le_div hε0]; linarith
      nlinarith [sq_nonneg (p / 10)]
    · have hgt : 2 < t := by omega
      have hprev := hmin hgt
      have hrew : (2 : ℝ) ^ (t - 1) * (5 / p) ^ (t - 2) = 2 * ((p / 10) ^ (t - 2))⁻¹ := by
        have ht1 : t - 1 = (t - 2) + 1 := by omega
        rw [ht1, pow_succ, mul_comm _ (2 : ℝ), mul_assoc, ← mul_pow]
        have hfrac : 2 * (5 / p) = (p / 10)⁻¹ := by field_simp; ring
        rw [hfrac, inv_pow]
      rw [hrew] at hprev
      have hpow_pos : 0 < (p / 10) ^ (t - 2) := pow_pos hp10 _
      have h1 : (p / 10) ^ (t - 2) < 4 / ε := by
        rw [lt_div_iff₀ hε0]
        have h2 := mul_lt_mul_of_pos_right hprev hpow_pos
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow_pos), mul_one] at h2
        linarith
      have hsplit : (p / 10) ^ t = (p / 10) ^ 2 * (p / 10) ^ (t - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (le_of_lt h1) (sq_nonneg _)
  · have hpow : ((p / 10) ^ 2 * 200) ^ t = (p / 10) ^ (2 * t) * (200 : ℝ) ^ t := by
      rw [mul_pow, ← pow_mul]
    rw [← hpow]
    apply pow_le_pow_left₀ (by positivity)
    have : (p / 10) ^ 2 * 200 = 2 * p ^ 2 := by ring
    rw [this]; nlinarith

/-! ## 4. Collision-free variable assignment (`amplification.md`) -/

/-- Exact counting of solutions to a linear equation over a finite abelian group `H` containing
    a variable with coefficient `±1`: exactly `|H|^(V - 1)` assignments satisfy it. -/
private theorem card_linear_eq_with_unit_coeff {H V : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] [Fintype V] [DecidableEq V]
    (c : V → ℤ) (rhs : H) (v₀ : V) (hunit : c v₀ = 1 ∨ c v₀ = -1) :
    (Finset.univ.filter (fun x : V → H => ∑ v : V, c v • x v = rhs)).card * Fintype.card H =
      Fintype.card (V → H) := by
  let Rest := {v : V // v ≠ v₀}
  let e : {x : V → H // ∑ v : V, c v • x v = rhs} ≃ (Rest → H) :=
    { toFun := fun x r => x.1 r.1
      invFun := fun y =>
        let x0 : H := c v₀ • (rhs - ∑ r : Rest, c r.1 • y r)
        ⟨fun v => if h : v = v₀ then x0 else y ⟨v, h⟩, by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          have h1 : c v₀ • (if h : v₀ = v₀ then x0 else y ⟨v₀, h⟩) = rhs - ∑ r : Rest, c r.1 • y r := by
            simp only [↓reduceDIte, x0, smul_smul]
            rcases hunit with h | h <;> simp [h]
          have h2 : ∑ v ∈ Finset.univ.erase v₀, c v • (if h : v = v₀ then x0 else y ⟨v, h⟩) =
              ∑ r : Rest, c r.1 • y r := by
            refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
              (fun v hv => by simp [(Finset.mem_erase.mp hv).1])
          rw [h1, h2, sub_add_cancel]⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext v
        by_cases hv : v = v₀
        · subst hv
          simp only [↓reduceDIte]
          have hsum : c v • x v + ∑ r : Rest, c r.1 • x r.1 = rhs := by
            rw [← hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
            congr 1
            refine Finset.sum_bij (fun r _ => r.1)
              (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          have hcv : c v • x v = rhs - ∑ r : Rest, c r.1 • x r.1 := eq_sub_of_add_eq hsum
          rw [← hcv, smul_smul]
          rcases hunit with h | h <;> simp [h]
        · simp [hv]
      right_inv := fun y => by
        funext r; simp [r.2] }
  have hcard1 : (Finset.univ.filter (fun x : V → H => ∑ v : V, c v • x v = rhs)).card =
      Fintype.card (Rest → H) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hcard2 : Fintype.card (Rest → H) * Fintype.card H = Fintype.card (V → H) := by
    let eSplit : (V → H) ≃ (Rest → H) × H :=
      { toFun := fun x => (fun r => x r.1, x v₀)
        invFun := fun p v => if h : v = v₀ then p.2 else p.1 ⟨v, h⟩
        left_inv := fun x => by funext v; by_cases h : v = v₀ <;> simp [h]
        right_inv := fun ⟨y, h0⟩ => Prod.ext (by funext r; simp [r.2]) (by simp) }
    rw [Fintype.card_congr eSplit, Fintype.card_prod]
  rw [hcard1, hcard2]

/-- **Collision-free assignment existence** (`amplification.md` §"Making the outputs distinct
    and symmetric"): given `M` records `R : Fin M → Finset V` that are pairwise distinct and
    nonempty, offsets `off : Fin M → H`, and `a : H` with `16 * M^2 < |H|`, there exists an
    assignment `x : V → H` such that setting `z u = off u + ∑ v ∈ R u, x v`, all forbidden
    pair collisions `z u - z v ∈ {0, a}` and `z u + z v = 0` (and `z u = 0` when `a = 0`) are
    avoided! -/
theorem exists_collision_free_assignment {H V : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [Fintype V] [DecidableEq V] {M : ℕ} (hN : 16 * M ^ 2 < Fintype.card H)
    (R : Fin M → Finset V) (hR_ne : ∀ u, (R u).Nonempty) (hR_inj : Function.Injective R)
    (off : Fin M → H) (a : H) :
    ∃ x : V → H,
      let z (u : Fin M) : H := off u + ∑ v ∈ R u, x v
      (∀ u v : Fin M, u ≠ v → z u - z v ≠ 0 ∧ z u - z v ≠ a ∧ z u + z v ≠ 0) ∧
      (a = 0 → ∀ u : Fin M, z u ≠ 0) := by
  let zFun (x : V → H) (u : Fin M) : H := off u + ∑ v ∈ R u, x v
  let badDiff0 (u v : Fin M) : Finset (V → H) := Finset.univ.filter (fun x => zFun x u - zFun x v = 0)
  let badDiffA (u v : Fin M) : Finset (V → H) := Finset.univ.filter (fun x => zFun x u - zFun x v = a)
  let badSum0 (u v : Fin M) : Finset (V → H) := Finset.univ.filter (fun x => zFun x u + zFun x v = 0)
  let badZero (u : Fin M) : Finset (V → H) := Finset.univ.filter (fun x => zFun x u = 0)
  have hunit_pair : ∀ u v : Fin M, u ≠ v → ∃ v₀ : V, (v₀ ∈ R u ∧ v₀ ∉ R v) ∨ (v₀ ∉ R u ∧ v₀ ∈ R v) := by
    intro u v huv
    by_contra hnone
    push Not at hnone
    apply huv
    apply hR_inj
    ext w
    have hw := hnone w
    tauto
  have hcard_diff : ∀ (u v : Fin M) (t : H), u ≠ v →
      (Finset.univ.filter (fun x : V → H => zFun x u - zFun x v = t)).card * Fintype.card H =
        Fintype.card (V → H) := by
    intro u v t huv
    obtain ⟨v₀, hv₀⟩ := hunit_pair u v huv
    let c : V → ℤ := fun w => (if w ∈ R u then (1 : ℤ) else 0) - (if w ∈ R v then 1 else 0)
    have hunit : c v₀ = 1 ∨ c v₀ = -1 := by
      rcases hv₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp [c, h1, h2]
      · right; simp [c, h1, h2]
    have hfilt : Finset.univ.filter (fun x : V → H => zFun x u - zFun x v = t) =
        Finset.univ.filter (fun x : V → H => ∑ w : V, c w • x w = t - (off u - off v)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zFun]
      have hsum : ∑ w : V, c w • x w = (∑ w ∈ R u, x w) - (∑ w ∈ R v, x w) := by
        simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum]
      constructor
      · intro h
        rw [← h]; abel
      · intro h
        have h1 := congrArg (· + (off u - off v)) h
        have h2 : (∑ w ∈ R u, x w) - (∑ w ∈ R v, x w) + (off u - off v) =
            (off u + ∑ w ∈ R u, x w) - (off v + ∑ w ∈ R v, x w) := by abel
        rw [h2, sub_add_cancel] at h1
        exact h1
    rw [hfilt]
    exact card_linear_eq_with_unit_coeff c (t - (off u - off v)) v₀ hunit
  have hcard_sum : ∀ (u v : Fin M), u ≠ v →
      (badSum0 u v).card * Fintype.card H = Fintype.card (V → H) := by
    intro u v huv
    obtain ⟨v₀, hv₀⟩ := hunit_pair u v huv
    let c : V → ℤ := fun w => (if w ∈ R u then (1 : ℤ) else 0) + (if w ∈ R v then 1 else 0)
    have hunit : c v₀ = 1 ∨ c v₀ = -1 := by
      rcases hv₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp [c, h1, h2]
      · left; simp [c, h1, h2]
    have hfilt : badSum0 u v =
        Finset.univ.filter (fun x : V → H => ∑ w : V, c w • x w = -(off u + off v)) := by
      ext x
      simp only [badSum0, Finset.mem_filter, Finset.mem_univ, true_and, zFun]
      have hsum : ∑ w : V, c w • x w = (∑ w ∈ R u, x w) + (∑ w ∈ R v, x w) := by
        simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum]
      constructor
      · intro h
        have h1 : (off u + off v) + ((∑ w ∈ R u, x w) + (∑ w ∈ R v, x w)) = 0 := by
          rw [← h]; abel
        exact eq_neg_of_add_eq_zero_right h1
      · intro h
        have h1 := congrArg (· + (off u + off v)) h
        have h2 : (∑ w ∈ R u, x w) + (∑ w ∈ R v, x w) + (off u + off v) =
            (off u + ∑ w ∈ R u, x w) + (off v + ∑ w ∈ R v, x w) := by abel
        rw [h2, neg_add_cancel] at h1
        exact h1
    rw [hfilt]
    exact card_linear_eq_with_unit_coeff c (-(off u + off v)) v₀ hunit
  have hcard_zero : ∀ u : Fin M, (badZero u).card * Fintype.card H = Fintype.card (V → H) := by
    intro u
    obtain ⟨v₀, hv₀⟩ := hR_ne u
    let c : V → ℤ := fun w => if w ∈ R u then 1 else 0
    have hunit : c v₀ = 1 ∨ c v₀ = -1 := Or.inl (by simp [c, hv₀])
    have hfilt : badZero u = Finset.univ.filter (fun x : V → H => ∑ w : V, c w • x w = -off u) := by
      ext x
      simp only [badZero, Finset.mem_filter, Finset.mem_univ, true_and, zFun]
      have hsum : ∑ w : V, c w • x w = ∑ w ∈ R u, x w := by
        simp only [c, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum]
      exact ⟨fun h => eq_neg_of_add_eq_zero_right h, fun h => by rw [h, add_neg_cancel]⟩
    rw [hfilt]
    exact card_linear_eq_with_unit_coeff c (-off u) v₀ hunit
  -- Union of all bad sets has card * |H| ≤ (3 M^2 + M) * |V → H| < |H| * |V → H|!
  let Pairs := (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2)
  let allBad : Finset (V → H) :=
    (Pairs.biUnion fun p => badDiff0 p.1 p.2 ∪ badDiffA p.1 p.2 ∪ badSum0 p.1 p.2) ∪
    (Finset.univ.biUnion badZero)
  have hallBad_card : allBad.card * Fintype.card H ≤ (3 * M ^ 2 + M) * Fintype.card (V → H) := by
    have h1 : allBad.card ≤
        (∑ p ∈ Pairs, ((badDiff0 p.1 p.2).card + (badDiffA p.1 p.2).card + (badSum0 p.1 p.2).card)) +
        ∑ u : Fin M, (badZero u).card := by
      calc
        allBad.card ≤ (Pairs.biUnion fun p => badDiff0 p.1 p.2 ∪ badDiffA p.1 p.2 ∪ badSum0 p.1 p.2).card +
            (Finset.univ.biUnion badZero).card := Finset.card_union_le _ _
        _ ≤ (∑ p ∈ Pairs, (badDiff0 p.1 p.2 ∪ badDiffA p.1 p.2 ∪ badSum0 p.1 p.2).card) +
            ∑ u : Fin M, (badZero u).card := Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ _ := Nat.add_le_add_right (Finset.sum_le_sum (fun p _ =>
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))) _
    have hmul := Nat.mul_le_mul_right (Fintype.card H) h1
    rw [Nat.add_mul, Finset.sum_mul, Finset.sum_mul] at hmul
    have hsum1 : ∑ p ∈ Pairs, ((badDiff0 p.1 p.2).card + (badDiffA p.1 p.2).card + (badSum0 p.1 p.2).card) *
        Fintype.card H = Pairs.card * (3 * Fintype.card (V → H)) := by
      have hpt : ∀ p ∈ Pairs, ((badDiff0 p.1 p.2).card + (badDiffA p.1 p.2).card + (badSum0 p.1 p.2).card) *
          Fintype.card H = 3 * Fintype.card (V → H) := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [Nat.add_mul, Nat.add_mul, hcard_diff p.1 p.2 0 hne, hcard_diff p.1 p.2 a hne,
          hcard_sum p.1 p.2 hne]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ u : Fin M, (badZero u).card * Fintype.card H = M * Fintype.card (V → H) := by
      simp [hcard_zero]
    rw [hsum1, hsum2] at hmul
    have hPairs_le : Pairs.card ≤ M ^ 2 := by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin M × Fin M)) (fun p => p.1 ≠ p.2)
      simpa [sq] using h
    calc
      allBad.card * Fintype.card H ≤ Pairs.card * (3 * Fintype.card (V → H)) + M * Fintype.card (V → H) := hmul
      _ ≤ M ^ 2 * (3 * Fintype.card (V → H)) + M * Fintype.card (V → H) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hPairs_le) _
      _ = (3 * M ^ 2 + M) * Fintype.card (V → H) := by ring
  have hlt_univ : allBad.card < (Finset.univ : Finset (V → H)).card := by
    rw [Finset.card_univ]
    have hpos : 0 < Fintype.card (V → H) := Fintype.card_pos
    have h3 : 3 * M ^ 2 + M < Fintype.card H := by nlinarith
    have hmul_lt : allBad.card * Fintype.card H < Fintype.card (V → H) * Fintype.card H := by
      calc
        allBad.card * Fintype.card H ≤ (3 * M ^ 2 + M) * Fintype.card (V → H) := hallBad_card
        _ < Fintype.card H * Fintype.card (V → H) := Nat.mul_lt_mul_of_pos_right h3 hpos
        _ = Fintype.card (V → H) * Fintype.card H := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨x, ?_, ?_⟩
  · intro u v huv
    have hp : (u, v) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    have hnot : x ∉ badDiff0 u v ∪ badDiffA u v ∪ badSum0 u v := fun h =>
      hx (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v), hp, h⟩))
    simp only [Finset.mem_union, not_or, badDiff0, badDiffA, badSum0, Finset.mem_filter,
      Finset.mem_univ, true_and] at hnot
    exact ⟨hnot.1.1, hnot.1.2, hnot.2⟩
  · intro _ u
    have hnot : x ∉ badZero u := fun h =>
      hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, h⟩))
    simpa [badZero] using hnot

/-! ## 5. `T₂`-involution symmetrization and exact Fourier identity (`amplification.md`) -/

/-- The 2-torsion subgroup `T₂ = ker(2 : H → H) = {x : H | x + x = 0}`. -/
def twoTorsion (H : Type*) [AddCommGroup H] : AddSubgroup H where
  carrier := {x : H | x + x = 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change (x + y) + (x + y) = 0
    have h1 : (x + y) + (x + y) = (x + x) + (y + y) := by abel
    rw [h1, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change (-x) + (-x) = 0
    have h1 : (-x) + (-x) = -(x + x) := by abel
    rw [h1, hx, neg_zero]

/-- **Involution-aware symmetrization & Fourier bias theorem** (`amplification.md` §"Making the
    outputs distinct and symmetric"):
    Given `z : Fin M → H` avoiding collisions (`z u - z v ∉ {0, a}`, `z u + z v ≠ 0`, and
    `z u ≠ 0` when `a = 0`) with `a ∈ T₂` (`a ≠ 0` whenever `∃ u, z u ∈ T₂`), pairing each
    `z u ∉ T₂` with `-z u` and each `z u ∈ T₂` with `z u + a` produces a symmetric subset `S`
    of size EXACTLY `2 * M`, and if every nontrivial character has list bias `≤ ε / 2` on `z`,
    then every nontrivial character has `charBias χ S ≤ ε`! -/
theorem amplification_symmetrize_bias {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {M : ℕ} (hM : 0 < M) (z : Fin M → H) (a : H) (ha_tor : a ∈ twoTorsion H)
    (ha_ne : (∃ u : Fin M, z u ∈ twoTorsion H) → a ≠ 0)
    (hcoll : ∀ u v : Fin M, u ≠ v → z u - z v ≠ 0 ∧ z u - z v ≠ a ∧ z u + z v ≠ 0)
    {ε : ℝ} (hlist : ∀ φ : AddChar H ℂ, φ ≠ 1 → ‖∑ u : Fin M, φ (z u)‖ / (M : ℝ) ≤ ε / 2) :
    ∃ S : Finset H,
      S.card = 2 * M ∧
      (∀ s ∈ S, -s ∈ S) ∧
      ∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ S ≤ ε := by
  classical
  let partner (u : Fin M) : H := if z u ∈ twoTorsion H then z u + a else -z u
  let pairMap : Fin M × Bool → H := fun p => if p.2 then partner p.1 else z p.1
  have hneg_in_tor : ∀ x : H, x ∈ twoTorsion H ↔ -x = x := by
    intro x
    change x + x = 0 ↔ -x = x
    constructor
    · intro h; exact (neg_eq_iff_add_eq_zero.mpr h)
    · intro h
      have h1 := congrArg (· + x) h
      simpa [neg_add_cancel] using h1.symm
  have hpair_inj : Function.Injective pairMap := by
    rintro ⟨u, bu⟩ ⟨v, bv⟩ h
    by_cases huv : u = v
    · subst huv
      cases bu <;> cases bv
      · rfl
      · exfalso
        simp only [pairMap, Bool.false_eq_true, ↓reduceIte] at h
        dsimp [partner] at h
        split_ifs at h with hu
        · have ha0 : a = 0 := by
            have := congrArg (fun t => t - z u) h; simpa using this.symm
          exact ha_ne ⟨u, hu⟩ ha0
        · exact hu ((hneg_in_tor (z u)).mpr h.symm)
      · exfalso
        simp only [pairMap, Bool.false_eq_true, ↓reduceIte] at h
        dsimp [partner] at h
        split_ifs at h with hu
        · have ha0 : a = 0 := by
            have := congrArg (fun t => t - z u) h; simpa using this
          exact ha_ne ⟨u, hu⟩ ha0
        · exact hu ((hneg_in_tor (z u)).mpr h)
      · rfl
    · exfalso
      have ⟨hd0, hda, hs0⟩ := hcoll u v huv
      have ⟨hd0', hda', hs0'⟩ := hcoll v u (Ne.symm huv)
      cases bu <;> cases bv
      · simp only [pairMap, Bool.false_eq_true, ↓reduceIte] at h
        exact hd0 (sub_eq_zero.mpr h)
      · simp only [pairMap, Bool.false_eq_true, ↓reduceIte] at h
        dsimp [partner] at h
        split_ifs at h with hv
        · exact hda (by rw [h]; abel)
        · exact hs0 (by rw [h, neg_add_cancel])
      · simp only [pairMap, Bool.false_eq_true, ↓reduceIte] at h
        dsimp [partner] at h
        split_ifs at h with hu
        · exact hda' (by rw [← h]; abel)
        · exact hs0 (by rw [← h, add_neg_cancel])
      · simp only [pairMap, ↓reduceIte] at h
        dsimp [partner] at h
        by_cases hu : z u ∈ twoTorsion H <;> by_cases hv : z v ∈ twoTorsion H <;>
          simp only [hu, hv, ↓reduceIte] at h
        · exact hd0 (by
            have := congrArg (fun t => t - a) h
            simpa [sub_eq_zero] using this)
        · -- `z u + a ∈ T₂`, whereas `-z v ∉ T₂`!
          have h1 : z u + a ∈ twoTorsion H := (twoTorsion H).add_mem hu ha_tor
          rw [h] at h1
          exact hv (by simpa using (twoTorsion H).neg_mem h1)
        · have h1 : z v + a ∈ twoTorsion H := (twoTorsion H).add_mem hv ha_tor
          rw [← h] at h1
          exact hu (by simpa using (twoTorsion H).neg_mem h1)
        · exact hd0 (sub_eq_zero.mpr (neg_inj.mp h))
  let S : Finset H := Finset.univ.map ⟨pairMap, hpair_inj⟩
  have hS_card : S.card = 2 * M := by simp [S, mul_comm]
  have hS_sym : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨⟨u, b⟩, _, rfl⟩
    cases b
    · simp only [Function.Embedding.coeFn_mk, pairMap, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : z u ∈ twoTorsion H
      · rw [(hneg_in_tor (z u)).mp hu]
        exact Finset.mem_map.mpr ⟨(u, false), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.mpr ⟨(u, true), Finset.mem_univ _, by simp [pairMap, partner, hu]⟩
    · simp only [Function.Embedding.coeFn_mk, pairMap, ↓reduceIte, partner]
      by_cases hu : z u ∈ twoTorsion H
      · have htor : z u + a ∈ twoTorsion H := (twoTorsion H).add_mem hu ha_tor
        simp only [hu, ↓reduceIte]
        rw [(hneg_in_tor (z u + a)).mp htor]
        exact Finset.mem_map.mpr ⟨(u, true), Finset.mem_univ _, by simp [pairMap, partner, hu]⟩
      · simp only [hu, ↓reduceIte, neg_neg]
        exact Finset.mem_map.mpr ⟨(u, false), Finset.mem_univ _, rfl⟩
  refine ⟨S, hS_card, hS_sym, ?_⟩
  -- Exact Fourier identity and `1_{T₂}` annihilator decomposition!
  intro χ hχ
  have hconj : ∀ x : H, χ (-x) = starRingEnd ℂ (χ x) := by
    intro x
    have h1 : χ x * χ (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have h2 : χ x * starRingEnd ℂ (χ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, addChar_norm_eq_one χ x]; norm_num
    have hne : χ x ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  -- Exact sum identity on `S`
  have hS_sum : ∑ s ∈ S, χ s =
      ((2 * (∑ u : Fin M, χ (z u)).re : ℝ) : ℂ) +
      (χ a - 1) * ∑ u : Fin M, (if z u ∈ twoTorsion H then χ (z u) else 0) := by
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Fintype.sum_prod_type]
    have hpt : ∀ u : Fin M, χ (z u) + χ (partner u) =
        ((2 * (χ (z u)).re : ℝ) : ℂ) +
        (χ a - 1) * (if z u ∈ twoTorsion H then χ (z u) else 0) := by
      intro u
      have hre : χ (z u) + starRingEnd ℂ (χ (z u)) = ((2 * (χ (z u)).re : ℝ) : ℂ) := by
        rw [Complex.add_conj]
      by_cases hu : z u ∈ twoTorsion H
      · have hself : starRingEnd ℂ (χ (z u)) = χ (z u) := by
          rw [← hconj (z u), (hneg_in_tor (z u)).mp hu]
        simp only [partner, hu, ↓reduceIte, AddChar.map_add_eq_mul]
        rw [← hre, hself]; ring
      · simp only [partner, hu, ↓reduceIte, hconj, mul_zero, add_zero]
        exact hre
    have hbool : ∑ u : Fin M, ∑ b : Bool, χ (pairMap (u, b)) =
        ∑ u : Fin M, (χ (z u) + χ (partner u)) := by
      apply Finset.sum_congr rfl; intro u _
      simp [pairMap, add_comm]
    rw [hbool]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Complex.re_sum, Finset.mul_sum, Complex.ofReal_sum]
  -- Bound `charBias χ S ≤ ε`
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by rw [hS_card]; positivity
  have hScardR : (S.card : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hS_card
  have hterm1 : ‖((2 * (∑ u : Fin M, χ (z u)).re : ℝ) : ℂ)‖ ≤ ε * (M : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hre_le : |(∑ u : Fin M, χ (z u)).re| ≤ ‖∑ u : Fin M, χ (z u)‖ := Complex.abs_re_le_norm _
    have hlist_χ := (div_le_iff₀ hMpos).mp (hlist χ hχ)
    linarith
  have hterm2 : ‖(χ a - 1) * ∑ u : Fin M, (if z u ∈ twoTorsion H then χ (z u) else 0)‖ ≤ ε * (M : ℝ) := by
    by_cases hχa : χ a = 1
    · rw [hχa, sub_self, zero_mul, norm_zero]
      have h0 : 0 ≤ ε / 2 := le_trans (div_nonneg (norm_nonneg _) (le_of_lt hMpos)) (hlist χ hχ)
      nlinarith
    · -- `χ a ≠ 1`, so `χ` is nontrivial on `twoTorsion H`!
      -- Expand `1_{T₂}(x) = |H ⧸ T₂|⁻¹ ∑_{c ∈ DualQ} coordChar c (mkQ x)` via invariant factors of `Q`!
      let Q := H ⧸ twoTorsion H
      let mkQ : H →+ Q := QuotientAddGroup.mk' (twoTorsion H)
      have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      obtain ⟨k, m, hm2, _, ⟨eQ⟩⟩ := exists_invariant_factor_equiv Q
      have hm_nz : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
      let DualQ := (i : Fin k) → ZMod (m i)
      have hDualQ_card : Fintype.card DualQ = Fintype.card Q := Fintype.card_congr eQ.toEquiv.symm
      let coordChar (c : DualQ) : AddChar Q ℂ :=
        { toFun := fun q =>
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin k, (((c i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) : ℝ) : ℂ))
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun q₁ q₂ => by
            rw [← Complex.exp_add]
            have hper : ∀ i : Fin k, ∃ qi : ℤ,
                (((c i).val : ℝ) * ((eQ (q₁ + q₂) i).val : ℝ) / (m i : ℝ)) =
                (((c i).val : ℝ) * ((eQ q₁ i).val : ℝ) / (m i : ℝ)) +
                (((c i).val : ℝ) * ((eQ q₂ i).val : ℝ) / (m i : ℝ)) + (qi : ℝ) := by
              intro i
              have hmi : (0 : ℝ) < (m i : ℝ) := by have := hm2 i; positivity
              have hmod : (eQ (q₁ + q₂) i).val = ((eQ q₁ i).val + (eQ q₂ i).val) % m i := by
                rw [map_add, Pi.add_apply, ZMod.val_add]
              set qnat : ℕ := ((eQ q₁ i).val + (eQ q₂ i).val) / m i
              have hdiv : (eQ (q₁ + q₂) i).val + m i * qnat = (eQ q₁ i).val + (eQ q₂ i).val := by
                rw [hmod]; exact Nat.mod_add_div _ _
              refine ⟨-((c i).val * qnat : ℕ), ?_⟩
              have hdivR : ((eQ (q₁ + q₂) i).val : ℝ) =
                  ((eQ q₁ i).val : ℝ) + ((eQ q₂ i).val : ℝ) - (m i : ℝ) * (qnat : ℝ) := by
                have hR : ((eQ (q₁ + q₂) i).val : ℝ) + (m i : ℝ) * (qnat : ℝ) =
                    ((eQ q₁ i).val : ℝ) + ((eQ q₂ i).val : ℝ) := by exact_mod_cast hdiv
                linarith
              rw [hdivR]; push_cast; field_simp [ne_of_gt hmi]; ring
            choose qf hqf using hper
            have hsumR : ∑ i : Fin k, (((c i).val : ℝ) * ((eQ (q₁ + q₂) i).val : ℝ) / (m i : ℝ)) =
                (∑ i : Fin k, (((c i).val : ℝ) * ((eQ q₁ i).val : ℝ) / (m i : ℝ))) +
                (∑ i : Fin k, (((c i).val : ℝ) * ((eQ q₂ i).val : ℝ) / (m i : ℝ))) +
                ((∑ i : Fin k, qf i : ℤ) : ℝ) := by
              simp_rw [hqf, Finset.sum_add_distrib, Int.cast_sum]
            have harg : 2 * Real.pi * Complex.I *
                  ((∑ i : Fin k, (((c i).val : ℝ) * ((eQ (q₁ + q₂) i).val : ℝ) / (m i : ℝ)) : ℝ) : ℂ) =
                (2 * Real.pi * Complex.I *
                  ((∑ i : Fin k, (((c i).val : ℝ) * ((eQ q₁ i).val : ℝ) / (m i : ℝ)) : ℝ) : ℂ) +
                 2 * Real.pi * Complex.I *
                  ((∑ i : Fin k, (((c i).val : ℝ) * ((eQ q₂ i).val : ℝ) / (m i : ℝ)) : ℝ) : ℂ)) +
                ((∑ i : Fin k, qf i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              rw [hsumR]; push_cast; ring
            rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] }
      have hcoord_add : ∀ (c₁ c₂ : DualQ) (q : Q),
          coordChar (c₁ + c₂) q = coordChar c₁ q * coordChar c₂ q := by
        intro c₁ c₂ q
        change Complex.exp _ = Complex.exp _ * Complex.exp _
        rw [← Complex.exp_add]
        have hper : ∀ i : Fin k, ∃ qi : ℤ,
            ((((c₁ + c₂) i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) =
            (((c₁ i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) +
            (((c₂ i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) + (qi : ℝ) := by
          intro i
          have hmi : (0 : ℝ) < (m i : ℝ) := by have := hm2 i; positivity
          have hmod : ((c₁ + c₂) i).val = ((c₁ i).val + (c₂ i).val) % m i := by
            rw [Pi.add_apply, ZMod.val_add]
          set qnat : ℕ := ((c₁ i).val + (c₂ i).val) / m i
          have hdiv : ((c₁ + c₂) i).val + m i * qnat = (c₁ i).val + (c₂ i).val := by
            rw [hmod]; exact Nat.mod_add_div _ _
          refine ⟨-(qnat * (eQ q i).val : ℕ), ?_⟩
          have hdivR : (((c₁ + c₂) i).val : ℝ) =
              ((c₁ i).val : ℝ) + ((c₂ i).val : ℝ) - (m i : ℝ) * (qnat : ℝ) := by
            have hR : (((c₁ + c₂) i).val : ℝ) + (m i : ℝ) * (qnat : ℝ) =
                ((c₁ i).val : ℝ) + ((c₂ i).val : ℝ) := by exact_mod_cast hdiv
            linarith
          rw [hdivR]; push_cast; field_simp [ne_of_gt hmi]; ring
        choose qf hqf using hper
        have hsumR : ∑ i : Fin k, ((((c₁ + c₂) i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) =
            (∑ i : Fin k, (((c₁ i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ))) +
            (∑ i : Fin k, (((c₂ i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ))) +
            ((∑ i : Fin k, qf i : ℤ) : ℝ) := by
          simp_rw [hqf, Finset.sum_add_distrib, Int.cast_sum]
        have harg : 2 * Real.pi * Complex.I *
              ((∑ i : Fin k, ((((c₁ + c₂) i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) : ℝ) : ℂ) =
            (2 * Real.pi * Complex.I *
              ((∑ i : Fin k, (((c₁ i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) : ℝ) : ℂ) +
             2 * Real.pi * Complex.I *
              ((∑ i : Fin k, (((c₂ i).val : ℝ) * ((eQ q i).val : ℝ) / (m i : ℝ)) : ℝ) : ℂ)) +
            ((∑ i : Fin k, qf i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hsumR]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hind : ∀ x : H, (if x ∈ twoTorsion H then (1 : ℂ) else 0) =
          ((Fintype.card Q : ℂ)⁻¹) * ∑ c : DualQ, coordChar c (mkQ x) := by
        intro x
        by_cases hx : x ∈ twoTorsion H
        · have h0 : mkQ x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
          simp only [hx, ↓reduceIte, h0, AddChar.map_zero_eq_one, Finset.sum_const,
            Finset.card_univ, hDualQ_card, nsmul_eq_mul, mul_one]
          exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
        · have hne : mkQ x ≠ 0 := fun h0 => hx ((QuotientAddGroup.eq_zero_iff x).mp h0)
          simp only [hx, ↓reduceIte]
          have hne_pi : eQ (mkQ x) ≠ 0 := fun h0 => hne (eQ.injective (by simpa using h0))
          have hex_i : ∃ i : Fin k, eQ (mkQ x) i ≠ 0 := by
            by_contra h0; push Not at h0; exact hne_pi (funext h0)
          obtain ⟨i, hi⟩ := hex_i
          let c₀ : DualQ := Pi.single i (1 : ZMod (m i))
          have hc0_ne : coordChar c₀ (mkQ x) ≠ 1 := by
            intro hval
            have h1val : (1 : ZMod (m i)).val = 1 :=
              (ZMod.val_one_eq_one_mod (m i)).trans (Nat.mod_eq_of_lt (by have := hm2 i; omega))
            have hsum_single : ∑ j : Fin k, (((c₀ j).val : ℝ) * ((eQ (mkQ x) j).val : ℝ) / (m j : ℝ)) =
                ((eQ (mkQ x) i).val : ℝ) / (m i : ℝ) := by
              rw [Finset.sum_eq_single i]
              · simp [c₀, h1val]
              · intro j _ hji; simp [c₀, Pi.single_eq_of_ne hji]
              · intro hi'; exact absurd (Finset.mem_univ i) hi'
            set θ : ℝ := ((eQ (mkQ x) i).val : ℝ) / (m i : ℝ)
            have h1 : coordChar c₀ (mkQ x) = Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
              change Complex.exp _ = _
              rw [hsum_single]
            have hnorm2 : ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 2 := by
              rw [← h1, hval]; norm_num
            have hcos : Real.cos (Real.pi * phaseDist θ) = 1 := by
              have hn := norm_one_add_exp_two_pi_mul_I θ
              rw [hnorm2] at hn; linarith
            have hpd0 : phaseDist θ = 0 := by
              by_contra hpd_ne
              have hpd_pos : 0 < phaseDist θ :=
                lt_of_le_of_ne (phaseDist_nonneg θ) (Ne.symm hpd_ne)
              have hlt : Real.cos (Real.pi * phaseDist θ) < Real.cos 0 :=
                Real.strictAntiOn_cos
                  ⟨le_refl 0, le_of_lt Real.pi_pos⟩
                  ⟨mul_nonneg (le_of_lt Real.pi_pos) (phaseDist_nonneg θ),
                    by nlinarith [phaseDist_le_half θ, Real.pi_pos]⟩
                  (mul_pos Real.pi_pos hpd_pos)
              rw [Real.cos_zero, hcos] at hlt
              exact lt_irrefl 1 hlt
            have hmiR : (0 : ℝ) < (m i : ℝ) := by have := hm2 i; positivity
            have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hmiR)
            have hθ1 : θ < 1 := (div_lt_one hmiR).mpr (by exact_mod_cast ZMod.val_lt (eQ (mkQ x) i))
            rw [phaseDist_eq_min_of_mem_Icc hθ0 (le_of_lt hθ1)] at hpd0
            have hθ_eq0 : θ = 0 := by
              rcases min_eq_iff.mp hpd0 with ⟨h0, _⟩ | ⟨h1', _⟩
              · exact h0
              · linarith
            have hv0 : (eQ (mkQ x) i).val = 0 := by
              have : ((eQ (mkQ x) i).val : ℝ) = 0 :=
                (div_eq_zero_iff.mp hθ_eq0).resolve_right (ne_of_gt hmiR)
              exact_mod_cast this
            exact absurd ((ZMod.val_eq_zero _).mp hv0) hi
          have hsum0 : ∑ c : DualQ, coordChar c (mkQ x) = 0 := by
            have hshift : coordChar c₀ (mkQ x) * ∑ c : DualQ, coordChar c (mkQ x) =
                ∑ c : DualQ, coordChar c (mkQ x) := by
              rw [Finset.mul_sum]
              refine Fintype.sum_equiv (Equiv.addLeft c₀) _ _ (fun c => ?_)
              exact (hcoord_add c₀ c (mkQ x)).symm
            have h0 : (coordChar c₀ (mkQ x) - 1) * ∑ c : DualQ, coordChar c (mkQ x) = 0 := by
              rw [sub_mul, one_mul, hshift, sub_self]
            exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc0_ne)
          rw [hsum0, mul_zero]
      -- Swap sum over `u` and `c : DualQ`
      have hswap : ∑ u : Fin M, (if z u ∈ twoTorsion H then χ (z u) else 0) =
          ((Fintype.card Q : ℂ)⁻¹) * ∑ c : DualQ, ∑ u : Fin M, (χ * ((coordChar c).compAddMonoidHom mkQ)) (z u) := by
        have h1 : ∀ u : Fin M, (if z u ∈ twoTorsion H then χ (z u) else 0) =
            ((Fintype.card Q : ℂ)⁻¹) * ∑ c : DualQ, (χ * ((coordChar c).compAddMonoidHom mkQ)) (z u) := by
          intro u
          have h2 : (if z u ∈ twoTorsion H then χ (z u) else 0) =
              χ (z u) * (if z u ∈ twoTorsion H then (1 : ℂ) else 0) := by split_ifs <;> simp
          rw [h2, hind (z u), ← mul_assoc, mul_comm (χ (z u)), mul_assoc, Finset.mul_sum]
          rfl
        simp_rw [h1, ← Finset.mul_sum]
        congr 1; exact Finset.sum_comm
      have hχψ_ne : ∀ c : DualQ, χ * ((coordChar c).compAddMonoidHom mkQ) ≠ 1 := by
        intro c h1
        have ha_eval := congrArg (fun f : AddChar H ℂ => f a) h1
        have hmk_a : mkQ a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha_tor
        change χ a * coordChar c (mkQ a) = 1 at ha_eval
        rw [hmk_a, AddChar.map_zero_eq_one, mul_one] at ha_eval
        exact hχa ha_eval
      have hnorm_sum : ‖∑ u : Fin M, (if z u ∈ twoTorsion H then χ (z u) else 0)‖ ≤ (ε / 2) * (M : ℝ) := by
        rw [hswap, norm_mul, norm_inv, Complex.norm_natCast]
        calc
          (Fintype.card Q : ℝ)⁻¹ * ‖∑ c : DualQ, ∑ u : Fin M, (χ * ((coordChar c).compAddMonoidHom mkQ)) (z u)‖
              ≤ (Fintype.card Q : ℝ)⁻¹ * ∑ c : DualQ, ‖∑ u : Fin M, (χ * ((coordChar c).compAddMonoidHom mkQ)) (z u)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (Fintype.card Q : ℝ)⁻¹ * ∑ _c : DualQ, ((ε / 2) * (M : ℝ)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact Finset.sum_le_sum (fun c _ => (div_le_iff₀ hMpos).mp (hlist _ (hχψ_ne c)))
          _ = (ε / 2) * (M : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, hDualQ_card, nsmul_eq_mul]
                field_simp [ne_of_gt hQpos]
      have hχa_norm : ‖χ a - 1‖ ≤ 2 := by
        calc
          ‖χ a - 1‖ ≤ ‖χ a‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [addChar_norm_eq_one χ a, norm_one]; norm_num
      rw [norm_mul]
      calc
        ‖χ a - 1‖ * ‖∑ u : Fin M, (if z u ∈ twoTorsion H then χ (z u) else 0)‖
            ≤ 2 * ((ε / 2) * (M : ℝ)) := mul_le_mul hχa_norm hnorm_sum (norm_nonneg _) (by norm_num)
        _ = ε * (M : ℝ) := by ring
  unfold charBias
  rw [hS_sum, hScardR, div_le_iff₀ (by positivity)]
  have htri := norm_add_le
    ((2 * (∑ u : Fin M, χ (z u)).re : ℝ) : ℂ)
    ((χ a - 1) * ∑ u : Fin M, (if z u ∈ twoTorsion H then χ (z u) else 0))
  linarith

end JalanMoshkovitz
