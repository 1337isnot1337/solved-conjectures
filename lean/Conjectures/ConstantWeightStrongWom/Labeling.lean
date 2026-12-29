import Conjectures.ConstantWeightStrongWom.Algorithm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Labeling one weight layer of a short block

The greedy labeling `layer N L b u w` uses `j = ⌊log₂ (M / (4 L))⌋` bits, where `M = u.choose w`,
and every `u`-set contains `w`-subsets with all `2 ^ j` labels.  The proof bounds an integer
potential which dominates the scaled conditional expectation of the number of missing labels.
-/

namespace ConstantWeightStrongWom

/-! ### Words and masks -/

lemma words_succ {N b : ℕ} (h : 2 ^ (b + 1) ≤ N) :
    (words N b).length = 2 ^ b ∧
      words N (b + 1) = (words N b).flatMap fun x => [false :: x, true :: x] := by
  have hlen : ∀ l : List (List Bool),
      (l.flatMap fun x => [false :: x, true :: x]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega
  have h1 : (words N b).length = 2 ^ b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      have := ih (by rw [pow_succ] at h; omega)
      simp only [words, List.length_take, hlen, this]
      rw [pow_succ] at h; rw [pow_succ]; omega
  refine ⟨h1, ?_⟩
  rw [words, List.take_of_length_le]
  rw [hlen, h1, ← pow_succ']; exact h

lemma mem_words {N b : ℕ} (h : 2 ^ b ≤ N) {x : List Bool} : x ∈ words N b ↔ x.length = b := by
  refine ⟨length_of_mem_words, fun hx => ?_⟩
  induction b generalizing x with
  | zero => simp [words, List.length_eq_zero_iff.1 hx]
  | succ b ih =>
    rw [(words_succ h).2]
    obtain ⟨a, y, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
    refine List.mem_flatMap.2 ⟨y, ih (by rw [pow_succ] at h; omega) (by simpa using hx), ?_⟩
    cases a <;> simp

lemma length_words {N b : ℕ} (h : 2 ^ b ≤ N) : (words N b).length = 2 ^ b := by
  cases b with
  | zero => rfl
  | succ b =>
    have h1 := words_succ h
    have hlen : ∀ l : List (List Bool),
        (l.flatMap fun x => [false :: x, true :: x]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [h1.2, hlen, h1.1, pow_succ']

lemma nodup_words {N b : ℕ} (h : 2 ^ b ≤ N) : (words N b).Nodup := by
  induction b with
  | zero => simp [words]
  | succ b ih =>
    rw [(words_succ h).2, List.nodup_flatMap]
    refine ⟨fun x _ => by simp, (ih (by rw [pow_succ] at h; omega)).imp fun {x y} hxy => ?_⟩
    simp [Function.onFun, hxy.symm]

lemma countP_words_succ {N b : ℕ} (h : 2 ^ (b + 1) ≤ N) (p : List Bool → Bool) :
    ((words N (b + 1)).filter p).length =
      ((words N b).filter fun x => p (false :: x)).length +
        ((words N b).filter fun x => p (true :: x)).length := by
  rw [(words_succ h).2]
  induction words N b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, ih]
    cases h1 : p (false :: x) <;> cases h2 : p (true :: x) <;> simp [h1, h2] <;> omega

lemma subm_iff {x y : List Bool} :
    subm x y = true ↔ ∀ i, x.getD i false = true → y.getD i false = true := by
  simp only [subm, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨fun h i hi => ?_, fun h i _ => ?_⟩
  · have hl : i < x.length := by
      by_contra hl
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hl)] at hi
    rcases h i hl with h | h
    · rw [h] at hi; simp at hi
    · exact h
  · cases hx : x.getD i false
    · exact Or.inl rfl
    · exact Or.inr (h i hx)

@[simp] lemma subm_nil (y : List Bool) : subm [] y = true := by simp [subm]

@[simp] lemma subm_cons (a b : Bool) (x y : List Bool) :
    subm (a :: x) (b :: y) = ((!a || b) && subm x y) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, subm_iff, subm_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩
    have := h 0
    cases a <;> cases b <;> simp_all
  · rintro ⟨h0, h⟩ (_ | i) hi
    · cases a <;> cases b <;> simp_all
    · simpa using h i (by simpa using hi)

/-- A state with `s` available positions has `s.choose w` subsets of size `w`. -/
lemma count_below {N : ℕ} (U : List Bool) (h : 2 ^ U.length ≤ N) (w : ℕ) :
    ((words N U.length).filter fun x => decide (x.count true = w) && subm x U).length =
      (U.count true).choose w := by
  induction U generalizing w with
  | nil => cases w <;> simp [words]
  | cons a U ih =>
    have h' : 2 ^ U.length ≤ N := by rw [List.length_cons, pow_succ] at h; omega
    rw [List.length_cons, countP_words_succ h]
    cases a
    · simp [ih h' w]
    · cases w with
      | zero => simpa using ih h' 0
      | succ w =>
        have h1 := ih h' (w + 1)
        have h2 := ih h' w
        simp only [subm_cons, List.count_cons, Bool.not_false, Bool.not_true, Bool.true_or,
          Bool.false_or, Bool.true_and, beq_self_eq_true, ite_true, Bool.false_eq_true,
          Nat.add_right_cancel_iff, beq_iff_eq, ite_false, add_zero]
        rw [h1, h2, Nat.choose_succ_succ, add_comm]

lemma volume_eq {N u : ℕ} (h : 2 ^ u ≤ N) (w : ℕ) : volume N u w = u.choose w := by
  unfold volume
  induction u generalizing w with
  | zero => cases w <;> simp [words]
  | succ u ih =>
    have h' : 2 ^ u ≤ N := by rw [pow_succ] at h; omega
    rw [countP_words_succ h]
    cases w with
    | zero => simpa using ih h' 0
    | succ w =>
      have h1 := ih h' (w + 1)
      have h2 := ih h' w
      simp only [List.count_cons, beq_self_eq_true, ite_true, Bool.false_eq_true,
        Nat.add_right_cancel_iff, beq_iff_eq, ite_false, add_zero]
      rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-! ### The potential -/

lemma phi_step (Q D a : ℕ) : (Q - 1) * phi Q D a ≤ Q * phi Q D (a + 1) := by
  rw [phi, Nat.sub_one_mul, Nat.mul_sub]
  have := Nat.mul_div_le (phi Q D a) Q
  omega

lemma phi_le_real {Q : ℕ} (hQ : 1 ≤ Q) (D a : ℕ) :
    (phi Q D a : ℝ) ≤ (1 - 1 / (Q : ℝ)) ^ a * D + Q := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ 1 - 1 / (Q : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hQ'
  induction a with
  | zero => simp [phi]
  | succ a ih =>
    have h1 : (phi Q D (a + 1) : ℝ) = phi Q D a - ((phi Q D a / Q : ℕ) : ℝ) := by
      rw [phi, Nat.cast_sub (Nat.div_le_self _ _)]
    have h2 : (phi Q D a : ℝ) / Q < ((phi Q D a / Q : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by linarith)]
      have := Nat.lt_div_mul_add (a := phi Q D a) (b := Q) (by omega)
      have : phi Q D a < (phi Q D a / Q + 1) * Q := by rw [add_one_mul]; exact this
      exact_mod_cast this
    have h3 := mul_le_mul_of_nonneg_left ih h0
    have h4 : (1 - 1 / (Q : ℝ)) * ((1 - 1 / (Q : ℝ)) ^ a * D + Q) =
        (1 - 1 / (Q : ℝ)) ^ (a + 1) * D + Q - 1 := by
      have h6 : 1 / (Q : ℝ) * Q = 1 := one_div_mul_cancel (by linarith)
      rw [pow_succ]; linear_combination -h6
    rw [h4] at h3
    have h5 : (1 - 1 / (Q : ℝ)) * phi Q D a = phi Q D a - (phi Q D a : ℝ) / Q := by ring
    rw [h5] at h3
    rw [h1]; linarith

lemma sum_map_comm {β γ : Type} (l : List β) (m : List γ) (f : β → γ → ℕ) :
    (l.map fun x => (m.map fun y => f x y).sum).sum =
      (m.map fun y => (l.map fun x => f x y).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, List.sum_map_add]

lemma sum_map_le {β : Type} (l : List β) {f g : β → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp; omega

lemma sum_ne_le (l : List (List Bool)) (c : List Bool) (hc : c ∈ l) (v : ℕ) :
    (l.map fun d => bif decide (d = c) then 0 else v).sum ≤ (l.length - 1) * v := by
  have h : ∀ m : List (List Bool),
      (m.map fun d => bif decide (d = c) then 0 else v).sum + m.count c * v = m.length * v := by
    intro m
    induction m with
    | nil => simp
    | cons d m ih =>
      rw [List.map_cons, List.sum_cons, List.count_cons, List.length_cons, add_one_mul, ← ih]
      by_cases hd : d = c
      · simp [hd]; ring
      · simp [hd]; ring
  have h1 := h l
  have h2 : 1 * v ≤ l.count c * v := Nat.mul_le_mul_right _ (List.count_pos_iff.2 hc)
  rw [Nat.sub_one_mul]; omega

/-- Averaging over the labels of the next word: some label does not increase the potential. -/
lemma exists_label {colors : List (List Bool)} (hc : colors ≠ []) (states : List (List Bool))
    (D : ℕ) (T : Table) (x : List Bool) (r : List (List Bool)) :
    ∃ c ∈ colors, potential colors states D (T ++ [(x, c)]) r ≤
      potential colors states D T (x :: r) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ (l : List (List Bool)) (f : List Bool → ℕ) (B : ℕ), (∀ c ∈ l, B < f c) → l ≠ [] →
      l.length * B < (l.map f).sum := by
    intro l f B
    induction l with
    | nil => simp
    | cons c l ih =>
      intro h _
      have h2 := h c (by simp)
      by_cases hl : l = []
      · subst hl; simpa using h2
      · have := ih (fun d hd => h d (by simp [hd])) hl
        simp only [List.length_cons, List.map_cons, List.sum_cons, add_one_mul]; omega
  have h2 := h1 colors _ _ hcon hc
  refine absurd h2 (not_lt.2 ?_)
  unfold potential
  rw [sum_map_comm, ← List.sum_map_mul_left]
  refine sum_map_le _ fun U _ => ?_
  rw [sum_map_comm, ← List.sum_map_mul_left]
  refine sum_map_le _ fun d hd => ?_
  have hw : ∀ c, witnessed (T ++ [(x, c)]) U d = (witnessed T U d || (subm x U && decide (c = d))) :=
    fun c => by simp [witnessed]
  simp only [hw]
  cases h3 : witnessed T U d
  · cases h4 : subm x U
    · simp [h4]
    · simp only [Bool.false_or, Bool.true_and, Bool.cond_false]
      refine (sum_ne_le colors d hd _).trans ?_
      rw [List.filter_cons_of_pos (p := fun x => subm x U) h4, List.length_cons]
      exact phi_step _ _ _
  · simp

lemma pick_spec {colors : List (List Bool)} (hc : colors ≠ []) (states : List (List Bool))
    (D : ℕ) (T : Table) (x : List Bool) (r : List (List Bool)) :
    potential colors states D (T ++ [(x, pick colors states D T (x :: r) x)]) r ≤
      potential colors states D T (x :: r) := by
  obtain ⟨c, hc, h⟩ := exists_label hc states D T x r
  have h1 : c ∈ colors.filter fun c => decide (potential colors states D (T ++ [(x, c)])
      (x :: r).tail ≤ potential colors states D T (x :: r)) :=
    List.mem_filter.2 ⟨hc, decide_eq_true h⟩
  have h2 : pick colors states D T (x :: r) x ∈ colors.filter fun c =>
      decide (potential colors states D (T ++ [(x, c)])
        (x :: r).tail ≤ potential colors states D T (x :: r)) := by
    unfold pick
    revert h1
    generalize (colors.filter fun c => decide (potential colors states D (T ++ [(x, c)])
      (x :: r).tail ≤ potential colors states D T (x :: r))) = l
    cases l <;> simp
  exact of_decide_eq_true (List.mem_filter.1 h2).2

lemma labelFold_spec {colors : List (List Bool)} (hc : colors ≠ []) (states : List (List Bool))
    (D : ℕ) (r : List (List Bool)) (T : Table) :
    potential colors states D (r.foldl (labelStep colors states D) (T, r)).1 [] ≤
        potential colors states D T r ∧
      (r.foldl (labelStep colors states D) (T, r)).1.map Prod.fst = T.map Prod.fst ++ r := by
  induction r generalizing T with
  | nil => simp
  | cons x r ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (T ++ [(x, pick colors states D T (x :: r) x)])
    refine ⟨h1.trans (pick_spec hc states D T x r), ?_⟩
    exact h2.trans (by simp)

lemma le_sum_of_mem' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp; omega

lemma witnessed_of_potential_lt {colors states : List (List Bool)} {D : ℕ} {T : Table}
    (h : potential colors states D T [] < D) {U c : List Bool} (hU : U ∈ states)
    (hc : c ∈ colors) : witnessed T U c = true := by
  by_contra hw
  rw [Bool.not_eq_true] at hw
  refine absurd h (not_lt.2 ?_)
  unfold potential
  refine le_trans ?_ (le_sum_of_mem' (List.mem_map.2 ⟨U, hU, rfl⟩))
  refine le_trans ?_ (le_sum_of_mem' (List.mem_map.2 ⟨c, hc, rfl⟩))
  simp [hw, phi]

lemma lookup_eq {T : Table} (h : (T.map Prod.fst).Nodup) {p : List Bool × List Bool}
    (hp : p ∈ T) : lookup T p.1 = p.2 := by
  unfold lookup
  induction T with
  | nil => simp at hp
  | cons q T ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have : q.1 ≠ p.1 := fun e => h.1 (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
      rw [List.filter_cons_of_neg (by simpa using this)]
      exact ih h.2 hp

/-- The initial potential is below the scale `D`. -/
lemma initial_bound {L N j M s : ℕ} (hL : 1 ≤ L) (hN : 2 ^ L ≤ N) (hj : 2 ^ j * (4 * L) ≤ M)
    (hM : M ≤ 2 ^ L) (hs : s ≤ 2 ^ L) :
    s * (2 ^ j * phi (2 ^ j) (2 * (N * N * N)) M) < 2 * (N * N * N) := by
  have hj' : 2 ^ j ≤ 2 ^ L := le_trans (by nlinarith [Nat.one_le_two_pow (n := j)]) (hj.trans hM)
  set Q := 2 ^ j with hQ
  set D := 2 * (N * N * N) with hD
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hphi := phi_le_real hQ1 D M
  have hQ1' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hX : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hX2 : (2 : ℝ) ≤ 2 ^ L := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hNX : (2 : ℝ) ^ L ≤ N := by exact_mod_cast hN
  have h1 : (1 - 1 / (Q : ℝ)) ^ M ≤ (1 / 2) ^ (4 * L) := by
    have h2 : 1 - 1 / (Q : ℝ) ≤ Real.exp (-(1 / (Q : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (Q : ℝ))); linarith
    have h3 : (0 : ℝ) ≤ 1 - 1 / (Q : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hQ1'
    calc (1 - 1 / (Q : ℝ)) ^ M ≤ Real.exp (-(1 / (Q : ℝ))) ^ M := pow_le_pow_left₀ h3 h2 _
      _ = Real.exp (-(M / (Q : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (((4 * L : ℕ) : ℝ) * (-1)) := by
        apply Real.exp_le_exp.2
        have : ((4 * L : ℕ) : ℝ) ≤ M / (Q : ℝ) := by
          rw [le_div_iff₀ (by linarith)]
          have : 4 * L * Q ≤ M := by rw [mul_comm]; exact hj
          exact_mod_cast this
        linarith
      _ = Real.exp (-1) ^ (4 * L) := by rw [Real.exp_nat_mul]
      _ ≤ (1 / 2) ^ (4 * L) := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (by norm_num)
        have := Real.add_one_le_exp (1 : ℝ); linarith
  have hDr : (D : ℝ) = 2 * (N * N * N) := by rw [hD]; push_cast; ring
  have hXN : (2 : ℝ) ^ L * 2 ^ L * 2 ^ L ≤ N * N * N := by gcongr
  have hD0 : (0 : ℝ) < D := by
    rw [hDr]; have : (0 : ℝ) < 2 ^ L * 2 ^ L * 2 ^ L := by positivity
    linarith
  have hs' : (s : ℝ) ≤ 2 ^ L := by exact_mod_cast hs
  have hQ' : (Q : ℝ) ≤ 2 ^ L := by exact_mod_cast hj'
  have h4 : ((1 : ℝ) / 2) ^ (4 * L) * (2 ^ L * 2 ^ L * (2 ^ L * 2 ^ L)) = 1 := by
    rw [← pow_add, ← pow_add, show L + L + (L + L) = 4 * L by ring, ← mul_pow]
    norm_num
  have h5 : (2 : ℝ) ^ L * 2 ^ L * (1 / 2) ^ (4 * L) ≤ 1 / 4 := by
    have h6 : (0 : ℝ) < (1 / 2) ^ (4 * L) := by positivity
    have h7 : (4 : ℝ) ≤ 2 ^ L * 2 ^ L := by nlinarith
    have h8 : (0 : ℝ) < 2 ^ L * 2 ^ L * (1 / 2) ^ (4 * L) := by positivity
    nlinarith
  have key : (s : ℝ) * (Q * phi Q D M) < D := by
    calc (s : ℝ) * (Q * phi Q D M)
        ≤ 2 ^ L * (2 ^ L * ((1 / 2) ^ (4 * L) * D + 2 ^ L)) := by
          have : (phi Q D M : ℝ) ≤ (1 / 2) ^ (4 * L) * D + 2 ^ L :=
            hphi.trans (add_le_add (mul_le_mul_of_nonneg_right h1 hD0.le) hQ')
          gcongr
      _ = (2 ^ L * 2 ^ L * (1 / 2) ^ (4 * L)) * D + 2 ^ L * 2 ^ L * 2 ^ L := by ring
      _ ≤ 1 / 4 * D + D / 2 := by
          rw [hDr] at *
          have := mul_le_mul_of_nonneg_right h5 hD0.le
          linarith
      _ < D := by linarith
  exact_mod_cast key

/-- The number of label bits: `max 0 ⌊log₂ (M / (4 L))⌋` with `M = u.choose w`. -/
lemma labelBits_eq {N L u : ℕ} (h : 2 ^ u ≤ N) (w : ℕ) :
    labelBits N L u w = Nat.log 2 (u.choose w / (4 * L)) := by
  rw [labelBits, volume_eq h]

/-- Every state with at least `u` available positions contains `w`-subsets with all labels. -/
theorem layer_surjective {N L b u w : ℕ} (hL : 1 ≤ L) (hN : 2 ^ L ≤ N) (hb : b ≤ L) (hu : u ≤ b)
    (hw : w ≤ u) {A c : List Bool} (hA : A.length = b) (hAu : u ≤ A.count true)
    (hc : c.length = labelBits N L u w) :
    ∃ x : List Bool, x.length = b ∧ x.count true = w ∧ subm x A = true ∧
      lookup (layer N L b u w) x = c := by
  have pow_le : ∀ {k}, k ≤ L → 2 ^ k ≤ N := fun hk =>
    (Nat.pow_le_pow_right (by norm_num) hk).trans hN
  have hbN : 2 ^ b ≤ N := pow_le hb
  -- a state of weight exactly `u` inside `A`
  obtain ⟨U, hUl, hUc, hUA⟩ : ∃ U : List Bool, U.length = b ∧ U.count true = u ∧
      subm U A = true := by
    have h := count_below A (hA ▸ hbN) u
    have h1 : 0 < ((words N A.length).filter fun x =>
        decide (x.count true = u) && subm x A).length := by
      rw [h]; exact Nat.choose_pos hAu
    obtain ⟨U, hU⟩ := List.exists_mem_of_length_pos h1
    rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hU
    exact ⟨U, (length_of_mem_words hU.1).trans hA, hU.2.1, hU.2.2⟩
  have htrans : ∀ x, subm x U = true → subm x A = true := fun x hx =>
    subm_iff.2 fun i hi => subm_iff.1 hUA i (subm_iff.1 hx i hi)
  have hM0 : 0 < u.choose w := Nat.choose_pos hw
  have hML : u.choose w ≤ 2 ^ L := (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by norm_num) (hu.trans hb))
  set ws := (words N b).filter fun x => decide (x.count true = w) with hws
  have hmem : ∀ x, x ∈ ws ↔ x.length = b ∧ x.count true = w := fun x => by
    rw [hws, List.mem_filter, mem_words hbN, decide_eq_true_eq]
  set j := labelBits N L u w with hj
  have hjval : j = Nat.log 2 (u.choose w / (4 * L)) := labelBits_eq (pow_le (hu.trans hb)) w
  have hj1 : 2 ^ j ≤ N := by
    refine le_trans ?_ hN
    refine le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (Nat.div_le_self
      (u.choose w) (4 * L)) |> hjval.le.trans)) ?_
    exact (Nat.pow_log_le_self 2 hM0.ne').trans hML
  have hcolors : words N j ≠ [] := by
    have := length_words hj1
    have h2 := Nat.two_pow_pos j
    intro h; rw [h, List.length_nil] at this; omega
  have hfst := (labelFold_spec hcolors
    ((words N b).filter fun x => decide (x.count true = u)) (2 * (N * N * N)) ws []).2
  have hpot := (labelFold_spec hcolors
    ((words N b).filter fun x => decide (x.count true = u)) (2 * (N * N * N)) ws []).1
  change (layer N L b u w).map Prod.fst = _ at hfst
  change potential _ _ _ (layer N L b u w) [] ≤ _ at hpot
  simp only [List.map_nil, List.nil_append] at hfst
  have hnd : ((layer N L b u w).map Prod.fst).Nodup := by
    rw [hfst]; exact (nodup_words hbN).filter _
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · -- one label
    have h := count_below U (hUl ▸ hbN) w
    have h1 : 0 < ((words N U.length).filter fun x =>
        decide (x.count true = w) && subm x U).length := by
      rw [h, hUc]; exact hM0
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos h1
    rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    have hxl := (length_of_mem_words hx.1).trans hUl
    refine ⟨x, hxl, hx.2.1, htrans x hx.2.2, ?_⟩
    have h2 : x ∈ (layer N L b u w).map Prod.fst := by rw [hfst, hmem]; exact ⟨hxl, hx.2.1⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h2
    rw [lookup_eq hnd hp]
    have h3 := ((labelStep_size (words N j) ((words N b).filter fun x =>
      decide (x.count true = u)) (2 * (N * N * N)) ws ws).2.1 p hp).2
    rw [h0] at h3 hc
    rw [List.length_eq_zero_iff.1 hc]
    simpa [words] using h3
  · have hdiv : u.choose w / (4 * L) ≠ 0 := by
      intro h; rw [h] at hjval; simp at hjval; omega
    have hjM : 2 ^ j * (4 * L) ≤ u.choose w := by
      rw [hjval]
      exact (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hdiv)
    have hlt : potential (words N j) ((words N b).filter fun x => decide (x.count true = u))
        (2 * (N * N * N)) (layer N L b u w) [] < 2 * (N * N * N) := by
      refine hpot.trans_lt ?_
      refine lt_of_le_of_lt (le_of_eq ?_) (initial_bound (s := ((words N b).filter fun x =>
        decide (x.count true = u)).length) hL hN hjM hML ?_)
      · unfold potential
        have h1 : ∀ V ∈ (words N b).filter (fun x => decide (x.count true = u)),
            ((words N j).map fun c => bif witnessed [] V c then 0 else
              phi (words N j).length (2 * (N * N * N)) (ws.filter fun x => subm x V).length).sum =
            2 ^ j * phi (2 ^ j) (2 * (N * N * N)) (u.choose w) := by
          intro V hV
          rw [List.mem_filter, decide_eq_true_eq] at hV
          have hVl := length_of_mem_words hV.1
          have h2 : (ws.filter fun x => subm x V).length = u.choose w := by
            have := count_below V (hVl ▸ hbN) w
            rw [hVl, hV.2] at this
            rw [← this, hws, List.filter_filter]
            congr 2; ext x; rw [Bool.and_comm]
          rw [h2, length_words hj1]
          simp [witnessed, length_words hj1]
        rw [List.map_congr_left h1]; simp
      · refine (List.length_filter_le _ _).trans ?_
        rw [length_words hbN]
        exact Nat.pow_le_pow_right (by norm_num) hb
    have hw := witnessed_of_potential_lt hlt (U := U) (c := c)
      (by rw [List.mem_filter, mem_words hbN, decide_eq_true_eq]; exact ⟨hUl, hUc⟩)
      ((mem_words hj1).2 hc)
    simp only [witnessed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨p, hp, h1, h2⟩ := hw
    have h3 : p.1 ∈ ws := by rw [← hfst]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    exact ⟨p.1, ((hmem _).1 h3).1, ((hmem _).1 h3).2, htrans _ h1, (lookup_eq hnd hp).trans h2⟩

lemma pick_mem_colors {colors : List (List Bool)} (hc : colors ≠ []) (states : List (List Bool))
    (D : ℕ) (T : Table) (x : List Bool) (r : List (List Bool)) :
    pick colors states D T (x :: r) x ∈ colors := by
  obtain ⟨c, hc, h⟩ := exists_label hc states D T x r
  have h1 : c ∈ colors.filter fun c => decide (potential colors states D (T ++ [(x, c)])
      (x :: r).tail ≤ potential colors states D T (x :: r)) :=
    List.mem_filter.2 ⟨hc, decide_eq_true h⟩
  unfold pick
  refine (List.mem_filter.1 (?_ : _ ∈ colors.filter fun c => decide (potential colors states D
    (T ++ [(x, c)]) (x :: r).tail ≤ potential colors states D T (x :: r)))).1
  revert h1
  generalize (colors.filter fun c => decide (potential colors states D (T ++ [(x, c)])
    (x :: r).tail ≤ potential colors states D T (x :: r))) = l
  cases l <;> simp

lemma labelFold_mem {colors : List (List Bool)} (hc : colors ≠ []) (states : List (List Bool))
    (D : ℕ) (r : List (List Bool)) (T : Table) (hT : ∀ p ∈ T, p.2 ∈ colors) :
    ∀ p ∈ (r.foldl (labelStep colors states D) (T, r)).1, p.2 ∈ colors := by
  induction r generalizing T with
  | nil => exact hT
  | cons x r ih =>
    rw [List.foldl_cons]
    refine ih (T ++ [(x, pick colors states D T (x :: r) x)]) fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact hT p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact pick_mem_colors hc states D T x r

/-- Every word of length `b` and weight `w` has a label of exactly `j` bits. -/
theorem layer_label_length {N L b u w : ℕ} (hbN : 2 ^ b ≤ N) (hj : 2 ^ labelBits N L u w ≤ N)
    {x : List Bool} (hx : x.length = b) (hxw : x.count true = w) :
    (lookup (layer N L b u w) x).length = labelBits N L u w := by
  have hcolors : words N (labelBits N L u w) ≠ [] := by
    have := length_words hj
    have h2 := Nat.two_pow_pos (labelBits N L u w)
    intro h; rw [h, List.length_nil] at this; omega
  have hfst := (labelFold_spec hcolors ((words N b).filter fun x => decide (x.count true = u))
    (2 * (N * N * N)) ((words N b).filter fun x => decide (x.count true = w)) []).2
  have hmem := labelFold_mem hcolors ((words N b).filter fun x => decide (x.count true = u))
    (2 * (N * N * N)) ((words N b).filter fun x => decide (x.count true = w)) [] (by simp)
  change (layer N L b u w).map Prod.fst = _ at hfst
  simp only [List.map_nil, List.nil_append] at hfst
  have hnd : ((layer N L b u w).map Prod.fst).Nodup := by
    rw [hfst]; exact (nodup_words hbN).filter _
  have h2 : x ∈ (layer N L b u w).map Prod.fst := by
    rw [hfst, List.mem_filter, mem_words hbN, decide_eq_true_eq]; exact ⟨hx, hxw⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h2
  rw [lookup_eq hnd hp]
  exact length_of_mem_words (hmem p hp)

end ConstantWeightStrongWom
