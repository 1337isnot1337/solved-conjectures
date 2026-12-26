import Definitions.Def_Prove2MeParasharRigidity

open Matrix
open Prove2MeParasharRigidity

variable {n : ℕ} {R : Type*} [CommRing R]


private lemma sum_eq_single_col (i : Fin n) (a : R) (f : Fin n → R) :
    (∑ k : Fin n, (if i = k then a else 0) * f k) = a * f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have h : ¬ (i = k) := fun h' => hk h'.symm
    simp [h]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_eq_single_row (j : Fin n) (a : R) (f : Fin n → R) :
    (∑ k : Fin n, f k * (if k = j then a else 0)) = f j * a := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma sum_succ_val (i : Fin n) (f : Fin n → R) :
    (∑ k : Fin n, (if i.val + 1 = k.val then (1 : R) else 0) * f k)
      = if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0 := by
  by_cases h : i.val + 1 < n
  · rw [dif_pos h]
    rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
    · simp
    · intro k _ hk
      have hne : i.val + 1 ≠ k.val := by
        intro hv
        apply hk
        exact Fin.ext hv.symm
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro k _
    have hne : i.val + 1 ≠ k.val := by
      intro hv
      exact h (hv ▸ k.isLt)
    simp [hne]

private lemma sum_pred_val (j : Fin n) (f : Fin n → R) :
    (∑ k : Fin n, (if k.val + 1 = j.val then (1 : R) else 0) * f k)
      = if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0 := by
  by_cases h : 0 < j.val
  · rw [dif_pos h]
    have hj : j.val - 1 + 1 = j.val := by omega
    rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin n)]
    · simp [hj]
    · intro k _ hk
      have hne : k.val + 1 ≠ j.val := by
        intro hv
        apply hk
        apply Fin.ext
        simp only
        omega
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro k _
    have hj0 : j.val = 0 := by omega
    have hne : k.val + 1 ≠ j.val := by omega
    simp [hne]

private lemma bidiag_mul_apply (c : Fin n → R) (x : Mat n R) (i j : Fin n) :
    (bidiag c * x) i j = c i * x i j +
      (if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ j else 0) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      bidiag c i k * x k j =
        (if i = k then c i else (0 : R)) * x k j +
        (if i.val + 1 = k.val then (1 : R) else 0) * x k j := by
    intro k
    by_cases hik : i = k
    · subst hik
      have hne : i.val + 1 ≠ i.val := by omega
      simp [bidiag, hne]
    · by_cases hv : i.val + 1 = k.val
      · simp [bidiag, hik, hv]
      · simp [bidiag, hik, hv]
  calc (∑ k : Fin n, bidiag c i k * x k j)
      = ∑ k : Fin n,
          ((if i = k then c i else (0 : R)) * x k j +
            (if i.val + 1 = k.val then (1 : R) else 0) * x k j) :=
        Finset.sum_congr rfl (fun k _ => hterm k)
    _ = (∑ k : Fin n, (if i = k then c i else (0 : R)) * x k j) +
          (∑ k : Fin n, (if i.val + 1 = k.val then (1 : R) else 0) * x k j) := by
        rw [Finset.sum_add_distrib]
    _ = c i * x i j +
          (if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ j else 0) := by
        rw [sum_eq_single_col, sum_succ_val]

private lemma bidiag_mul_apply_right (c : Fin n → R) (x : Mat n R) (i j : Fin n) :
    (x * bidiag c) i j = x i j * c j +
      (if h : 0 < j.val then x i ⟨j.val - 1, by omega⟩ else 0) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      x i k * bidiag c k j =
        x i k * (if k = j then c j else (0 : R)) +
        x i k * (if k.val + 1 = j.val then (1 : R) else 0) := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      have hne : k.val + 1 ≠ k.val := by omega
      simp [bidiag, hne]
    · by_cases hv : k.val + 1 = j.val
      · simp [bidiag, hkj, hv]
      · simp [bidiag, hkj, hv]
  calc (∑ k : Fin n, x i k * bidiag c k j)
      = ∑ k : Fin n,
          (x i k * (if k = j then c j else (0 : R)) +
            x i k * (if k.val + 1 = j.val then (1 : R) else 0)) :=
        Finset.sum_congr rfl (fun k _ => hterm k)
    _ = (∑ k : Fin n, x i k * (if k = j then c j else (0 : R))) +
          (∑ k : Fin n, x i k * (if k.val + 1 = j.val then (1 : R) else 0)) := by
        rw [Finset.sum_add_distrib]
    _ = x i j * c j +
          (if h : 0 < j.val then x i ⟨j.val - 1, by omega⟩ else 0) := by
        rw [sum_eq_single_row]
        congr 1
        -- second sum: f k * (if ... then 1 else 0) vs (if...)*f k
        rw [show (∑ k : Fin n, x i k * (if k.val + 1 = j.val then (1 : R) else 0))
              = ∑ k : Fin n, (if k.val + 1 = j.val then (1 : R) else 0) * x i k by
              apply Finset.sum_congr rfl; intro k _; ring]
        exact sum_pred_val j (fun k => x i k)


private lemma upper_of_intertwine (c : Fin n → R) (m x : Mat n R)
    (hm : upper m) (hdiag : ∀ i, m i i = c i) (heq : bidiag c * x = x * m) :
    upper x := by
  intro i j hji
  have hcol : ∀ (k : ℕ) (j : Fin n), j.val = k →
      ∀ (i : Fin n), j.val < i.val → x i j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj i hji
      have hprev : ∀ (k' i' : Fin n), k'.val < j.val → k'.val < i'.val → x i' k' = 0 := by
        intro k' i' hkj hki'
        exact ih k'.val (by omega) k' rfl i' hki'
      have hentry : ∀ (i' : Fin n), j.val ≤ i'.val →
          c i' * x i' j +
            (if h : i'.val + 1 < n then x ⟨i'.val + 1, h⟩ j else 0) = x i' j * c j := by
        intro i' hi'
        have h := congrFun (congrFun heq i') j
        rw [bidiag_mul_apply] at h
        have hsum : (x * m) i' j = x i' j * c j := by
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single j]
          · simp [hdiag j]
          · intro kk _ hkj_ne
            by_cases hlt : kk.val < j.val
            · have hx : x i' kk = 0 := hprev kk i' hlt (by omega)
              simp [hx]
            · have hgt : j.val < kk.val := by
                have : kk.val ≠ j.val := fun h' => hkj_ne (Fin.ext h')
                omega
              rw [hm kk j hgt]
              simp
          · intro hjmem
            exact absurd (Finset.mem_univ j) hjmem
        rw [hsum] at h
        exact h
      have hnext0 : (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ j else 0) = 0 := by
        have hbase := hentry j le_rfl
        rw [mul_comm (x j j) (c j)] at hbase
        have h2 : c j * x j j +
            (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ j else 0) =
            c j * x j j + 0 := by simpa using hbase
        exact add_left_cancel (a := c j * x j j) h2
      have hstep : ∀ (i' : Fin n), j.val ≤ i'.val → x i' j = 0 →
          ∀ h : i'.val + 1 < n, x ⟨i'.val + 1, h⟩ j = 0 := by
        intro i' hi' hx h
        have hE := hentry i' hi'
        rw [hx, mul_zero, zero_mul, zero_add] at hE
        simpa [h] using hE
      have hchain : ∀ d : ℕ, ∀ (i' : Fin n), i'.val = j.val + (d + 1) → x i' j = 0 := by
        intro d
        induction d with
        | zero =>
          intro i' hi'
          have hlt : j.val + 1 < n := by omega
          have hi_eq : i' = ⟨j.val + 1, hlt⟩ := Fin.ext (by simpa using hi')
          rw [hi_eq]
          simpa [hlt] using hnext0
        | succ d ih =>
          intro i' hi'
          have hprevlt : j.val + (d + 1) < n := by omega
          let ip : Fin n := ⟨j.val + (d + 1), hprevlt⟩
          have hzero : x ip j = 0 := ih ip rfl
          have hlt : ip.val + 1 < n := by
            have hip : ip.val = j.val + (d + 1) := rfl
            omega
          have hi_eq : i' = ⟨ip.val + 1, hlt⟩ := by
            apply Fin.ext
            simp only
            change i'.val = j.val + (d + 1) + 1
            omega
          rw [hi_eq]
          exact hstep ip (by simp [ip]) hzero hlt
      let d := i.val - j.val - 1
      have hd : i.val = j.val + (d + 1) := by
        dsimp [d]
        omega
      exact hchain d i hd
  exact hcol j.val j rfl i hji


private lemma upper_of_commutator (c : Fin n → R) (x : Mat n R)
    (hcomm : ∀ i j, j ≤ i → (x * bidiag c - bidiag c * x) i j = 0) :
    upper x := by
  have base1 : ∀ (i j : Fin n), j.val + 1 = i.val → x i j = 0 := by
    have hdesc : ∀ k : ℕ, ∀ (ii jj : Fin n), jj.val + 1 = ii.val →
        n - ii.val = k → x ii jj = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro ii jj hjj hk
        have hcommii := hcomm ii ii le_rfl
        rw [Matrix.sub_apply, bidiag_mul_apply_right, bidiag_mul_apply] at hcommii
        have hpos : 0 < ii.val := by omega
        have hpred : (⟨ii.val - 1, by omega⟩ : Fin n) = jj := by
          apply Fin.ext
          simp only
          omega
        rw [dif_pos hpos, hpred] at hcommii
        rw [mul_comm (x ii ii) (c ii)] at hcommii
        have hcancel : c ii * x ii ii + x ii jj -
            (c ii * x ii ii + (if h : ii.val + 1 < n then x ⟨ii.val + 1, h⟩ ii else 0))
            = x ii jj - (if h : ii.val + 1 < n then x ⟨ii.val + 1, h⟩ ii else 0) := by
          ring
        rw [hcancel] at hcommii
        by_cases htop : ii.val + 1 < n
        · rw [dif_pos htop] at hcommii
          have hrel : x ii jj = x ⟨ii.val + 1, htop⟩ ii := sub_eq_zero.mp hcommii
          have hklt : n - (⟨ii.val + 1, htop⟩ : Fin n).val < k := by
            simp only
            omega
          have hnext : x ⟨ii.val + 1, htop⟩ ii = 0 :=
            ihk (n - (ii.val + 1)) hklt ⟨ii.val + 1, htop⟩ ii (by simp) rfl
          exact hrel.trans hnext
        · rw [dif_neg htop] at hcommii
          simpa using hcommii
    intro i j hij
    exact hdesc (n - i.val) i j hij rfl
  have hD : ∀ D : ℕ, 1 ≤ D → ∀ (i j : Fin n), j.val + D = i.val → x i j = 0 := by
    intro D
    induction D using Nat.strong_induction_on with
    | h D ih =>
      intro hDpos i j hij
      cases D with
      | zero => omega
      | succ D1 =>
        cases D1 with
        | zero => exact base1 i j (by simpa using hij)
        | succ D2 =>
          have hprev : ∀ (ii jj : Fin n), jj.val + (D2 + 1) = ii.val → x ii jj = 0 := by
            intro ii jj hjj
            exact ih (D2 + 1) (by omega) (by omega) ii jj hjj
          have hdesc : ∀ k : ℕ, ∀ (ii jj : Fin n),
              jj.val + (D2 + 2) = ii.val → n - ii.val = k → x ii jj = 0 := by
            intro k
            induction k using Nat.strong_induction_on with
            | h k ihk =>
              intro ii jj hjj hk
              have hjv : jj.val + 1 < n := by omega
              let jq : Fin n := ⟨jj.val + 1, hjv⟩
              have hdistq : jq.val + (D2 + 1) = ii.val := by
                simp only [jq]
                omega
              have hxq : x ii jq = 0 := hprev ii jq hdistq
              have hcommii := hcomm ii jq (by simp [jq]; omega)
              rw [Matrix.sub_apply, bidiag_mul_apply_right, bidiag_mul_apply] at hcommii
              have hposq : 0 < jq.val := by simp [jq]
              have hpredq : (⟨jq.val - 1, by omega⟩ : Fin n) = jj := by
                apply Fin.ext
                simp only [jq]
                omega
              rw [dif_pos hposq, hpredq] at hcommii
              simp only [hxq, mul_zero, zero_mul, zero_add] at hcommii
              by_cases htop : ii.val + 1 < n
              · rw [dif_pos htop] at hcommii
                have hrel : x ii jj = x ⟨ii.val + 1, htop⟩ jq := sub_eq_zero.mp hcommii
                have hklt : n - (⟨ii.val + 1, htop⟩ : Fin n).val < k := by
                  simp only
                  omega
                have hnext : x ⟨ii.val + 1, htop⟩ jq = 0 :=
                  ihk (n - (ii.val + 1)) hklt ⟨ii.val + 1, htop⟩ jq
                    (by simp only [jq]; omega) rfl
                exact hrel.trans hnext
              · rw [dif_neg htop] at hcommii
                simpa using hcommii
          exact hdesc (n - i.val) i j (by omega) rfl
  intro i j hji
  let D := i.val - j.val
  have hDpos : 1 ≤ D := by dsimp [D]; omega
  have hDval : j.val + D = i.val := by dsimp [D]; omega
  exact hD D hDpos i j hDval

theorem solution {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (x : Mat n R) :
    (∀ m : Mat n R, upper m → (∀ i, m i i = c i) → bidiag c * x = x * m → upper x) ∧
    ((∀ i j, j ≤ i → (x * bidiag c - bidiag c * x) i j = 0) → upper x) := by
  constructor
  · intro m hm hdiag heq
    exact upper_of_intertwine c m x hm hdiag heq
  · intro hcomm
    exact upper_of_commutator c x hcomm
