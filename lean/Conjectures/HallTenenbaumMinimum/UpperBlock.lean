import Conjectures.HallTenenbaumMinimum.UpperCount
import Conjectures.HallTenenbaumMinimum.UpperWeights

/-!
# Hall–Tenenbaum minimum: one cutoff of the upper estimate

`block_abstract` sums over the integers assigned to one cutoff `Y`, given for each of them a
record satisfying the counting, pointwise and saving conditions of Sections 3 and 4 of
`SIEVE.md`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The counting factors of a record multiply to the main term of the sieve. -/
theorem cnt_identity {P : ℕ} (hPk : 2 * Fintype.card ι ≤ P) {Y : ℝ} (hY : 0 ≤ Y) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hSQ : pool P Y ⊆ Q) (r : ℕ → Option (ι × ℕ)) :
    (1 / ∏ p ∈ Q, (modOf p (r p) : ℝ)) *
      ∏ p ∈ (pool P Y).filter (fun p => r p = none), (1 - (Fintype.card ι : ℝ) / p) =
    (∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p)) * ∏ p ∈ Q, cnt P Y p (r p) := by
  set k := Fintype.card ι
  set 𝒮 := pool P Y
  have hpos : ∀ p ∈ 𝒮, 0 < 1 - (k : ℝ) / p := fun p hp =>
    (inv_one_sub_le (hPk.trans ((mem_pool hY).1 hp).2.1.le) ((mem_pool hY).1 hp).1.pos).1
  have hterm : ∀ p ∈ Q, cnt P Y p (r p) = (1 / (modOf p (r p) : ℝ)) *
      (if p ∈ 𝒮 ∧ r p ≠ none then 1 / (1 - (k : ℝ) / p) else 1) := by
    intro p hp
    have hiff : (P < p ∧ (p : ℝ) ≤ Y) ↔ p ∈ 𝒮 := by
      rw [mem_pool hY]; exact ⟨fun h => ⟨hQ p hp, h⟩, fun h => h.2⟩
    rcases hr : r p with _ | ⟨i, e⟩
    · simp [cnt, modOf]
    · simp only [cnt, modOf, Option.elim, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
      by_cases h : p ∈ 𝒮
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; push_cast; field_simp; rfl
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]; push_cast; ring
  rw [prod_congr rfl hterm, prod_mul_distrib, prod_ite, prod_const_one, mul_one]
  have e1 : Q.filter (fun p => p ∈ 𝒮 ∧ r p ≠ none) = 𝒮.filter (fun p => r p ≠ none) := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hSQ h.1, h.1, h.2⟩⟩
  rw [e1, ← prod_filter_mul_prod_filter_not 𝒮 (fun p => r p = none)]
  have e2 : 𝒮.filter (fun p => ¬ r p = none) = 𝒮.filter (fun p => r p ≠ none) := rfl
  rw [e2]
  have e3 : (∏ p ∈ 𝒮.filter (fun p => r p ≠ none), (1 - (k : ℝ) / p)) *
      ∏ p ∈ 𝒮.filter (fun p => r p ≠ none), 1 / (1 - (k : ℝ) / p) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => by
      have := hpos p (mem_of_mem_filter _ hp); field_simp
  have e4 : 1 / ∏ p ∈ Q, (modOf p (r p) : ℝ) = ∏ p ∈ Q, 1 / (modOf p (r p) : ℝ) := by
    rw [prod_div_distrib, prod_const_one]
  rw [e4]
  calc _ = (∏ p ∈ Q, 1 / (modOf p (r p) : ℝ)) *
        ((∏ p ∈ 𝒮.filter (fun p => r p = none), (1 - (k : ℝ) / p)) *
        ((∏ p ∈ 𝒮.filter (fun p => r p ≠ none), (1 - (k : ℝ) / p)) *
        ∏ p ∈ 𝒮.filter (fun p => r p ≠ none), 1 / (1 - (k : ℝ) / p))) := by rw [e3, mul_one]
    _ = _ := by ring

theorem weights_nonneg {P : ℕ} (hPk : 2 * Fintype.card ι ≤ P) {Y ρ : ℝ} {κ : ℕ} (p : ℕ)
    (hp : 2 ≤ p) (t : Option (ι × ℕ)) :
    0 ≤ wt P Y κ p t ∧ 0 ≤ cnt P Y p t ∧ 0 ≤ sv P ρ p t := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rcases t with _ | ie
  · simp [wt, cnt, sv]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [wt, Option.elim]; split_ifs
      · exact zero_le_one.trans (wfun_one_le κ _)
      · exact zero_le_one
    · simp only [cnt, Option.elim]; split_ifs with h1
      · have := (inv_one_sub_le (hPk.trans h1.1.le) (by omega)).1
        positivity
      · positivity
    · simp only [sv, Option.elim]; split_ifs <;> positivity

/-- The count of one record, with the sieve error absorbed. -/
theorem record_count_le {E : ℕ} (hE : SieveBound (Fintype.card ι) E) {h : ι → ℕ}
    (hh : Function.Injective h) {P : ℕ} (hP16 : 16 ≤ P) (hPk : 2 * Fintype.card ι ≤ P)
    (hPh : ∀ i, h i < P) {Y : ℝ} (hYP : (P : ℝ) ≤ Y) {u v : ℕ} (huv : u ≤ v) {X₅ : ℝ}
    (hX₅ : Y ^ E * X₅ ≤ ((v : ℝ) - u) * ∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p))
    (r : ℕ → Option (ι × ℕ)) (hq : (∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, (modOf p (r p) : ℝ)) ≤ X₅) :
    ((recordSet h (Nat.primesLE ⌊Y ^ 2⌋₊) (pool P Y) r u v).card : ℝ) ≤
      3 * ((v : ℝ) - u) * (∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p)) *
        ∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, cnt P Y p (r p) := by
  set k := Fintype.card ι with hk
  set Q := Nat.primesLE ⌊Y ^ 2⌋₊ with hQdef
  set 𝒮 := pool P Y with h𝒮
  set W := ∏ p ∈ 𝒮, (1 - (k : ℝ) / p) with hW
  have hY16 : (16 : ℝ) ≤ Y := le_trans (by exact_mod_cast hP16) hYP
  have hY0 : 0 ≤ Y := by linarith
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
  have h𝒮Q : 𝒮 ⊆ Q := by
    intro p hp
    obtain ⟨hp1, -, hp3⟩ := (mem_pool hY0).1 hp
    exact Nat.mem_primesLE.2 ⟨Nat.le_floor (by nlinarith), hp1⟩
  have hvu : 0 ≤ (v : ℝ) - u := by
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have h1 : ∀ p ∈ 𝒮, 0 ≤ 1 - (k : ℝ) / p ∧ 1 - (k : ℝ) / p ≤ 1 := by
    intro p hp
    have h2 := (inv_one_sub_le (hPk.trans ((mem_pool hY0).1 hp).2.1.le)
      ((mem_pool hY0).1 hp).1.pos).1
    have : (0 : ℝ) ≤ k / p := by positivity
    constructor <;> linarith
  have hW0 : 0 ≤ W := prod_nonneg fun p hp => (h1 p hp).1
  have hWle : W ≤ ∏ p ∈ 𝒮.filter (fun p => r p = none), (1 - (k : ℝ) / p) := by
    rw [hW, ← prod_filter_mul_prod_filter_not 𝒮 (fun p => r p = none)]
    apply mul_le_of_le_one_right (prod_nonneg fun p hp => (h1 p (mem_of_mem_filter _ hp)).1)
    exact prod_le_one₀ (fun p hp => (h1 p (mem_of_mem_filter _ hp)).1)
      (fun p hp => (h1 p (mem_of_mem_filter _ hp)).2)
  have hz : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h2 := count_record hE hh hPk hPh hQ h𝒮Q (fun p hp => ((mem_pool hY0).1 hp).2.1) hz
    (filter_subset _ _) r huv
  have hq0 : 0 < ∏ p ∈ Q, (modOf p (r p) : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast modOf_pos (hQ p hp).pos _
  have hid := cnt_identity hPk hY0 hQ h𝒮Q r
  rw [← hk, ← h𝒮] at hid
  set M₀ := (((v : ℝ) - u) / ∏ p ∈ Q, (modOf p (r p) : ℝ)) *
    ∏ p ∈ 𝒮.filter (fun p => r p = none), (1 - (k : ℝ) / p) with hM₀
  have hM₀' : M₀ = ((v : ℝ) - u) * W * ∏ p ∈ Q, cnt P Y p (r p) := by
    rw [hM₀, div_eq_mul_one_div, mul_assoc, hid, hW]; ring
  have herr : (⌊Y⌋₊ : ℝ) ^ E ≤ M₀ := by
    have h3 : (⌊Y⌋₊ : ℝ) ^ E ≤ Y ^ E := by
      have := Nat.floor_le hY0; gcongr
    have hX0 : 0 < X₅ := lt_of_lt_of_le hq0 hq
    have h5 : Y ^ E ≤ ((v : ℝ) - u) * W / X₅ := by
      rw [le_div_iff₀ hX0]; exact hX₅
    have h6 : ((v : ℝ) - u) * W / X₅ ≤ ((v : ℝ) - u) * W / ∏ p ∈ Q, (modOf p (r p) : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg hvu hW0) hq0 hq
    have h7 : ((v : ℝ) - u) * W / ∏ p ∈ Q, (modOf p (r p) : ℝ) ≤ M₀ := by
      rw [hM₀, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWle hvu) hq0.le
    linarith
  have e5 : 3 * ((v : ℝ) - u) * W * ∏ p ∈ Q, cnt P Y p (r p) = 3 * M₀ := by rw [hM₀']; ring
  rw [e5]
  linarith

/-- The weighted sum over all records. -/
theorem records_sum_le {P : ℕ} (hP16 : 16 ≤ P) (hPk : 2 * Fintype.card ι ≤ P)
    {Y ρ H : ℝ} (hYP : (P : ℝ) ≤ Y) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4)
    (hρH : ρ * Real.log Y ≤ H) {κ : ℕ} {Cw Z : ℝ}
    (hCw : ∀ S : Finset ℕ, ∑ e ∈ S, wfun κ e * (1 / 2) ^ e ≤ Cw)
    (hZ : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) → ∑ n ∈ S, √(n : ℝ) / (n : ℝ) ^ 2 ≤ Z)
    {G : (ι → ℕ) → ℝ} {A₀ C₀ : ℝ} (hG : Growth G A₀ C₀) (Emax : ℕ) :
    ∃ R : Finset (ℕ → Option (ι × ℕ)),
      (∀ r : ℕ → Option (ι × ℕ), (∀ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, r p ∈ states Emax) →
        (∀ p ∉ Nat.primesLE ⌊Y ^ 2⌋₊, r p = none) → r ∈ R) ∧
      ∑ r ∈ R, G (marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊) r) *
        ∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, gw P Y ρ κ p (r p) ≤
      ((1 + Fintype.card ι * Cw) ^ (P + 1) *
        Real.exp (8 * Fintype.card ι * Cw * Z + 8 * Fintype.card ι * Real.exp (2 * H))) *
      ∑' m : ι → ℕ, (∏ i, (∑ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, αfun (Fintype.card ι) P Y ρ p) ^ m i /
        (m i).factorial) * G m := by
  set k := Fintype.card ι with hk
  set Q := Nat.primesLE ⌊Y ^ 2⌋₊ with hQdef
  set A := Real.exp (2 * H) with hA
  have hY16 : (16 : ℝ) ≤ Y := le_trans (by exact_mod_cast hP16) hYP
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.1 hp).2
  have hQY : ∀ p ∈ Q, (p : ℝ) ≤ Y ^ 2 := fun p hp =>
    (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 hp).1
  have hgw0 : ∀ p ∈ Q, ∀ t : Option (ι × ℕ), 0 ≤ gw P Y ρ κ p t := by
    intro p hp t
    obtain ⟨h1, h2, h3⟩ := weights_nonneg hPk (Y := Y) (ρ := ρ) (κ := κ) p (hQ p hp).two_le t
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hCw0 : 0 ≤ Cw := le_trans (by simp) (hCw ∅)
  have hwin : ∑ p ∈ Q.filter (fun p : ℕ => Y < p), 1 / (p : ℝ) ≤ 4 :=
    sum_inv_square_window_le (by linarith) _ (fun p hp =>
      ⟨hQ p (mem_of_mem_filter _ hp), (mem_filter.1 hp).2, hQY p (mem_of_mem_filter _ hp)⟩)
  obtain ⟨R, hR1, hR2⟩ := exists_records (none : Option (ι × ℕ)) (states Emax) (markOf P Y)
    (fun p t => if p ∈ Q then gw P Y ρ κ p t else 0)
    (fun p t => by split_ifs with hp; exacts [hgw0 p hp t, le_rfl])
    (cfun k P Y A Cw) (αfun k P Y ρ) (αfun_nonneg hPk) Q
    (fun p hp => by
      simp only [ite_eq_left hp]
      refine local_none_le hP16 hPk hρ hCw Emax (hQ p hp).two_le (fun hYp => ?_)
      have hp0 : (0 : ℝ) < p := by linarith
      calc (p : ℝ) ^ ρ ≤ (Y ^ 2) ^ ρ := Real.rpow_le_rpow hp0.le (hQY p hp) hρ0
        _ = Real.exp (2 * (ρ * Real.log Y)) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]; push_cast; ring_nf
        _ ≤ A := Real.exp_le_exp.2 (by linarith))
    (fun p => by
      have hp0 : (0 : ℝ) ≤ p := by positivity
      unfold cfun; split_ifs <;> positivity)
    (fun p hp i => by simp only [ite_eq_left hp]; exact local_some_le hPk Emax i)
  have hRsum := sum_records_le (mark := markOf P Y) (Q := Q) (R := R)
    (g := fun p t => if p ∈ Q then gw P Y ρ κ p t else 0) (K := ∏ p ∈ Q, (1 + cfun k P Y A Cw p))
    (μ := ∑ p ∈ Q, αfun k P Y ρ p) (prod_nonneg fun p _ => by
      have hp0 : (0 : ℝ) ≤ p := by positivity
      unfold cfun; split_ifs <;> positivity)
    (sum_nonneg fun p _ => αfun_nonneg hPk p) hR2 hG
  have hKc := prod_cfun_le (k := k) (P := P) (Y := Y) (A := A) (Cw := Cw) (Z := Z)
    (Real.exp_pos _).le hCw0 hZ Q (fun p hp => (hQ p hp).one_lt.le) hwin
  refine ⟨R, hR1, ?_⟩
  have h1 : ∀ r ∈ R, G (marks (markOf P Y) Q r) * ∏ p ∈ Q, gw P Y ρ κ p (r p) =
      G (marks (markOf P Y) Q r) * ∏ p ∈ Q, (if p ∈ Q then gw P Y ρ κ p (r p) else 0) :=
    fun r _ => by rw [prod_congr rfl (fun p hp => ite_eq_left hp)]
  rw [sum_congr rfl h1]
  refine hRsum.trans ?_
  have h2 : 0 ≤ ∑' m : ι → ℕ, (∏ i, (∑ p ∈ Q, αfun k P Y ρ p) ^ m i / (m i).factorial) * G m :=
    tsum_nonneg fun m => mul_nonneg (prod_nonneg fun i _ => div_nonneg (pow_nonneg
      (sum_nonneg fun p _ => αfun_nonneg hPk p) _) (by positivity)) (hG.nonneg m)
  exact mul_le_mul_of_nonneg_right hKc h2

/-- **One cutoff.** -/
theorem block_abstract {E : ℕ} (hE : SieveBound (Fintype.card ι) E) {h : ι → ℕ}
    (hh : Function.Injective h) {P : ℕ} (hP16 : 16 ≤ P) (hPk : 2 * Fintype.card ι ≤ P)
    (hPh : ∀ i, h i < P) {Y ρ H : ℝ} (hYP : (P : ℝ) ≤ Y) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4)
    (hρH : ρ * Real.log Y ≤ H) {κ : ℕ} {Cw Z : ℝ}
    (hCw : ∀ S : Finset ℕ, ∑ e ∈ S, wfun κ e * (1 / 2) ^ e ≤ Cw)
    (hZ : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) → ∑ n ∈ S, √(n : ℝ) / (n : ℝ) ^ 2 ≤ Z)
    {G : (ι → ℕ) → ℝ} {A₀ C₀ : ℝ} (hG : Growth G A₀ C₀) (Emax : ℕ) {u v : ℕ} (huv : u ≤ v)
    (N : Finset ℕ) (Fn : ℕ → ℝ) (rec : ℕ → ℕ → Option (ι × ℕ)) {X₅ c₀ S₀ : ℝ}
    (hX₅ : Y ^ E * X₅ ≤ ((v : ℝ) - u) * ∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p))
    (hc₀ : 0 ≤ c₀) (hS₀ : 0 ≤ S₀)
    (hrec : ∀ n ∈ N, (∀ p ∉ Nat.primesLE ⌊Y ^ 2⌋₊, rec n p = none) ∧
      (∀ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, rec n p ∈ states Emax) ∧
      n ∈ recordSet h (Nat.primesLE ⌊Y ^ 2⌋₊) (pool P Y) (rec n) u v ∧
      (∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, (modOf p (rec n p) : ℝ)) ≤ X₅ ∧
      Fn n ≤ c₀ * (∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, wt P Y κ p (rec n p)) *
        G (marks (markOf P Y) (Nat.primesLE ⌊Y ^ 2⌋₊) (rec n)) ∧
      1 ≤ S₀ * ∏ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, sv P ρ p (rec n p)) :
    ∑ n ∈ N, Fn n ≤ 3 * (((v : ℝ) - u) * ∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p)) * c₀ *
      S₀ * ((1 + Fintype.card ι * Cw) ^ (P + 1) *
        Real.exp (8 * Fintype.card ι * Cw * Z + 8 * Fintype.card ι * Real.exp (2 * H))) *
      ∑' m : ι → ℕ, (∏ i, (∑ p ∈ Nat.primesLE ⌊Y ^ 2⌋₊, αfun (Fintype.card ι) P Y ρ p) ^ m i /
        (m i).factorial) * G m := by
  set Q := Nat.primesLE ⌊Y ^ 2⌋₊ with hQdef
  set W := ∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p) with hW
  obtain ⟨R, hR1, hR2⟩ := records_sum_le hP16 hPk hYP hρ0 hρ hρH hCw hZ hG Emax
  set K := (1 + Fintype.card ι * Cw) ^ (P + 1) *
    Real.exp (8 * Fintype.card ι * Cw * Z + 8 * Fintype.card ι * Real.exp (2 * H))
  set T := ∑' m : ι → ℕ, (∏ i, (∑ p ∈ Q, αfun (Fintype.card ι) P Y ρ p) ^ m i /
    (m i).factorial) * G m
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (Nat.mem_primesLE.1 hp).2.two_le
  have hvu : 0 ≤ (v : ℝ) - u := by
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have hW0 : 0 ≤ W := prod_nonneg fun p hp =>
    (inv_one_sub_le (hPk.trans (mem_filter.1 hp).2.le)
      (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2.pos).1.le
  set Φ : (ℕ → Option (ι × ℕ)) → ℝ := fun r => c₀ * S₀ *
    (∏ p ∈ Q, (wt P Y κ p (r p) * sv P ρ p (r p))) * G (marks (markOf P Y) Q r) with hΦ
  have hΦ0 : ∀ r, 0 ≤ Φ r := fun r => mul_nonneg (mul_nonneg (mul_nonneg hc₀ hS₀)
    (prod_nonneg fun p hp => mul_nonneg (weights_nonneg hPk (Y := Y) (ρ := ρ) (κ := κ) p
      (hQ2 p hp) _).1 (weights_nonneg hPk (Y := Y) (ρ := ρ) (κ := κ) p (hQ2 p hp) _).2.2))
      (hG.nonneg _)
  have hstepA : ∀ n ∈ N, Fn n ≤ Φ (rec n) := by
    intro n hn
    obtain ⟨-, -, -, -, h5, h6⟩ := hrec n hn
    have h7 : 0 ≤ c₀ * (∏ p ∈ Q, wt P Y κ p (rec n p)) * G (marks (markOf P Y) Q (rec n)) :=
      mul_nonneg (mul_nonneg hc₀ (prod_nonneg fun p hp => (weights_nonneg hPk (Y := Y) (ρ := ρ)
        (κ := κ) p (hQ2 p hp) _).1)) (hG.nonneg _)
    calc Fn n ≤ c₀ * (∏ p ∈ Q, wt P Y κ p (rec n p)) * G (marks (markOf P Y) Q (rec n)) * 1 := by
          rw [mul_one]; exact h5
      _ ≤ c₀ * (∏ p ∈ Q, wt P Y κ p (rec n p)) * G (marks (markOf P Y) Q (rec n)) *
          (S₀ * ∏ p ∈ Q, sv P ρ p (rec n p)) := mul_le_mul_of_nonneg_left h6 h7
      _ = _ := by simp only [hΦ, prod_mul_distrib]; ring
  have hstepD : ∀ r ∈ N.image rec, ((N.filter (fun n => rec n = r)).card : ℝ) ≤
      3 * ((v : ℝ) - u) * W * ∏ p ∈ Q, cnt P Y p (r p) := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hr
    have hsub : N.filter (fun n' => rec n' = rec n) ⊆ recordSet h Q (pool P Y) (rec n) u v := by
      intro n' hn'
      obtain ⟨hn'1, hn'2⟩ := mem_filter.1 hn'
      have := (hrec n' hn'1).2.2.1
      rwa [hn'2] at this
    have h1 : ((N.filter (fun n' => rec n' = rec n)).card : ℝ) ≤
        ((recordSet h Q (pool P Y) (rec n) u v).card : ℝ) := by exact_mod_cast card_le_card hsub
    exact h1.trans (record_count_le hE hh hP16 hPk hPh hYP huv hX₅ (rec n) (hrec n hn).2.2.2.1)
  have hgwΦ : ∀ r, (∏ p ∈ Q, cnt P Y p (r p)) * Φ r =
      c₀ * S₀ * (G (marks (markOf P Y) Q r) * ∏ p ∈ Q, gw P Y ρ κ p (r p)) := by
    intro r
    simp only [hΦ, gw, prod_mul_distrib]
    ring
  calc ∑ n ∈ N, Fn n ≤ ∑ n ∈ N, Φ (rec n) := sum_le_sum hstepA
    _ = ∑ r ∈ N.image rec, ((N.filter (fun n => rec n = r)).card : ℝ) * Φ r := by
        rw [sum_comp]; simp only [nsmul_eq_mul]
    _ ≤ ∑ r ∈ N.image rec, (3 * ((v : ℝ) - u) * W * ∏ p ∈ Q, cnt P Y p (r p)) * Φ r :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hstepD r hr) (hΦ0 r)
    _ = 3 * ((v : ℝ) - u) * W * c₀ * S₀ * ∑ r ∈ N.image rec,
          G (marks (markOf P Y) Q r) * ∏ p ∈ Q, gw P Y ρ κ p (r p) := by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by rw [mul_assoc, hgwΦ]; ring
    _ ≤ 3 * ((v : ℝ) - u) * W * c₀ * S₀ * ∑ r ∈ R,
          G (marks (markOf P Y) Q r) * ∏ p ∈ Q, gw P Y ρ κ p (r p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro r hr
          obtain ⟨n, hn, rfl⟩ := mem_image.1 hr
          exact hR1 _ (hrec n hn).2.1 (hrec n hn).1
        · intro r _ _
          exact mul_nonneg (hG.nonneg _) (prod_nonneg fun p hp => by
            obtain ⟨h1, h2, h3⟩ := weights_nonneg hPk (Y := Y) (ρ := ρ) (κ := κ) p (hQ2 p hp)
              (r p)
            exact mul_nonneg (mul_nonneg h1 h2) h3)
    _ ≤ 3 * ((v : ℝ) - u) * W * c₀ * S₀ * (K * T) := by gcongr
    _ = _ := by ring

end HallTenenbaumMinimum
