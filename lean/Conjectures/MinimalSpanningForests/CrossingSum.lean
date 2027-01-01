import Conjectures.MinimalSpanningForests.CrossingBound

/-!
# The sum over the paths in a face

The end of the proof of Lemma 8. The event `EE k st v X Y` says that the vertices in `X` are bad, the
vertices in `Y` are weak, and there is a path of `k` steps that starts at `v`, does not meet `X ∪ Y`
later, and ends at a bad vertex. The state `st` is `none` if `v` is bad, and it is `some d` if `v` has
been reached by a step in the `z`-direction number `d`.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-- The steps in the `z`-direction. -/
noncomputable def zz (B : Type) [Group B] (d : Bool) : Gam B := av 1 (cond d 1 (-1)) 1

lemma zz_mem_SA (d : Bool) : zz B d ∈ SA B := by
  refine av_mem_SA (Or.inl ⟨rfl, ?_⟩) (Or.inr (Or.inl ?_)) <;> cases d <;> simp

lemma zz_mul_zz (d : Bool) : zz B d * zz B (!d) = 1 := by
  rw [zz, zz, av_mul, mul_one, mul_one]
  have : (cond d 1 (-1) : ℤ) + cond (!d) 1 (-1) = 0 := by cases d <;> rfl
  rw [this, av_one]

open Classical in
/-- The events for the paths with `k` steps. -/
noncomputable def EE (p : ℝ) (N : ℕ) : ℕ → Option Bool → Gam B → Finset (Gam B) → Finset (Gam B) →
    Set (Om B)
  | 0, none, _, X, Y => BW p N X Y
  | 0, some _, _, _, _ => ∅
  | k + 1, none, v, X, Y =>
      (⋃ s ∈ SA B, ⋃ (_ : v * s ∉ X ∪ Y), EE p N k none (v * s) (insert (v * s) X) Y) ∪
        ⋃ d, ⋃ (_ : v * zz B d ∉ X ∪ Y), EE p N k (some d) (v * zz B d) X (insert (v * zz B d) Y)
  | k + 1, some d, v, X, Y =>
      (⋃ (_ : v * zz B d ∉ X ∪ Y), EE p N k none (v * zz B d) (insert (v * zz B d) X) Y) ∪
        ⋃ (_ : v * zz B d ∉ X ∪ Y), EE p N k (some d) (v * zz B d) X (insert (v * zz B d) Y)

/-- A path in `KG` belongs to one of the events. -/
lemma mem_EE {ω : Om B} {p : ℝ} {N : ℕ} {v w : Gam B} (q : (KG ω p N).Walk v w) (hq : q.IsPath)
    (hw : ¬ good ω p w) (X Y : Finset (Gam B)) (hXY : ω ∈ BW p N X Y)
    (hav : ∀ u ∈ q.support, u ≠ v → u ∉ X ∧ u ∉ Y) :
    (¬ good ω p v → v ∈ X → ω ∈ EE p N q.length none v X Y) ∧
      ∀ d, good ω p v → v ∈ Y → (v * zz B (!d) ∈ X ∨ v * zz B (!d) ∈ Y) →
        ω ∈ EE p N q.length (some d) v X Y := by
  classical
  induction q generalizing X Y with
  | nil => exact ⟨fun _ _ ↦ hXY, fun _ h ↦ (hw h).elim⟩
  | @cons v u w h q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    have huv : u ≠ v := h.ne'
    have hsup : u ∈ (SimpleGraph.Walk.cons h q).support := by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support
    obtain ⟨uX, uY⟩ := hav u hsup huv
    have hrest : ∀ x ∈ q.support, x ≠ u → (x ∉ X ∧ x ∉ Y) ∧ x ≠ u := by
      intro x hx hxu
      refine ⟨hav x ?_ ?_, hxu⟩
      · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx
      · rintro rfl; exact hq.2 hx
    have hnot : u ∉ X ∪ Y := by rw [Finset.mem_union, not_or]; exact ⟨uX, uY⟩
    have toBad : ¬ good ω p u → ω ∈ EE p N q.length none u (insert u X) Y := fun hu ↦ by
      refine (ih hq.1 hw (insert u X) Y ⟨fun x hx ↦ ?_, hXY.2⟩ fun x hx hxu ↦ ?_).1 hu
        (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [hu, hXY.1 x hx]
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hrest x hx hxu
        exact ⟨fun h ↦ (Finset.mem_insert.1 h).elim h3 h1, h2⟩
    have toWeak : ∀ d, good ω p u → Weak ω p N u → (u * zz B (!d) ∈ X ∨ u * zz B (!d) ∈ Y) →
        ω ∈ EE p N q.length (some d) u X (insert u Y) := fun d hu hwk hb ↦ by
      refine (ih hq.1 hw X (insert u Y) ⟨hXY.1, fun x hx ↦ ?_⟩ fun x hx hxu ↦ ?_).2 d hu
        (Finset.mem_insert_self _ _) (hb.imp_right (Finset.mem_insert_of_mem))
      · rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [hwk, hXY.2 x hx]
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hrest x hx hxu
        exact ⟨h1, fun h ↦ (Finset.mem_insert.1 h).elim h3 h2⟩
    have hz : (v⁻¹ * u ∈ SA B ∧ ¬ good ω p v ∧ ¬ good ω p u) ∨
        ((∃ d, u = v * zz B d) ∧ Weak ω p N v ∧ Weak ω p N u) := by
      rcases h with h | ⟨h | h, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨true, h⟩, h2⟩
      · refine Or.inr ⟨⟨false, ?_⟩, h2⟩
        rw [h]; have := zz_mul_zz (B := B) true
        change av 1 1 1 * zz B false = 1 at this
        rw [mul_assoc, this, mul_one]
    have hback : ∀ d, u = v * zz B d → u * zz B (!d) = v := fun d hd ↦ by
      rw [hd, mul_assoc, zz_mul_zz, mul_one]
    constructor
    · intro hv hvX
      change ω ∈ EE p N (q.length + 1) none v X Y
      by_cases hu : good ω p u
      · rcases hz with ⟨-, -, h⟩ | ⟨⟨d, rfl⟩, -, hwk⟩
        · exact (h hu).elim
        · right
          exact mem_iUnion₂.2 ⟨d, hnot, toWeak d hu hwk (Or.inl (by rwa [hback d rfl]))⟩
      · left
        obtain ⟨s, hs, rfl⟩ : ∃ s ∈ SA B, u = v * s := by
          rcases hz with ⟨h, -⟩ | ⟨⟨d, rfl⟩, -⟩
          · exact ⟨_, h, (mul_inv_cancel_left _ _).symm⟩
          · exact ⟨_, zz_mem_SA d, rfl⟩
        exact mem_iUnion₂.2 ⟨s, hs, mem_iUnion.2 ⟨hnot, toBad hu⟩⟩
    · intro d hv hvY hprev
      change ω ∈ EE p N (q.length + 1) (some d) v X Y
      obtain ⟨⟨e, rfl⟩, -, hwk⟩ := hz.resolve_left fun h ↦ h.2.1 hv
      obtain rfl : e = d := by
        by_contra hne
        have : e = !d := by cases e <;> cases d <;> simp_all
        rw [← this] at hprev
        exact hprev.elim uX uY
      by_cases hu : good ω p (v * zz B e)
      · right
        exact mem_iUnion.2 ⟨hnot, toWeak e hu hwk (Or.inr (by rwa [hback e rfl]))⟩
      · left; exact mem_iUnion.2 ⟨hnot, toBad hu⟩

/-- A path in `KG` stays in a face, and each step changes the `z`-coordinate by at most one. -/
lemma KG_coord {ω : Om B} {p : ℝ} {N : ℕ} {v w : Gam B} (q : (KG ω p N).Walk v w) :
    ∃ j : ℤ, |j| ≤ q.length ∧ w.right = v.right * gm ^ j := by
  induction q with
  | nil => exact ⟨0, by simp, by rw [zpow_zero, mul_one]⟩
  | @cons v u w h q ih =>
    obtain ⟨j, hj, e⟩ := ih
    obtain ⟨i, hi, e'⟩ : ∃ i : ℤ, |i| ≤ 1 ∧ u.right = v.right * gm ^ i := by
      rcases h with ⟨⟨-, g, n, b, hs, h⟩, -⟩ | ⟨h | h, -⟩
      · refine ⟨n, ?_, ?_⟩
        · rcases hs with ⟨-, rfl | rfl | rfl⟩ | ⟨rfl, -⟩ <;> simp
        · rw [← mul_av_right v g n b, ← h, mul_inv_cancel_left]
      · exact ⟨1, by simp, by rw [h]; rfl⟩
      · refine ⟨-1, by simp, ?_⟩
        rw [h, mul_av_right, mul_assoc, ← zpow_add]; simp
    refine ⟨i + j, ?_, by rw [e, e', mul_assoc, zpow_add]⟩
    rw [SimpleGraph.Walk.length_cons]; push_cast
    have := abs_add_le i j; omega

/-! ## The recursion -/

lemma iUnion_true' {Ω : Type*} {P : Prop} (h : P) (E : Set Ω) : ⋃ (_ : P), E = E := by simp [h]

lemma iUnion_false' {Ω : Type*} {P : Prop} (h : ¬ P) (E : Set Ω) : ⋃ (_ : P), E = ∅ := by simp [h]

/-- The bounds for the two states. -/
noncomputable def bb (e r c : ℝ≥0∞) : ℕ → ℝ≥0∞ × ℝ≥0∞
  | 0 => (1, 0)
  | k + 1 => (c * (e * (bb e r c k).1) + 2 * (r * (bb e r c k).2),
      e * (bb e r c k).1 + r * (bb e r c k).2)

section Fin

variable [Finite B] {p : ℝ}

lemma law_EE_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (N : ℕ) (x : Gam B) (k : ℕ) :
    ∀ (v : Gam B) (X Y : Finset (Gam B)), fc v = fc x → (∀ v ∈ X, fc v = fc x) →
      (∀ v ∈ Y, fc v = fc x) → Disjoint X Y →
      law (Gr B) (EE p N k none v X Y) ≤ eps (Nat.card B) ^ X.card *
        (eps (Nat.card B) + rw' B p N) ^ Y.card *
          (bb (eps (Nat.card B)) (eps (Nat.card B) + rw' B p N) (7 * Nat.card B : ℕ) k).1 ∧
      ∀ d, law (Gr B) (EE p N k (some d) v X Y) ≤ eps (Nat.card B) ^ X.card *
        (eps (Nat.card B) + rw' B p N) ^ Y.card *
          (bb (eps (Nat.card B)) (eps (Nat.card B) + rw' B p N) (7 * Nat.card B : ℕ) k).2 := by
  classical
  set e := eps (Nat.card B)
  set r := e + rw' B p N
  induction k with
  | zero =>
    intro v X Y _ hX hY hXY
    refine ⟨?_, fun d ↦ ?_⟩
    · change law (Gr B) (BW p N X Y) ≤ _ * 1
      rw [mul_one]; exact law_BW_le hM h0 h1 N x X Y hX hY hXY
    · change law (Gr B) ∅ ≤ _
      rw [measure_empty]; exact zero_le
  | succ k ih =>
    intro v X Y hv hX hY hXY
    have hs : ∀ s ∈ SA B, fc (v * s) = fc x := fun s hs ↦ by
      refine (fc_eq_of_SA ?_).symm.trans hv
      rwa [inv_mul_cancel_left]
    have i1 : ∀ s ∈ SA B, law (Gr B) (⋃ (_ : v * s ∉ X ∪ Y),
        EE p N k none (v * s) (insert (v * s) X) Y) ≤
          e ^ X.card * r ^ Y.card * (e * (bb e r (7 * Nat.card B : ℕ) k).1) := by
      intro s hsS
      by_cases hn : v * s ∉ X ∪ Y
      · rw [iUnion_true' hn]
        have hn' := hn
        rw [Finset.mem_union, not_or] at hn'
        refine ((ih (v * s) (insert (v * s) X) Y (hs s hsS) ?_ hY ?_).1).trans (le_of_eq ?_)
        · intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          exacts [hs s hsS, hX w hw]
        · exact Finset.disjoint_insert_left.2 ⟨hn'.2, hXY⟩
        · rw [Finset.card_insert_of_notMem hn'.1, pow_succ]; ring
      · rw [iUnion_false' hn, measure_empty]; exact zero_le
    have i2 : ∀ d, law (Gr B) (⋃ (_ : v * zz B d ∉ X ∪ Y),
        EE p N k (some d) (v * zz B d) X (insert (v * zz B d) Y)) ≤
          e ^ X.card * r ^ Y.card * (r * (bb e r (7 * Nat.card B : ℕ) k).2) := by
      intro d
      by_cases hn : v * zz B d ∉ X ∪ Y
      · rw [iUnion_true' hn]
        have hn' := hn
        rw [Finset.mem_union, not_or] at hn'
        refine ((ih (v * zz B d) X (insert (v * zz B d) Y) (hs _ (zz_mem_SA d)) hX ?_ ?_).2 d).trans
          (le_of_eq ?_)
        · intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          exacts [hs _ (zz_mem_SA d), hY w hw]
        · exact Finset.disjoint_insert_right.2 ⟨hn'.1, hXY⟩
        · rw [Finset.card_insert_of_notMem hn'.2, pow_succ]; ring
      · rw [iUnion_false' hn, measure_empty]; exact zero_le
    refine ⟨?_, fun d ↦ ?_⟩
    · refine (measure_union_le _ _).trans ?_
      rw [bb, mul_add]
      refine add_le_add ?_ ?_
      · have : ⋃ s ∈ SA B, ⋃ (_ : v * s ∉ X ∪ Y), EE p N k none (v * s) (insert (v * s) X) Y =
            ⋃ s ∈ SA_finite.toFinset, ⋃ (_ : v * s ∉ X ∪ Y),
              EE p N k none (v * s) (insert (v * s) X) Y := by simp only [Finite.mem_toFinset]
        rw [this]
        refine (measure_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ _ fun s hs ↦ i1 s (SA_finite.mem_toFinset.1 hs)).trans ?_
        rw [nsmul_eq_mul, mul_left_comm]
        refine mul_le_mul_right ?_ _
        refine mul_le_mul_left ?_ _
        rw [← ncard_eq_toFinset_card _ SA_finite]
        exact_mod_cast (Nat.le_succ _).trans SA_ncard_le
      · refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype, Fintype.sum_bool, two_mul, mul_add]
        exact add_le_add (i2 _) (i2 _)
    · refine (measure_union_le _ _).trans ?_
      rw [bb, mul_add]
      exact add_le_add (i1 _ (zz_mem_SA d)) (i2 d)

end Fin

/-- The solution of the recursion. -/
lemma bb_le {M : ℕ} (hM : 200 ≤ M) {r : ℝ≥0∞} (hr : r ≤ ENNReal.ofReal (61 / 100)) (k : ℕ) :
    (bb (eps M) r (7 * M : ℕ) k).1 ≤ ENNReal.ofReal ((4 / 5) ^ k) ∧
      (bb (eps M) r (7 * M : ℕ) k).2 ≤ ENNReal.ofReal (6 * epsR M * (4 / 5) ^ k) ∧
      (bb (eps M) r (7 * M : ℕ) (k + 1)).1 ≤ ENNReal.ofReal (1 / 4 * (4 / 5) ^ (k + 1)) := by
  have e0 := epsR_nonneg M
  have e1 := epsR_le hM
  have e2 := epsR_pow_small hM (k := 1) (by norm_num)
  rw [pow_one] at e2
  norm_num at e1 e2
  have step : ∀ k, (bb (eps M) r (7 * M : ℕ) k).1 ≤ ENNReal.ofReal ((4 / 5) ^ k) →
      (bb (eps M) r (7 * M : ℕ) k).2 ≤ ENNReal.ofReal (6 * epsR M * (4 / 5) ^ k) →
      (bb (eps M) r (7 * M : ℕ) (k + 1)).1 ≤ ENNReal.ofReal (1 / 4 * (4 / 5) ^ (k + 1)) := by
    intro k h1 h2
    have hp : (0 : ℝ) < (4 / 5) ^ k := by positivity
    rw [bb]
    refine (add_le_add (mul_le_mul_right (mul_le_mul_right h1 _) _) (mul_le_mul_right
      (mul_le_mul' hr h2) _)).trans ?_
    rw [eps, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul e0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_succ]; push_cast
    have : (7 * (M * epsR M) + 2 * (61 / 100 * (6 * epsR M))) * (4 / 5 : ℝ) ^ k ≤
        1 / 5 * (4 / 5) ^ k := mul_le_mul_of_nonneg_right (by linarith) hp.le
    linarith
  induction k with
  | zero =>
    have a1 : (bb (eps M) r (7 * M : ℕ) 0).1 ≤ ENNReal.ofReal ((4 / 5) ^ 0) := by
      rw [bb, pow_zero, ENNReal.ofReal_one]
    have a2 : (bb (eps M) r (7 * M : ℕ) 0).2 ≤ ENNReal.ofReal (6 * epsR M * (4 / 5) ^ 0) := by
      rw [bb]; exact zero_le
    exact ⟨a1, a2, step 0 a1 a2⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have a1 : (bb (eps M) r (7 * M : ℕ) (k + 1)).1 ≤ ENNReal.ofReal ((4 / 5) ^ (k + 1)) := by
      refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (0 : ℝ) < (4 / 5) ^ (k + 1) := by positivity
      linarith
    have a2 : (bb (eps M) r (7 * M : ℕ) (k + 1)).2 ≤
        ENNReal.ofReal (6 * epsR M * (4 / 5) ^ (k + 1)) := by
      rw [bb]
      refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul' hr h2)).trans ?_
      rw [eps, ← ENNReal.ofReal_mul e0, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_succ]
      have : 0 ≤ epsR M * (4 / 5) ^ k := by positivity
      linarith
    exact ⟨a1, a2, step _ a1 a2⟩

section Fin

variable [Finite B] {p : ℝ}

lemma law_CrN_succ_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {N : ℕ}
    (h : chi B p N ≤ 4 * eps (Nat.card B)) : chi B p (N + 1) ≤ 4 * eps (Nat.card B) := by
  classical
  have e0 := epsR_nonneg (Nat.card B)
  have e1 := epsR_le hM
  norm_num at e1
  set e := eps (Nat.card B)
  have hr : e + rw' B p N ≤ ENNReal.ofReal (61 / 100) := by
    refine (add_le_add_right (add_le_add (qq_le_half h0) (add_le_add_right h _)) _).trans ?_
    change eps _ + (_ + (eps _ + 4 * eps _)) ≤ _
    rw [eps, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add e0 (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add e0 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let v : ℕ → Gam B := fun n ↦ mv 1 (gm ^ (-((n : ℤ) + 1)))
  have hsub : ∀ᵐ ω ∂law (Gr B), ω ∈ CrN p (N + 1) (1 : Gam B) →
      ω ∈ ⋃ n : ℕ, ⋃ j : ℕ, EE p N (n + 1 + j + 1) none (v n) {v n} ∅ := by
    filter_upwards [ae_Un hM h0 h1] with ω hU hω
    obtain ⟨n, m, hn, hm, hr, b1, b2⟩ := CrN_succ hU hω
    obtain ⟨n, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    obtain ⟨q, hq⟩ := hr.exists_isPath
    obtain ⟨j, hj, hj'⟩ := KG_coord q
    rw [mv_right, mv_right, mul_assoc, mul_right_inj, ← zpow_add] at hj'
    have hj' := gm_zpow_injective hj'
    have hlen : n + 2 ≤ q.length := by
      have := le_abs_self j
      have hj' : m = -((n : ℤ) + 1) + j := hj'
      omega
    refine mem_iUnion₂.2 ⟨n, q.length - (n + 2), ?_⟩
    have e2 : n + 1 + (q.length - (n + 2)) + 1 = q.length := by omega
    rw [e2]
    refine (mem_EE q hq b2 {v n} ∅ ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ fun u _ hu ↦ ?_).1 b1
      (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.1 hu]; exact b1
    · exact (Finset.notMem_empty u hu).elim
    · exact ⟨fun h ↦ hu (Finset.mem_singleton.1 h), Finset.notMem_empty u⟩
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
  have hterm : ∀ n j, law (Gr B) (EE p N (n + 1 + j + 1) none (v n) {v n} ∅) ≤
      e * ENNReal.ofReal (1 / 4 * (4 / 5) ^ (n + 1 + j + 1)) := by
    intro n j
    have hf : fc (v n) = fc (1 : Gam B) := by
      have := fc_mv_zpow (1 : Gam B) 1 (-((n : ℤ) + 1))
      rwa [one_mul, mv_one] at this
    have := (law_EE_le hM h0 h1 N 1 (n + 1 + j + 1) (v n) {v n} ∅ hf (fun u hu ↦ by
      rw [Finset.mem_singleton.1 hu]; exact hf) (fun u hu ↦ (Finset.notMem_empty u hu).elim)
      (Finset.disjoint_empty_right _)).1
    rw [Finset.card_singleton, Finset.card_empty, pow_one, pow_zero, mul_one] at this
    exact this.trans (mul_le_mul_right (bb_le hM hr (n + 1 + j)).2.2 _)
  have hgeo : ∑' n : ℕ, ENNReal.ofReal ((4 / 5 : ℝ) ^ n) = 5 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc ∑' n, law (Gr B) (⋃ j : ℕ, EE p N (n + 1 + j + 1) none (v n) {v n} ∅)
      ≤ ∑' n : ℕ, ∑' j : ℕ, e * (ENNReal.ofReal (4 / 25) * ENNReal.ofReal ((4 / 5) ^ n) *
          ENNReal.ofReal ((4 / 5) ^ j)) := by
        refine ENNReal.tsum_le_tsum fun n ↦ (measure_iUnion_le _).trans ?_
        refine ENNReal.tsum_le_tsum fun j ↦ (hterm n j).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ = e * (ENNReal.ofReal (4 / 25) * 5 * 5) := by
        simp_rw [ENNReal.tsum_mul_left, hgeo, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hgeo]
    _ = 4 * e := by
        rw [mul_comm]; congr 1
        rw [← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 4]
        norm_num

lemma measurableSet_Cr (p : ℝ) (x : Gam B) : MeasurableSet (Cr p x) := by
  rw [Cr_eq]; exact .iUnion fun N ↦ measurableSet_CrN p N x

omit [Finite B] in
lemma Cr_dependsOn (p : ℝ) (x : Gam B) : DependsOn (· ∈ Cr p x) (eIn (Bu x)) := by
  intro ω ω' h
  refine propext ?_
  simp only [Cr_eq, mem_iUnion]
  exact exists_congr fun N ↦ (CrN_dependsOn p N x h).to_iff

/-- **Lemma 8.** The probability of `Cr x` is at most `4 ε`. -/
theorem law_Cr_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) :
    law (Gr B) (Cr p x) ≤ 4 * eps (Nat.card B) := by
  have hN : ∀ N, chi B p N ≤ 4 * eps (Nat.card B) := by
    intro N
    induction N with
    | zero => rw [chi, CrN_zero, measure_empty]; exact zero_le
    | succ N ih => exact law_CrN_succ_le hM h0 h1 ih
  have hmono : Monotone fun N ↦ CrN p N x := fun N N' h ω ⟨n, m, hn, hm, ⟨k, hk, hw⟩, hj⟩ ↦
    ⟨n, m, hn, hm, ⟨k, hk.trans h, hw⟩, hj⟩
  rw [Cr_eq, hmono.measure_iUnion]
  exact iSup_le fun N ↦ (law_CrN p N x).le.trans (hN N)

end Fin

end MinimalSpanningForests
