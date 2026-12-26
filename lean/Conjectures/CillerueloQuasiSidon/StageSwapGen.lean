import Conjectures.CillerueloQuasiSidon.StageSwap
import Mathlib.Tactic

/-!
# Exchanging the positions `1` and `3` of a stage with at least four positions

`Stage.swapG` is `Stage.swapPlane` for a stage with `T ≥ 4` lower positions: the positions `1` and `3`
are exchanged and the further positions `k ≥ 4` stay where they are. `swapG_eq_swapPlane` says that
for `T = 4` it is `swapPlane`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

lemma swap13_lt {T k : ℕ} (hT : 4 ≤ T) (hk : k < T) : Equiv.swap (1 : ℕ) 3 k < T := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

lemma swap13_ge {k : ℕ} (hk : 4 ≤ k) : Equiv.swap (1 : ℕ) 3 k = k :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

lemma swap13_of_ne {k : ℕ} (h1 : k ≠ 1) (h3 : k ≠ 3) : Equiv.swap (1 : ℕ) 3 k = k :=
  Equiv.swap_apply_of_ne_of_ne h1 h3

lemma prod_swap13 (T : ℕ) (hT : 4 ≤ T) (f : ℕ → ℝ) :
    ∏ k ∈ range T, f (Equiv.swap (1 : ℕ) 3 k) = ∏ k ∈ range T, f k := by
  refine Finset.prod_nbij' (Equiv.swap (1 : ℕ) 3) (Equiv.swap (1 : ℕ) 3) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk ⊢; exact swap13_lt hT hk
  · intro k hk; rw [mem_range] at hk ⊢; exact swap13_lt hT hk
  · intro k _; exact Equiv.swap_apply_self _ _ _
  · intro k _; exact Equiv.swap_apply_self _ _ _
  · intro k _; rfl

lemma prod_swap13_nat (T : ℕ) (hT : 4 ≤ T) (f : ℕ → ℕ) :
    ∏ k ∈ range T, f (Equiv.swap (1 : ℕ) 3 k) = ∏ k ∈ range T, f k := by
  refine Finset.prod_nbij' (Equiv.swap (1 : ℕ) 3) (Equiv.swap (1 : ℕ) 3) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk ⊢; exact swap13_lt hT hk
  · intro k hk; rw [mem_range] at hk ⊢; exact swap13_lt hT hk
  · intro k _; exact Equiv.swap_apply_self _ _ _
  · intro k _; exact Equiv.swap_apply_self _ _ _
  · intro k _; rfl

/-- **Exchanging the positions `1` and `3`** of a stage with at least four positions. -/
def swapG (s : Stage) (hT : 4 ≤ s.T) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS ≠ 3) :
    Stage :=
  let σ : ℕ → ℕ := Equiv.swap 1 3
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ1 : σ 1 = 3 := Equiv.swap_apply_left _ _
  have hσ3 : σ 3 = 1 := Equiv.swap_apply_right _ _
  have hAS := s.hAS
  have hLS := s.hLS
  have hσS : σ s.jS = s.jS := swap13_of_ne (by have := s.hAS; omega) hS
  have hother : ∀ k < s.T, k ≠ s.jL → k ≠ 3 → k ≠ s.jS → k = 1 ∨ (k ≠ 1 ∧ k ≠ 3) := by omega
  { s with
    jA := 3
    rad := fun k => s.rad (σ k)
    b := fun k => s.b (σ k)
    dg := fun k => s.dg (σ k)
    hjA := by omega
    hLA := by omega
    hAS := by omega
    hU := by
      rw [s.hU]
      exact (prod_swap13_nat s.T hT s.rad).symm
    hlab := fun i hi => by
      show 2 * s.labDig i < s.rad (σ s.jL)
      rw [show σ s.jL = s.jL by rw [hL, hσ0]]
      exact s.hlab i hi
    hsec := fun i hi => by
      show 2 * s.secDig i < s.rad (σ s.jS)
      rw [hσS]
      exact s.hsec i hi
    hradA := by
      show s.rad (σ 3) = 4 * s.P ^ 2
      have := s.hradA
      rw [hA] at this
      rwa [hσ3]
    hb := fun k => s.hb _
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · show s.b (σ s.jL) = 1
        rw [show σ s.jL = s.jL by rw [hL, hσ0]]
        exact s.hb_spec.1
      · show s.b (σ 3) = 1
        have := s.hb_spec.2.1
        rw [hA] at this
        rwa [hσ3]
      · show s.b (σ s.jS) = 1
        rw [hσS]
        exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c hc => by
      rcases hother k hk h1 h2 h3 with rfl | h4
      · simp only [hσ1] at hc ⊢
        exact s.hdg 3 (by omega) (by omega) (by omega) (by omega) i hi c hc
      · have e : σ k = k := swap13_of_ne h4.1 h4.2
        simp only [e] at hc ⊢
        exact s.hdg k hk (by omega) (by omega) (by omega) i hi c hc
    hdg_inj := fun k hk h1 h2 h3 i hi c hc c' hc' h => by
      rcases hother k hk h1 h2 h3 with rfl | h4
      · simp only [hσ1] at hc hc' h
        exact s.hdg_inj 3 (by omega) (by omega) (by omega) (by omega) i hi c hc c' hc' h
      · have e : σ k = k := swap13_of_ne h4.1 h4.2
        simp only [e] at hc hc' h
        exact s.hdg_inj k hk (by omega) (by omega) (by omega) i hi c hc c' hc' h
    hincompat := fun i hi => by
      refine le_trans (le_of_eq ?_) (s.hincompat i hi)
      refine congrArg (fun q : ℕ → Prop => (Nat.card {j : ℕ // j < s.n ∧ q j} : ℝ)) ?_
      funext j
      refine congrArg Not (propext ⟨fun h k hk h1 h2 h3 => ?_, fun h k hk h1 h2 h3 => ?_⟩)
      · by_cases hk3 : k = 3
        · subst hk3
          have := h 1 (by omega) (by omega) (by omega) (by omega)
          simp only [hσ1] at this
          exact this
        · have e : σ k = k := swap13_of_ne (by omega) hk3
          have := h k hk (by omega) (by omega) (by omega)
          simp only [e] at this
          exact this
      · rcases hother k hk h1 h2 h3 with rfl | h4
        · simp only [hσ1]
          exact h 3 (by omega) (by omega) (by omega) (by omega)
        · have e : σ k = k := swap13_of_ne h4.1 h4.2
          simp only [e]
          exact h k hk (by omega) (by omega) (by omega)
    hvol_ge := by
      rw [prod_swap13 s.T hT fun k => (s.b k : ℝ)]
      exact s.hvol_ge
    hvol_le := by
      rw [prod_swap13 s.T hT fun k => (s.b k : ℝ)]
      exact s.hvol_le }

/-- `swapG` is `swapPlane` for four positions. -/
theorem swapG_eq_swapPlane (s : Stage) (hT : s.T = 4) (hL : s.jL = 0) (hA : s.jA = 1)
    (hS : s.jS = 2) : s.swapPlane hT hL hA hS = s.swapG (by omega) hL hA (by omega) := rfl

lemma pack_congr {M M' u u' : ℕ → ℕ} {t : ℕ} (hM : ∀ k < t, M k = M' k)
    (hu : ∀ k < t, u k = u' k) : pack M u t = pack M' u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pack]
    rw [ih (fun k hk => hM k (by omega)) (fun k hk => hu k (by omega)), hu t (by omega)]
    congr 2
    exact Finset.prod_congr rfl fun j hj => hM j (by have := mem_range.1 hj; omega)

lemma pack_split (M u : ℕ → ℕ) (a t : ℕ) :
    pack M u (a + t) = pack M u a + (∏ j ∈ range a, M j) *
      pack (fun j => M (a + j)) (fun j => u (a + j)) t := by
  induction t with
  | zero => simp [pack]
  | succ t ih =>
    rw [← add_assoc, pack, ih, pack, Finset.prod_range_add]
    ring

section

variable (s : Stage) (hT : 4 ≤ s.T) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS ≠ 3)

/-- The permutation of the choices that goes with `swapG`. -/
def swapFinG : Equiv.Perm (Fin s.T) := Equiv.swap ⟨1, by omega⟩ ⟨3, by omega⟩

lemma swapFinG_val (k : Fin s.T) : (s.swapFinG hT k).val = Equiv.swap 1 3 k.val :=
  (Fin.val_injective.swap_apply _ _ _).symm

lemma swapFinG_swapFinG (k : Fin s.T) : s.swapFinG hT (s.swapFinG hT k) = k :=
  Equiv.swap_apply_self _ _ _

/-- The mark of `s` corresponding to a mark of `s.swapG`. -/
def unswapG (m : (s.swapG hT hL hA hS).Mk) : s.Mk :=
  (m.1, m.2.1, m.2.2.1, m.2.2.2.1, fun k => m.2.2.2.2 (s.swapFinG hT k))

lemma unswapG_injective : Function.Injective (s.unswapG hT hL hA hS) := by
  intro a b h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  have e3 := congrArg Prod.fst e2
  have e4 := congrArg Prod.snd e2
  have e5 := congrArg Prod.fst e4
  have e6 := congrArg Prod.snd e4
  have e7 := congrArg Prod.fst e6
  have e8 := congrArg Prod.snd e6
  have hch : ∀ k : Fin s.T, a.2.2.2.2 k = b.2.2.2.2 k := by
    intro k
    have : a.2.2.2.2 (s.swapFinG hT (s.swapFinG hT k)) =
        b.2.2.2.2 (s.swapFinG hT (s.swapFinG hT k)) := congrFun e8 (s.swapFinG hT k)
    rw [s.swapFinG_swapFinG hT k] at this
    exact this
  exact Prod.ext e1 (Prod.ext e3 (Prod.ext e5 (Prod.ext e7 (funext hch))))

lemma mem_marks_unswapG {a : ℕ} (m : (s.swapG hT hL hA hS).Mk) :
    m ∈ (s.swapG hT hL hA hS).marks a ↔ s.unswapG hT hL hA hS m ∈ s.marks a := by
  have hb : ∀ k : Fin s.T, (s.swapG hT hL hA hS).b k.val = s.b (s.swapFinG hT k).val := by
    intro k
    rw [swapFinG_val]
    rfl
  have key : (∀ k : Fin s.T, m.2.2.2.2 k < (s.swapG hT hL hA hS).b k.val) ↔
      ∀ k : Fin s.T, m.2.2.2.2 (s.swapFinG hT k) < s.b k.val := by
    constructor
    · intro h k
      have := h (s.swapFinG hT k)
      rwa [hb, swapFinG_swapFinG] at this
    · intro h k
      have := h (s.swapFinG hT k)
      rw [swapFinG_swapFinG] at this
      rwa [hb]
  rw [mem_marks, mem_marks]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl key))))

lemma valid_unswapG {m : (s.swapG hT hL hA hS).Mk}
    (hm : (s.swapG hT hL hA hS).Valid m) : s.Valid (s.unswapG hT hL hA hS m) := by
  obtain ⟨a, ha, h⟩ := hm
  exact ⟨a, ha, (s.mem_marks_unswapG hT hL hA hS m).1 h⟩

/-- The digits of the exchanged stage are those of `s` with the positions `1` and `3` exchanged. -/
lemma digit_swapG (m : (s.swapG hT hL hA hS).Mk) {k : ℕ} (hk : k < s.T) :
    (s.swapG hT hL hA hS).digit m k =
      s.digit (s.unswapG hT hL hA hS m) (Equiv.swap 1 3 k) := by
  have hσ0 : Equiv.swap (1 : ℕ) 3 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ1 : Equiv.swap (1 : ℕ) 3 1 = 3 := Equiv.swap_apply_left _ _
  have hσ3 : Equiv.swap (1 : ℕ) 3 3 = 1 := Equiv.swap_apply_right _ _
  have hAS := s.hAS
  have hLS := s.hLS
  have hσS : Equiv.swap (1 : ℕ) 3 s.jS = s.jS := swap13_of_ne (by omega) hS
  have huL : (s.swapG hT hL hA hS).jL = 0 := hL
  have huA : (s.swapG hT hL hA hS).jA = 3 := rfl
  have huS : (s.swapG hT hL hA hS).jS = s.jS := rfl
  have huT : (s.swapG hT hL hA hS).T = s.T := rfl
  by_cases e0 : k = 0
  · subst e0
    have e1 := (s.swapG hT hL hA hS).digit_jL m
    have e2 := s.digit_jL (s.unswapG hT hL hA hS m)
    rw [huL] at e1
    rw [hL] at e2
    rw [hσ0, e1, e2]
    rfl
  by_cases e1' : k = 1
  · subst e1'
    have h1 : (1 : ℕ) < (s.swapG hT hL hA hS).T := by omega
    have h3 : (3 : ℕ) < s.T := by omega
    rw [hσ1, (s.swapG hT hL hA hS).digit_other m h1 (by omega) (by omega) (by omega),
      s.digit_other _ h3 (by omega) (by omega) (by omega)]
    have e : s.swapFinG hT ⟨3, h3⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
    show s.dg (Equiv.swap 1 3 1) m.1.1 (m.2.2.2.2 ⟨1, h1⟩) =
      s.dg 3 m.1.1 (m.2.2.2.2 (s.swapFinG hT ⟨3, h3⟩))
    rw [hσ1, e]
    rfl
  by_cases e3 : k = 3
  · subst e3
    have e1 := (s.swapG hT hL hA hS).digit_jA m
    have e2 := s.digit_jA (s.unswapG hT hL hA hS m)
    rw [huA] at e1
    rw [hA] at e2
    rw [hσ3, e1, e2]
    rfl
  by_cases eS : k = s.jS
  · subst eS
    have e1 := (s.swapG hT hL hA hS).digit_jS m
    have e2 := s.digit_jS (s.unswapG hT hL hA hS m)
    rw [huS] at e1
    rw [hσS, e1, e2]
    rfl
  · have e : Equiv.swap (1 : ℕ) 3 k = k := swap13_of_ne e1' e3
    rw [e, (s.swapG hT hL hA hS).digit_other m hk (by omega) (by omega) (by omega),
      s.digit_other _ hk (by omega) (by omega) (by omega)]
    have e' : s.swapFinG hT ⟨k, hk⟩ = ⟨k, hk⟩ := Fin.ext (by rw [swapFinG_val]; exact e)
    show s.dg (Equiv.swap 1 3 k) m.1.1 (m.2.2.2.2 ⟨k, hk⟩) =
      s.dg k m.1.1 (m.2.2.2.2 (s.swapFinG hT ⟨k, hk⟩))
    rw [e, e']
    rfl

end

lemma U_split (w : Stage) (hT : 4 ≤ w.T) :
    w.U₂ = (∏ j ∈ range 4, w.rad j) * ∏ j ∈ range (w.T - 4), w.rad (4 + j) := by
  have := Finset.prod_range_add w.rad 4 (w.T - 4)
  rw [show 4 + (w.T - 4) = w.T by omega] at this
  rw [w.hU]
  exact this

lemma lower_split (w : Stage) (hT : 4 ≤ w.T) (m : w.Mk) :
    w.lower m = pack w.rad (w.digit m) 4 + (∏ j ∈ range 4, w.rad j) *
      pack (fun j => w.rad (4 + j)) (fun j => w.digit m (4 + j)) (w.T - 4) := by
  have := pack_split w.rad (w.digit m) 4 (w.T - 4)
  rw [show 4 + (w.T - 4) = w.T by omega] at this
  exact this

lemma val_split (w : Stage) (hT : 4 ≤ w.T) (m : w.Mk) :
    w.val m = (∏ j ∈ range 4, w.rad j) *
      ((∏ j ∈ range (w.T - 4), w.rad (4 + j)) *
          (w.Aq * m.2.1 + w.step m.1.1 * m.2.2.1 + w.shift m.1.1 m.2.1) +
        pack (fun j => w.rad (4 + j)) (fun j => w.digit m (4 + j)) (w.T - 4)) +
      pack w.rad (w.digit m) 4 := by
  have e1 := w.U_split hT
  have e2 := w.lower_split hT m
  have e3 : w.val m = w.U₂ * (w.Aq * m.2.1 + w.step m.1.1 * m.2.2.1 + w.shift m.1.1 m.2.1) +
      w.lower m := rfl
  rw [e3, e2, e1]
  ring

lemma two_mul_pack4_lt (w : Stage) (hT : 4 ≤ w.T) {m : w.Mk} (hm : w.Valid m) :
    2 * pack w.rad (w.digit m) 4 < ∏ j ∈ range 4, w.rad j := by
  rw [two_mul, pack_add]
  apply pack_lt
  intro k hk
  have := w.digit_double_lt hm k (by omega)
  omega

/-- **Injectivity on the retained pairs is unchanged by exchanging the positions `1` and `3`**, for
stages with at least four positions whose first four radices agree (the further positions of the two
stages may differ, as at an insertion). -/
theorem crs_inj_swapG (s t : Stage) (hTs : 4 ≤ s.T) (hL : s.jL = 0) (hA : s.jA = 1)
    (hS : s.jS ≠ 3) (hTt : 4 ≤ t.T) (hL' : t.jL = 0) (hA' : t.jA = 1) (hS' : t.jS ≠ 3)
    (hrad : ∀ k < 4, t.rad k = s.rad k)
    (h : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Crs s t μ ν → Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν')
    (μ μ' : (s.swapG hTs hL hA hS).Mk) (ν ν' : (t.swapG hTt hL' hA' hS').Mk)
    (hc : Crs (s.swapG hTs hL hA hS) (t.swapG hTt hL' hA' hS') μ ν)
    (hc' : Crs (s.swapG hTs hL hA hS) (t.swapG hTt hL' hA' hS') μ' ν')
    (hsum : (s.swapG hTs hL hA hS).val μ + (t.swapG hTt hL' hA' hS').val ν =
      (s.swapG hTs hL hA hS).val μ' + (t.swapG hTt hL' hA' hS').val ν') :
    μ = μ' ∧ ν = ν' := by
  revert μ μ' ν ν' hc hc' hsum
  set u := s.swapG hTs hL hA hS with hu
  set v := t.swapG hTt hL' hA' hS' with hv
  have huT : 4 ≤ u.T := hTs
  have hvT : 4 ≤ v.T := hTt
  have hru : ∀ k, u.rad k = s.rad (Equiv.swap 1 3 k) := fun k => rfl
  have hrv : ∀ k, v.rad k = t.rad (Equiv.swap 1 3 k) := fun k => rfl
  have hσ4 : ∀ k < 4, Equiv.swap (1 : ℕ) 3 k < 4 := by
    intro k hk
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hrvu : ∀ k < 4, v.rad k = u.rad k := by
    intro k hk
    rw [hrv, hru]
    exact hrad _ (hσ4 k hk)
  have hRu : ∏ j ∈ range 4, u.rad j = ∏ j ∈ range 4, s.rad j := by
    simp_rw [hru]
    exact prod_swap13_nat 4 le_rfl s.rad
  have hRv : ∏ j ∈ range 4, v.rad j = ∏ j ∈ range 4, s.rad j := by
    rw [Finset.prod_congr rfl (fun j hj => hrvu j (mem_range.1 hj))]
    exact hRu
  have hRt : ∏ j ∈ range 4, t.rad j = ∏ j ∈ range 4, s.rad j :=
    Finset.prod_congr rfl fun j hj => hrad j (mem_range.1 hj)
  have hCu : ∏ j ∈ range (u.T - 4), u.rad (4 + j) = ∏ j ∈ range (s.T - 4), s.rad (4 + j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hru]
    congr 1
    exact swap13_ge (by omega)
  have hCv : ∏ j ∈ range (v.T - 4), v.rad (4 + j) = ∏ j ∈ range (t.T - 4), t.rad (4 + j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hrv]
    congr 1
    exact swap13_ge (by omega)
  -- the high digits
  have hHu : ∀ m : u.Mk, pack (fun j => u.rad (4 + j)) (fun j => u.digit m (4 + j)) (u.T - 4) =
      pack (fun j => s.rad (4 + j)) (fun j => s.digit (s.unswapG hTs hL hA hS m) (4 + j))
        (s.T - 4) := by
    intro m
    apply pack_congr
    · intro j _
      rw [hru]
      congr 1
      exact swap13_ge (by omega)
    · intro j hj
      have hj' : 4 + j < s.T := by
        have : j < s.T - 4 := hj
        omega
      rw [s.digit_swapG hTs hL hA hS m hj', swap13_ge (by omega)]
  have hHv : ∀ m : v.Mk, pack (fun j => v.rad (4 + j)) (fun j => v.digit m (4 + j)) (v.T - 4) =
      pack (fun j => t.rad (4 + j)) (fun j => t.digit (t.unswapG hTt hL' hA' hS' m) (4 + j))
        (t.T - 4) := by
    intro m
    apply pack_congr
    · intro j _
      rw [hrv]
      congr 1
      exact swap13_ge (by omega)
    · intro j hj
      have hj' : 4 + j < t.T := by
        have : j < t.T - 4 := hj
        omega
      rw [t.digit_swapG hTt hL' hA' hS' m hj', swap13_ge (by omega)]
  have back : ∀ (μ : u.Mk) (ν : v.Mk), Crs u v μ ν →
      Crs s t (s.unswapG hTs hL hA hS μ) (t.unswapG hTt hL' hA' hS' ν) := by
    rintro μ ν ⟨⟨a, h1, h2, h3⟩, h4⟩
    exact ⟨⟨a, h1, h2, (s.mem_marks_unswapG hTs hL hA hS μ).1 h3⟩,
      t.valid_unswapG hTt hL' hA' hS' h4⟩
  intro μ μ' ν ν' hc hc' hsum
  have hv1 := (crs_valid hc).1
  have hv2 := (crs_valid hc).2
  have hv1' := (crs_valid hc').1
  have hv2' := (crs_valid hc').2
  -- the digit sums of the first four positions
  have hlt : ∀ (μ : u.Mk) (ν : v.Mk), u.Valid μ → v.Valid ν →
      pack u.rad (u.digit μ) 4 + pack v.rad (v.digit ν) 4 < ∏ j ∈ range 4, s.rad j := by
    intro μ ν hμ hν
    have q1 := u.two_mul_pack4_lt huT hμ
    have q2 := v.two_mul_pack4_lt hvT hν
    rw [hRu] at q1
    rw [hRv] at q2
    omega
  rw [u.val_split huT μ, u.val_split huT μ', v.val_split hvT ν, v.val_split hvT ν', hRu, hRv,
    hCu, hCv, hHu, hHu, hHv, hHv] at hsum
  have hsplit := split_sum (U₂ := ∏ j ∈ range 4, s.rad j)
    (q := (∏ j ∈ range (s.T - 4), s.rad (4 + j)) *
          (u.Aq * μ.2.1 + u.step μ.1.1 * μ.2.2.1 + u.shift μ.1.1 μ.2.1) +
        pack (fun j => s.rad (4 + j)) (fun j => s.digit (s.unswapG hTs hL hA hS μ) (4 + j))
          (s.T - 4) +
        ((∏ j ∈ range (t.T - 4), t.rad (4 + j)) *
          (v.Aq * ν.2.1 + v.step ν.1.1 * ν.2.2.1 + v.shift ν.1.1 ν.2.1) +
        pack (fun j => t.rad (4 + j)) (fun j => t.digit (t.unswapG hTt hL' hA' hS' ν) (4 + j))
          (t.T - 4)))
    (q' := (∏ j ∈ range (s.T - 4), s.rad (4 + j)) *
          (u.Aq * μ'.2.1 + u.step μ'.1.1 * μ'.2.2.1 + u.shift μ'.1.1 μ'.2.1) +
        pack (fun j => s.rad (4 + j)) (fun j => s.digit (s.unswapG hTs hL hA hS μ') (4 + j))
          (s.T - 4) +
        ((∏ j ∈ range (t.T - 4), t.rad (4 + j)) *
          (v.Aq * ν'.2.1 + v.step ν'.1.1 * ν'.2.2.1 + v.shift ν'.1.1 ν'.2.1) +
        pack (fun j => t.rad (4 + j)) (fun j => t.digit (t.unswapG hTt hL' hA' hS' ν') (4 + j))
          (t.T - 4)))
    (hlt μ ν hv1 hv2) (hlt μ' ν' hv1' hv2') (by linear_combination hsum)
  obtain ⟨hup, hlow⟩ := hsplit
  have hdig : ∀ k < 4, u.digit μ k + v.digit ν k = u.digit μ' k + v.digit ν' k := by
    have sm : ∀ (μ : u.Mk) (ν : v.Mk), u.Valid μ → v.Valid ν →
        ∀ k < 4, u.digit μ k + v.digit ν k < u.rad k := by
      intro μ ν hμ hν k hk
      have h1 := u.digit_double_lt hμ k (by omega)
      have h2 := v.digit_double_lt hν k (by omega)
      rw [hrvu k hk] at h2
      omega
    refine pack_add_digits u.rad _ _ _ _ 4 (sm μ ν hv1 hv2) (sm μ' ν' hv1' hv2') ?_
    have e : ∀ (μ : u.Mk) (ν : v.Mk),
        pack u.rad (u.digit μ) 4 + pack u.rad (v.digit ν) 4 =
          pack u.rad (u.digit μ) 4 + pack v.rad (v.digit ν) 4 := by
      intro μ ν
      rw [pack_congr (M := u.rad) (M' := v.rad) (u := v.digit ν) (u' := v.digit ν)
        (fun k hk => (hrvu k hk).symm) (fun k _ => rfl)]
    rw [e, e, hlow]
  have hdig' : ∀ k < 4,
      s.digit (s.unswapG hTs hL hA hS μ) k + t.digit (t.unswapG hTt hL' hA' hS' ν) k =
        s.digit (s.unswapG hTs hL hA hS μ') k + t.digit (t.unswapG hTt hL' hA' hS' ν') k := by
    intro k hk
    have := hdig _ (hσ4 k hk)
    have hk4 := hσ4 k hk
    rwa [s.digit_swapG hTs hL hA hS μ (by omega), s.digit_swapG hTs hL hA hS μ' (by omega),
      t.digit_swapG hTt hL' hA' hS' ν (by omega), t.digit_swapG hTt hL' hA' hS' ν' (by omega),
      Equiv.swap_apply_self] at this
  have hlow' : ∀ (a : s.Mk) (b : t.Mk),
      pack s.rad (s.digit a) 4 + pack t.rad (t.digit b) 4 =
        pack s.rad (fun k => s.digit a k + t.digit b k) 4 := by
    intro a b
    rw [pack_congr (M := t.rad) (M' := s.rad) (u := t.digit b) (u' := t.digit b)
      (fun k hk => hrad k hk) (fun k _ => rfl), pack_add]
  have el : pack s.rad (s.digit (s.unswapG hTs hL hA hS μ)) 4 +
        pack t.rad (t.digit (t.unswapG hTt hL' hA' hS' ν)) 4 =
      pack s.rad (s.digit (s.unswapG hTs hL hA hS μ')) 4 +
        pack t.rad (t.digit (t.unswapG hTt hL' hA' hS' ν')) 4 := by
    rw [hlow', hlow']
    have : ∀ j ≤ 4, pack s.rad (fun k => s.digit (s.unswapG hTs hL hA hS μ) k +
          t.digit (t.unswapG hTt hL' hA' hS' ν) k) j =
        pack s.rad (fun k => s.digit (s.unswapG hTs hL hA hS μ') k +
          t.digit (t.unswapG hTt hL' hA' hS' ν') k) j := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        simp only [pack]
        rw [ih (by omega), hdig' j (by omega)]
    exact this 4 le_rfl
  have hsum' : s.val (s.unswapG hTs hL hA hS μ) + t.val (t.unswapG hTt hL' hA' hS' ν) =
      s.val (s.unswapG hTs hL hA hS μ') + t.val (t.unswapG hTt hL' hA' hS' ν') := by
    rw [s.val_split hTs, s.val_split hTs, t.val_split hTt, t.val_split hTt, hRt]
    have hup' : (∏ j ∈ range (s.T - 4), s.rad (4 + j)) *
          (s.Aq * μ.2.1 + s.step μ.1.1 * μ.2.2.1 + s.shift μ.1.1 μ.2.1) +
        pack (fun j => s.rad (4 + j)) (fun j => s.digit (s.unswapG hTs hL hA hS μ) (4 + j))
          (s.T - 4) +
        ((∏ j ∈ range (t.T - 4), t.rad (4 + j)) *
          (t.Aq * ν.2.1 + t.step ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) +
        pack (fun j => t.rad (4 + j)) (fun j => t.digit (t.unswapG hTt hL' hA' hS' ν) (4 + j))
          (t.T - 4)) =
        (∏ j ∈ range (s.T - 4), s.rad (4 + j)) *
          (s.Aq * μ'.2.1 + s.step μ'.1.1 * μ'.2.2.1 + s.shift μ'.1.1 μ'.2.1) +
        pack (fun j => s.rad (4 + j)) (fun j => s.digit (s.unswapG hTs hL hA hS μ') (4 + j))
          (s.T - 4) +
        ((∏ j ∈ range (t.T - 4), t.rad (4 + j)) *
          (t.Aq * ν'.2.1 + t.step ν'.1.1 * ν'.2.2.1 + t.shift ν'.1.1 ν'.2.1) +
        pack (fun j => t.rad (4 + j)) (fun j => t.digit (t.unswapG hTt hL' hA' hS' ν') (4 + j))
          (t.T - 4)) := hup
    simp only [unswapG] at hup' el ⊢
    linear_combination (∏ j ∈ range 4, s.rad j) * hup' + el
  obtain ⟨r1, r2⟩ := h _ _ _ _ (back μ ν hc) (back μ' ν' hc') hsum'
  exact ⟨s.unswapG_injective hTs hL hA hS r1, t.unswapG_injective hTt hL' hA' hS' r2⟩

end Stage

end CillerueloQuasiSidon
