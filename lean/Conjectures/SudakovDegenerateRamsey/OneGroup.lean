import Conjectures.SudakovDegenerateRamsey.Host
import Conjectures.SudakovDegenerateRamsey.Layers
import Mathlib.Data.Finset.Sort

/-!
# One group of layers

All layers are prepared inside one dense set, each for the denser colour. This gives the bound (A)
with integer parameters. The numerical conditions are collected in `ParamsA`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype W]

/-- A clean family of large sets contains every degenerate graph. -/
lemma CleanFamily.embeds {G : SimpleGraph V} {c : Bool} {U : Finset V} {H : SimpleGraph W} {d h : ℕ}
    (hH : DegenerateLE H d) (hdh : d + 1 ≤ 2 ^ h) {A : Fin (d + 1) → Finset V}
    (hA : CleanFamily G c U ((1 / 2) ^ (h + 8)) A) (hU : U.Nonempty)
    (hsize : ∀ i, 4 * Fintype.card W + 4 ≤ #(A i)) :
    ∃ φ : W → V, Function.Injective φ ∧ ∀ v w, H.Adj v w → (hue G c).Adj (φ v) (φ w) := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_rank hH
  obtain ⟨col, hcol⟩ := exists_proper hH
  set n := Fintype.card W
  have hUpos : (0 : ℝ) < #U := by exact_mod_cast card_pos.mpr hU
  let P : Plan (hue G c) H :=
    { C := ∅, φ₀ := fun _ => hU.choose, E := univ, pos := ρ, ρ := ρ, r := fun _ => 0, J := 0
      Bh := fun _ => ∅, Uh := fun _ => ∅, Sh := fun _ => ∅, T := fun _ => U
      Q := fun v => A (col v), g := fun _ _ => 0, a := fun _ => 0, γ := fun _ => 2 * (n + 1) * #U
      τE := fun v => #(A (col v)) / 2, p := 1, ε := 1, t := 0, d := d, q := n }
  have hP : P.Good := by
    refine
      { CE := disjoint_empty_left _
        φ₀_inj := by simp [P]
        φ₀_adj := fun v hv => absurd hv (notMem_empty v)
        pos_inj := fun a _ b _ h => h1 h
        pos_lt := fun v _ => h2 v
        ρ_inj := h1
        ρ_lt := h2
        ρ_deg := h3
        r_lt := fun v _ h => absurd (mem_univ v) h
        r_deg := fun v => card_le_univ _
        Bh_sub := fun j hj => absurd hj (Nat.not_lt_zero j)
        BU := fun j hj => absurd hj (Nat.not_lt_zero j)
        Bh_Uh := fun i j _ hj => absurd hj (Nat.not_lt_zero j)
        dense := fun j hj => absurd hj (Nat.not_lt_zero j)
        Sh_big := fun j hj => absurd hj (Nat.not_lt_zero j)
        φ₀_U := fun v hv => absurd hv (notMem_empty v)
        φ₀_Q := fun v hv => absurd hv (notMem_empty v)
        Q_U := fun v _ j hj => absurd hj (Nat.not_lt_zero j)
        Q_T := fun v _ u _ => hA.sub _
        U_T := fun v _ h => absurd (mem_univ v) h
        T_ne := fun v _ => hU
        g_nonneg := fun _ _ => le_rfl
        g_dep := fun _ _ _ _ _ => rfl
        γ_pos := fun _ => by simp only [P]; positivity
        start := fun v _ => ?_
        finishE := fun v _ φ _ hφ _ => ?_
        small := fun v _ h => absurd (mem_univ v) h
        p_pos := by simp [P]
        p_le := by simp [P]
        t_nonneg := by simp [P]
        ε_pos := by simp [P]
        τE_nonneg := fun _ => by simp only [P]; positivity
        room := fun j hj => absurd hj (Nat.not_lt_zero j)
        budgetE := fun u _ => ?_
        budget := fun u _ h => absurd (mem_univ u) h }
    · have : P.f v = fun _ => 0 := by simp [Plan.f, P]
      rw [this, score, pavg_const (fun _ => hU)]
    · have hmem : ∀ x ∈ (P.far v).image φ, ∃ j, j ≠ col v ∧ x ∈ A j := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        have h4 := hφ w hw (notMem_empty w)
        have h5 : P.pool w = A (col w) := by simp [Plan.pool, P]
        rw [h5] at h4
        have h6 : H.Adj v w := by
          rw [Plan.far_E (mem_univ v)] at hw; exact (mem_filter.mp hw).2.1
        exact ⟨col w, (hcol v w h6).symm, h4⟩
      have h4 := hA.com_ge (col v) _ hmem
      have h5 : #((P.far v).image φ) ≤ d := by
        refine card_image_le.trans ((card_le_card fun w hw => ?_).trans (h3 v))
        rw [Plan.far_E (mem_univ v)] at hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        refine ⟨hw.1, ?_⟩
        have h6 := hw.2
        have h7 : ∀ x, P.rk x = Fintype.card W + ρ x := by
          intro x; simp [Plan.rk, Plan.stage, Plan.sub, P]
        rw [h7, h7] at h6; omega
      have h6 : (#((P.far v).image φ) : ℝ) * (1 / 2) ^ (h + 8) ≤ 1 / 2 := by
        have h7 : (#((P.far v).image φ) : ℝ) ≤ 2 ^ h := by exact_mod_cast (by omega)
        calc _ ≤ (2 : ℝ) ^ h * (1 / 2) ^ (h + 8) := by gcongr
          _ = ((1 / 2) ^ h * 2 ^ h) * (1 / 2) ^ 8 := by rw [pow_add]; ring
          _ ≤ _ := by rw [half_mul_two]; norm_num
      change (#(A (col v)) : ℝ) / 2 ≤ #(com (hue G c) ((P.far v).image φ) (A (col v)))
      have h7 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ #(A (col v)) by positivity)
      linarith
    · have h4 : (#{w ∈ P.E | P.pos w < P.pos u} : ℝ) ≤ n := by
        exact_mod_cast card_le_univ _
      have h5 : ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u ≤ 1 / 2 := by
        have h6 : ∀ v, (#(P.T v) : ℝ) / P.γ u = 1 / (2 * (n + 1)) := by
          intro v; simp only [P]; field_simp
        simp only [h6]
        rw [sum_const, nsmul_eq_mul]
        have h7 : (#({v | v ∉ P.C ∧ u ∈ P.far v} : Finset W) : ℝ) ≤ n := by
          exact_mod_cast card_le_univ _
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h6 : (4 * n + 4 : ℝ) ≤ #(A (col u)) := by exact_mod_cast hsize (col u)
      change _ < (#(A (col u)) : ℝ) / 2
      linarith
  exact hP.embeds

/-- The numerical conditions for one group. The layers have degree at most `2^(2t)`, there are `J`
of them for each colour, `b` vertices are sampled per layer, `2^G` is the factor by which a score
may grow and `2^(-Y)` bounds the proportion of bad tuples. -/
structure ParamsA (d h n ℓ t J b G Y : ℕ) : Prop where
  hd : 1 ≤ d
  hdh : d + 1 ≤ 2 ^ h
  hn : 1 ≤ n
  hℓ : n ≤ 2 ^ ℓ
  ht1 : 1 ≤ t
  ht : 32 * d ≤ 2 ^ t
  hTd : (15 * h + 1) * d ≤ 2 * t
  hJ : ℓ + 2 ≤ J * t
  hb : 1 ≤ b
  hcost : 2 * J * (b + 2) ≤ 2 * t
  hG : ℓ + 6 * t + 2 ≤ G
  hY : 4 * d * G + 1 ≤ Y
  hbY : Y + b + h + 4 ≤ 2 * t * b

lemma cutLoss_le {T h : ℕ} (hT : 1 ≤ T) : cutLoss T h ≤ 22 * T * h := by
  unfold cutLoss; nlinarith [Nat.zero_le h, Nat.mul_le_mul_left h hT]

/-- The bound (A) with integer parameters. -/
theorem ramsey_le_oneGroup {H : SimpleGraph W} {d h ℓ t J b G Y : ℕ} (hH : DegenerateLE H d)
    (hp : ParamsA d h (Fintype.card W) ℓ t J b G Y) :
    ramsey H ≤ Fintype.card W * 2 ^ (200 * t * h) := by
  obtain ⟨hd, hdh, hn, hℓ, ht1, ht, hTd, hJ, hb, hcost, hG, hY, hbY⟩ := hp
  set n := Fintype.card W
  have hh : 1 ≤ h := by
    by_contra h0
    have : h = 0 := by omega
    subst this; simp at hdh; omega
  have hth : t ≤ t * h := by nlinarith
  have hth1 : 1 ≤ t * h := ht1.trans hth
  have hcut : cutLoss (2 * t) h ≤ 44 * (t * h) := by
    have := cutLoss_le (T := 2 * t) (h := h) (by omega); linarith [this]
  refine ramsey_le fun G₀ => ?_
  have hNcard : #(univ : Finset (Fin (n * 2 ^ (200 * t * h)))) = n * 2 ^ (200 * t * h) := by simp
  have hNr : (#(univ : Finset (Fin (n * 2 ^ (200 * t * h)))) : ℝ) = n * 2 ^ (200 * (t * h)) := by
    rw [hNcard]; push_cast; rw [mul_assoc]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases dichotomy G₀ (T := 2 * t) (q := d + 1) hh hdh univ (by
    rw [hNcard]
    calc 2 ^ cutLoss (2 * t) h ≤ 2 ^ (200 * t * h) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_assoc]; omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hn) with ⟨S, -, hS, hdense⟩ | ⟨c, A, hA, hAc⟩
  swap
  · refine ⟨c, hA.embeds hH hdh ⟨⟨0, by positivity⟩, mem_univ _⟩ fun i => ?_⟩
    have h1 := hAc i
    rw [hNr] at h1
    have h2 : (n : ℝ) * 2 ^ 3 * 2 ^ (cutLoss (2 * t) h + 1) ≤
        #(A i) * 2 ^ (cutLoss (2 * t) h + 1) := by
      calc _ = (n : ℝ) * 2 ^ (3 + (cutLoss (2 * t) h + 1)) := by rw [pow_add]; ring
        _ ≤ n * 2 ^ (200 * (t * h)) := by gcongr <;> first | omega | norm_num
        _ ≤ _ := by rw [mul_comm (#(A i) : ℝ)]; exact h1
    have h3 := le_of_mul_le_mul_right h2 (by positivity)
    have h4 : n * 2 ^ 3 ≤ #(A i) := by exact_mod_cast h3
    change 4 * n + 4 ≤ _
    omega
  -- the dense case
  set M : ℝ := ((#S : ℕ) : ℝ)
  have hM : (n : ℝ) * 2 ^ (100 * (t * h)) ≤ M := by
    rw [hNr] at hS
    have h2 : (n : ℝ) * 2 ^ (100 * (t * h)) * 2 ^ cutLoss (2 * t) h ≤
        M * 2 ^ cutLoss (2 * t) h := by
      calc _ = (n : ℝ) * 2 ^ (100 * (t * h) + cutLoss (2 * t) h) := by rw [pow_add]; ring
        _ ≤ n * 2 ^ (200 * (t * h)) := by gcongr <;> first | omega | norm_num
        _ ≤ _ := by rw [mul_comm M]; exact hS
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hMbig : ∀ a ≤ 100 * (t * h), (n : ℝ) ≤ (1 / 2) ^ a * M := fun a ha => by
    refine le_half_mul (le_trans ?_ hM)
    gcongr; norm_num
  have hMpos : 0 < M := by
    have := hMbig 0 (by omega); simp at this; linarith
  set tc : ℝ := (1 / 2) ^ (2 * t)
  set η : ℝ := (1 / 2) ^ Y
  set l : ℝ := (1 / 2) ^ (b + 2)
  have hlg : tc ≤ l ^ (2 * J) := by
    simp only [l, tc]; rw [← pow_mul]; exact half_le (by nlinarith)
  have hnum : (((4 * d : ℕ) : ℝ) + 1) * tc ^ b < η * ((1 / 2) ^ b / 2) := by
    have h1 : ((4 * d : ℕ) : ℝ) + 1 ≤ 2 ^ (h + 2) := by
      have : 4 * d + 1 ≤ 2 ^ (h + 2) := by rw [pow_add]; omega
      exact_mod_cast this
    have h2 : tc ^ b ≤ (1 / 2) ^ (h + 2 + (Y + b + 2)) := by
      simp only [tc]; rw [← pow_mul]; exact half_le (by omega)
    calc _ ≤ (2 : ℝ) ^ (h + 2) * (1 / 2) ^ (h + 2 + (Y + b + 2)) := by gcongr
      _ = ((1 / 2) ^ (h + 2) * 2 ^ (h + 2)) * ((1 / 2) ^ Y * (1 / 2) ^ b * (1 / 2) ^ 2) := by
          rw [pow_add, pow_add, pow_add]; ring
      _ < _ := by
          rw [half_mul_two]
          have : 0 < η * (1 / 2 : ℝ) ^ b := by positivity
          simp only [η] at this ⊢; norm_num; linarith
  obtain ⟨B, U, F, -, -, hBU, hnest⟩ := chain (S := S) (m₀ := 2) (l := l)
    (P := fun B U => ∃ c, Few (hue G₀ c) B U (4 * d) tc η M) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (by
      intro Y' hY' h2
      obtain ⟨B, U, g1, g2, g3, g4, g5, g6⟩ := step_one G₀ (Y := Y') (M := M) (t := tc) (η := η)
        (D := 4 * d) hb (by exact_mod_cast h2) (by simp only [M]; exact_mod_cast card_le_card hY')
        (by positivity) (by positivity) hnum
      refine ⟨B, U, g1, g2, g3, le_trans ?_ g4, le_trans (le_of_eq ?_) g5, g6⟩
      · have : l ≤ 1 / 4 := by
          have := half_le (show 2 ≤ b + 2 by omega); simp only [l]; norm_num at this ⊢; exact this
        have h3 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ #Y' by positivity)
        linarith
      · simp only [l]; rw [pow_add]; ring) (2 * J) (by
      have h1 := hMbig (2 * t + 1) (by omega)
      rw [pow_succ] at h1
      have h2 := mul_le_mul_of_nonneg_right hlg hMpos.le
      simp only [tc] at h2
      nlinarith)
  choose! col hcol using fun i (hi : i < 2 * J) => (hBU i hi).2.2.2.2.1
  -- a colour that was used in `J` layers
  obtain ⟨c, hc⟩ : ∃ c, J ≤ #{i ∈ range (2 * J) | col i = c} := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon true
    have h2 := hcon false
    have h3 := card_filter_add_card_filter_not (s := range (2 * J)) (fun i => col i = true)
    simp only [Bool.not_eq_true] at h3
    rw [card_range] at h3; omega
  obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq hc
  let idx : ℕ → ℕ := fun j => if hj : j < J then I.orderEmbOfFin hIc ⟨j, hj⟩ else 0
  have hidx : ∀ j < J, idx j < 2 * J ∧ col (idx j) = c := by
    intro j hj
    have h1 : idx j ∈ I := by simp only [idx, hj, dite_true]; exact orderEmbOfFin_mem _ _ _
    have h2 := mem_filter.mp (hI h1)
    exact ⟨mem_range.mp h2.1, h2.2⟩
  have hidx_lt : ∀ i j, i < j → j < J → idx i < idx j := by
    intro i j hij hj
    simp only [idx, hj, hij.trans hj, dite_true]
    exact (I.orderEmbOfFin hIc).strictMono hij
  -- the target
  obtain ⟨r, r1, r2, -, r4⟩ := exists_layers hH hd (t := t) (K := ℓ + 3) (Δ := n)
    (fun v => card_le_univ _) ht (by
      calc 8 * n ≤ 2 ^ 3 * 2 ^ ℓ := by omega
        _ = 2 ^ (ℓ + 3) := by rw [pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hrJ : ∀ v, r v < J := by
    intro v
    by_contra hv
    have h1 := r4 J
    have h2 : 1 ≤ #({v | J ≤ r v} : Finset W) := card_pos.mpr ⟨v, by simpa using hv⟩
    have h3 : 2 ^ (ℓ + 2) ≤ 2 ^ (J * t) := Nat.pow_le_pow_right (by norm_num) hJ
    have h4 : 2 ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_add]; ring
    have h5 := Nat.mul_le_mul h3 h2
    change _ ≤ 2 * n at h1
    have h6 : 0 < 2 ^ ℓ := by positivity
    omega
  obtain ⟨ρ, p1, p2, p3⟩ := exists_rank hH
  refine ⟨c, ?_⟩
  have hSne : S.Nonempty := card_pos.mp (by
    have h : (0 : ℝ) < #S := hMpos
    exact_mod_cast h)
  let P : Plan (hue G₀ c) H :=
    { C := ∅, φ₀ := fun _ => hSne.choose, E := ∅, pos := ρ, ρ := ρ, r := r, J := J
      Bh := fun j => B (idx j), Uh := fun j => U (idx j), Sh := fun _ => S, T := fun _ => S
      Q := fun _ => ∅, g := fun _ _ => 0, a := fun _ => η, γ := fun _ => 2 ^ G
      τE := fun _ => 0, p := (1 / 2) ^ (15 * h), ε := (1 / 2) ^ (10 * (2 * t)), t := tc, d := d
      q := 2 ^ (2 * t) }
  have hbd : ∀ j < J, (1 / 2 : ℝ) ^ (6 * t) * M ≤ (P.p / 2) ^ P.d * (P.t * #(P.Bh j)) := by
    intro j hj
    have h1 := (hBU _ (hidx j hj).1).2.2.2.1
    have h2 : tc * M ≤ #(B (idx j)) := (mul_le_mul_of_nonneg_right hlg hMpos.le).trans h1
    have h3 : tc ≤ (P.p / 2) ^ P.d := by
      have : P.p / 2 = (1 / 2) ^ (15 * h + 1) := by simp only [P]; rw [pow_succ]; ring
      rw [this, ← pow_mul]; exact half_le hTd
    change _ ≤ (P.p / 2) ^ P.d * (tc * #(B (idx j)))
    calc _ = tc * (tc * (tc * M)) := by
          simp only [tc]; rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
      _ ≤ _ := by gcongr
  have hεM : (1 / 2 : ℝ) ^ (10 * (2 * t)) * M ≤ (1 / 2) ^ (8 * t + 4) * M :=
    mul_le_mul_of_nonneg_right (half_le (by omega)) hMpos.le
  have hfar : ∀ v, #(P.far v) < 4 * d := by
    intro v
    refine lt_of_le_of_lt (card_le_card fun w hw => ?_) (r2 v)
    rw [Plan.far_ord (notMem_empty v)] at hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [Plan.stage_ord (notMem_empty _) (notMem_empty _),
      Plan.stage_ord (notMem_empty _) (notMem_empty _)] at hw
    have := hrJ v; have := hrJ w
    exact ⟨hw.1, by have h1 := hw.2; simp only [P] at h1; omega⟩
  have hP : P.Good := by
    refine
      { CE := disjoint_empty_left _
        φ₀_inj := by simp [P]
        φ₀_adj := fun v hv => absurd hv (notMem_empty v)
        pos_inj := fun a ha => absurd ha (notMem_empty a)
        pos_lt := fun v _ => p2 v
        ρ_inj := p1
        ρ_lt := p2
        ρ_deg := p3
        r_lt := fun v _ _ => hrJ v
        r_deg := r1
        Bh_sub := fun j hj => (hBU _ (hidx j hj).1).1
        BU := fun j hj => (hBU _ (hidx j hj).1).2.2.1
        Bh_Uh := fun i j hij hj => hnest _ _ (hidx_lt i j hij hj) (hidx j hj).1
        dense := fun j _ => hdense c
        Sh_big := fun j _ => hn'.trans (hMbig _ (by omega))
        φ₀_U := fun v hv => absurd hv (notMem_empty v)
        φ₀_Q := fun v hv => absurd hv (notMem_empty v)
        Q_U := fun v hv => absurd hv (notMem_empty v)
        Q_T := fun v hv => absurd hv (notMem_empty v)
        U_T := fun v _ _ => (hBU _ (hidx _ (hrJ v)).1).2.1
        T_ne := fun v _ => hSne
        g_nonneg := fun _ _ => le_rfl
        g_dep := fun _ _ _ _ _ => rfl
        γ_pos := fun _ => by simp only [P]; positivity
        start := fun v _ => ?_
        finishE := fun v hv => absurd hv (notMem_empty v)
        small := fun v _ _ => ?_
        p_pos := by simp only [P]; positivity
        p_le := pow_le_one₀ (by norm_num) (by norm_num)
        t_nonneg := by simp only [P]; positivity
        ε_pos := by simp only [P]; positivity
        τE_nonneg := fun _ => le_rfl
        room := fun j hj => le_trans ?_ (hbd j hj)
        budgetE := fun u hu => absurd hu (notMem_empty u)
        budget := fun u _ _ => lt_of_lt_of_le ?_ (hbd _ (hrJ u)) }
    · rw [show P.C = ∅ from rfl, score_empty]
      have h1 := (hBU _ (hidx _ (hrJ v)).1).2.2.2.2.1
      have h2 := hcol _ (hidx _ (hrJ v)).1
      rw [(hidx _ (hrJ v)).2] at h2
      have h3 := mean_bad h2 hSne (P.far v) (hfar v).le
      have h4 : P.f v = P.bad v := by simp [Plan.f, P]
      rw [h4]; exact h3
    · simp only [show P.C = ∅ from rfl, sdiff_empty]
      change η * ∏ u ∈ P.far v, (2 : ℝ) ^ G < 1
      rw [prod_const, ← pow_mul]
      have h1 : G * #(P.far v) + 1 ≤ Y := by
        have := Nat.mul_le_mul_left G (hfar v).le; nlinarith
      calc _ ≤ (1 / 2 : ℝ) ^ (G * #(P.far v) + 1) * 2 ^ (G * #(P.far v)) := by
            gcongr; exact half_le h1
        _ = ((1 / 2 : ℝ) ^ (G * #(P.far v)) * 2 ^ (G * #(P.far v))) * (1 / 2) := by
            rw [pow_succ]; ring
        _ < 1 := by rw [half_mul_two]; norm_num
    · change 4 * ((1 / 2 : ℝ) ^ (10 * (2 * t)) * M) ≤ _
      have : (1 / 2 : ℝ) ^ (8 * t + 4) * M ≤ (1 / 2) ^ (6 * t + 2) * M :=
        mul_le_mul_of_nonneg_right (half_le (by omega)) hMpos.le
      rw [pow_add (1 / 2 : ℝ) (6 * t) 2] at this
      linarith
    · have e1 : (#{w | P.r u ≤ P.r w} : ℝ) ≤ (1 / 2) ^ (6 * t + 2) * M :=
        le_trans (by exact_mod_cast card_le_univ _) (hMbig _ (by omega))
      have e2 : ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u ≤
          (1 / 2) ^ (6 * t + 2) * M := by
        change ∑ v with v ∉ P.C ∧ u ∈ P.far v, M / (2 : ℝ) ^ G ≤ _
        rw [sum_const, nsmul_eq_mul]
        have h1 : (#({v | v ∉ P.C ∧ u ∈ P.far v} : Finset W) : ℝ) ≤ 2 ^ ℓ := by
          exact_mod_cast (card_le_univ _).trans hℓ
        calc _ ≤ (2 : ℝ) ^ ℓ * (M / 2 ^ G) := by gcongr
          _ = (1 / 2) ^ G * 2 ^ ℓ * M := by rw [one_div, inv_pow]; field_simp
          _ ≤ (1 / 2) ^ (ℓ + (6 * t + 2)) * 2 ^ ℓ * M := by
              have : (1 / 2 : ℝ) ^ G ≤ (1 / 2) ^ (ℓ + (6 * t + 2)) := half_le (by omega)
              gcongr
          _ = ((1 / 2) ^ ℓ * 2 ^ ℓ) * ((1 / 2) ^ (6 * t + 2) * M) := by rw [pow_add]; ring
          _ = _ := by rw [half_mul_two, one_mul]
      have e3 : (P.q : ℝ) * (4 * (P.ε * #(P.Sh (P.r u)))) ≤ (1 / 2) ^ (6 * t + 2) * M := by
        change ((2 ^ (2 * t) : ℕ) : ℝ) * (4 * ((1 / 2 : ℝ) ^ (10 * (2 * t)) * M)) ≤ _
        push_cast
        calc _ ≤ (2 : ℝ) ^ (2 * t) * (4 * ((1 / 2) ^ (8 * t + 4) * M)) :=
            mul_le_mul_of_nonneg_left (by linarith [hεM]) (by positivity)
          _ = ((1 / 2) ^ (2 * t) * 2 ^ (2 * t)) * ((1 / 2) ^ (6 * t + 2) * M) := by
              rw [show 8 * t + 4 = 2 * t + (6 * t + 2) + 2 by ring, pow_add _ _ 2, pow_add]; ring
          _ = _ := by rw [half_mul_two, one_mul]
      have e4 : (0 : ℝ) < (1 / 2) ^ (6 * t) * M := by positivity
      rw [pow_add (1 / 2 : ℝ) (6 * t) 2] at e1 e2 e3
      linarith
  exact hP.embeds

end

end SudakovDegenerateRamsey
