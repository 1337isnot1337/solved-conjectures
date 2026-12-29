import Conjectures.CantorMahlerKoksma.StageTwo
import Conjectures.CantorMahlerKoksma.StageLow
import Conjectures.CantorMahlerKoksma.Laurent
import Conjectures.CantorMahlerKoksma.Prefix

/-!
# The digit gadget of one degree

For each degree `k` a periodic background with digits in `A` and finitely many corrections turn a
rational start into a very good approximation of an algebraic number of degree `k`.
-/

namespace CantorMahlerKoksma

open Finset

noncomputable section

/-- The digits at the start of a stage with scale `x`: arbitrary up to `t`, raised by `c` at `t`, and
equal to the background afterwards. -/
structure Start (b c L ρ : ℕ) (u : ℝ) (bg : ℕ → ℕ) (x t : ℕ) (D : ℕ → ℕ) : Prop where
  hx : x ≡ ρ [MOD L]
  dvd : L ∣ t
  pos : 0 < t
  near : |(t : ℝ) - u * x| ≤ L
  lt : ∀ i, D i < b
  top : D t = bg 0 + c
  after : ∀ i, t < i → D i = bg i

/-- The data of one degree `k` with start exponent `u`, height exponent `Λ`, separation exponent `s`
and approximation exponent `R`. -/
structure Gadget (b : ℕ) (A : Finset ℕ) (c k : ℕ) (u Λ s R : ℝ) where
  L : ℕ
  ρ : ℕ
  R' : ℝ
  bg : ℕ → ℕ
  dig : ℕ → ℕ → ℕ
  alpha : ℕ → ℕ → (ℕ → ℕ) → ℝ
  L_pos : 0 < L
  R'_lt : R' < R
  bg_mem : ∀ i, bg i ∈ A
  bg_per : ∀ i, bg (i + L) = bg i
  bg_top : bg 0 + c ∈ A
  dig_mem : ∃ x0 : ℕ, ∀ x, x0 ≤ x → x ≡ ρ [MOD L] → (∀ i, dig x i ∈ A) ∧
    ∀ i, dig x i ≠ bg i → 3 / 4 * (x : ℝ) ≤ i ∧ (i : ℝ) ≤ R' * x
  close : ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x t D, x0 ≤ x → Start b c L ρ u bg x t D →
    |val b (fun i => ((if i ≤ t then D i else dig x i : ℕ) : ℝ)) - alpha x t D| ≤
      (b : ℝ) ^ (κ - R * x)
  split : ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x t D, x0 ≤ x → Start b c L ρ u bg x t D →
    ∃ Z D' N g, Split b k Λ s κ x (alpha x t D) (intMinpoly (alpha x t D)) Z D' N g
  low : ∀ m, 0 < m → m < k → ∀ E : ℝ, ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x t D, x0 ≤ x →
    Start b c L ρ u bg x t D → ∀ G : Polynomial ℤ, G.natDegree = m →
      Polynomial.aeval (alpha x t D) G ≠ 0 → (height G : ℝ) ≤ (b : ℝ) ^ (E * x) →
      (b : ℝ) ^ (-(3 * m ^ 2 + 6 * m : ℝ) * x - κ) ≤
        (height G : ℝ) ^ m * |Polynomial.aeval (alpha x t D) G|

theorem exists_mod_near {L : ℕ} (hL : 0 < L) (r : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ n : ℕ, n ≡ r [MOD L] ∧ |(n : ℝ) - w| ≤ L := by
  set m := ⌊w⌋₊ with hm
  have h1 : (m : ℝ) ≤ w := Nat.floor_le hw
  have h2 : w < m + 1 := Nat.lt_floor_add_one w
  refine ⟨m + (r + (L - 1) * m) % L, ?_, ?_⟩
  · have e : m + (r + (L - 1) * m) = r + L * m := by
      obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    calc m + (r + (L - 1) * m) % L ≡ m + (r + (L - 1) * m) [MOD L] :=
          Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      _ = r + L * m := e
      _ ≡ r [MOD L] := by simp [Nat.ModEq]
  · have h3 := Nat.mod_lt (r + (L - 1) * m) hL
    have h4 : (((r + (L - 1) * m) % L : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast h3
    have h5 : (0 : ℝ) ≤ (((r + (L - 1) * m) % L : ℕ) : ℝ) := by positivity
    rw [abs_le]; push_cast
    constructor <;> linarith

/-- The digits realizing a Laurent polynomial. -/
theorem digit_part {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {E : ℕ} (hE : 0 < E)
    {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) {φ : ℤ × ℤ × ℤ → ℝ} (hφ : IsLau b p r (-1) φ) (R : ℝ) :
    ∃ (L ρ : ℕ) (R' : ℝ) (bg : ℕ → ℕ) (Y Z : ℕ → ℕ) (dig : ℕ → ℕ → ℕ), 0 < L ∧ R' < R ∧
      (∀ i, bg i ∈ A) ∧ (∀ i, bg (i + L) = bg i) ∧ bg 0 + c ∈ A ∧
      (∀ x, E ∣ Y x ∧ Near p r L x (Y x) (Z x)) ∧
      ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x, x0 ≤ x → x ≡ ρ [MOD L] →
        (∀ i, dig x i ∈ A) ∧
        (∀ i, dig x i ≠ bg i → 3 / 4 * (x : ℝ) ≤ i ∧ (i : ℝ) ≤ R' * x) ∧
        |val b (fun i => (dig x i : ℝ) - bg i) - c * φ (x, Y x, Z x)| ≤ (b : ℝ) ^ (κ - R * x) := by
  have hb := h.two_le
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨T, C, h0, hT, htr⟩ := truncate hb (by norm_num) R hφ
  obtain ⟨L, bg, dg, x0, y0, z0, K, hL, hEL, hEy, bg1, bg2, bg3, hdg⟩ := exists_digits h hE T C h0
  choose Y hY1 hY2 using fun x : ℕ => exists_mod_near hL y0 (w := p * x) (by positivity)
  choose Z hZ1 hZ2 using fun x : ℕ => exists_mod_near hL z0 (w := r * x) (by positivity)
  have hnear : ∀ x, Near p r L x (Y x) (Z x) := fun x => ⟨hY2 x, hZ2 x⟩
  obtain ⟨R1, hR1, hR1T⟩ : ∃ R1 < R, ∀ e ∈ T, -rate p r e ≤ R1 := by
    clear htr hdg
    induction T using Finset.induction_on with
    | empty => exact ⟨R - 1, by linarith, by simp⟩
    | insert e T he ih =>
      obtain ⟨R1, h1, h2⟩ := ih (fun h => h0 (mem_insert_of_mem h))
        fun e' he' => hT e' (mem_insert_of_mem he')
      refine ⟨max R1 (-rate p r e), max_lt h1 (by linarith [(hT e (mem_insert_self _ _)).1]), ?_⟩
      intro e' he'
      rcases mem_insert.1 he' with rfl | h'
      · exact le_max_right _ _
      · exact (h2 e' h').trans (le_max_left _ _)
  set K1 : ℝ := ∑ e ∈ T, (|(e.2.1 : ℝ)| + |(e.2.2 : ℝ)|) * L with hK1
  have hK1T : ∀ e ∈ T, (|(e.2.1 : ℝ)| + |(e.2.2 : ℝ)|) * L ≤ K1 := fun e he =>
    single_le_sum (f := fun e : ℤ × ℤ × ℤ => (|(e.2.1 : ℝ)| + |(e.2.2 : ℝ)|) * L)
      (fun _ _ => by positivity) he
  obtain ⟨κ, k0, hκ⟩ := htr L
  obtain ⟨κ1, k1, hκ1⟩ := exists_rpow_ge hb1 (c : ℝ)
  obtain ⟨x1, hx1⟩ := slope_ge (ε := 1 / 4) (by norm_num) (K1 + K + 1)
  obtain ⟨x2, hx2⟩ := slope_ge (ε := (R - R1) / 2) (by linarith) K1
  refine ⟨L, x0, (R + R1) / 2, bg, Y, Z, fun x => dg (x, Y x, Z x), hL, by linarith, bg1, bg2, bg3,
    fun x => ⟨?_, hnear x⟩, κ + κ1, by positivity, max x1 x2, fun x hx hxm => ?_⟩
  · have := (hY1 x).of_dvd hEL
    exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 hEy)))
  have hL1 := hx1 x (by omega)
  have hL2 := hx2 x (by omega)
  have hxx : (0 : ℝ) ≤ x := by positivity
  have hdot : ∀ e ∈ T, 3 / 4 * (x : ℝ) + K + 1 ≤ -(dot e (x, Y x, Z x) : ℝ) ∧
      -(dot e (x, Y x, Z x) : ℝ) ≤ (R + R1) / 2 * x := by
    intro e he
    have a1 := abs_le.1 (dot_near (hnear x) e)
    have a2 := hK1T e he
    have a3 : rate p r e * x ≤ -1 * x := mul_le_mul_of_nonneg_right (hT e he).2 hxx
    have a4 : -rate p r e * x ≤ R1 * x := mul_le_mul_of_nonneg_right (hR1T e he) hxx
    constructor <;> linarith
  obtain ⟨d1, d2, d3⟩ := hdg x (Y x) (Z x) hxm (hY1 x) (hZ1 x) fun e he => by
    have := (hdot e he).1
    have : (K : ℝ) < ((-dot e (x, Y x, Z x) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨d1, fun i hi => ?_, ?_⟩
  · obtain ⟨e, he, i1, i2⟩ := d2 i hi
    have i1' : ((-dot e (x, Y x, Z x) - K : ℤ) : ℝ) ≤ ((i : ℤ) : ℝ) := by exact_mod_cast i1
    have i2' : ((i : ℤ) : ℝ) ≤ ((-dot e (x, Y x, Z x) : ℤ) : ℝ) := by exact_mod_cast i2
    push_cast at i1' i2'
    obtain ⟨a1, a2⟩ := hdot e he
    constructor <;> linarith
  · rw [d3, ← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm]
    calc _ ≤ (b : ℝ) ^ κ1 * (b : ℝ) ^ (κ - R * x) := by gcongr; exact hκ x _ _ (hnear x)
      _ = _ := by rw [← Real.rpow_add hb0]; congr 1; ring

/-- Replacing the background by the corrected digits changes the value by the value of the
corrections. -/
theorem val_replace {b c L ρ : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {u R' : ℝ}
    (hu : u ≤ 1 / 2) {bg : ℕ → ℕ} {dg : ℕ → ℕ} {x t : ℕ} {D : ℕ → ℕ}
    (hS : Start b c L ρ u bg x t D) (hxL : (L : ℝ) < 1 / 4 * x) (hdg : ∀ i, dg i ∈ A)
    (hsupp : ∀ i, dg i ≠ bg i → 3 / 4 * (x : ℝ) ≤ i ∧ (i : ℝ) ≤ R' * x) :
    val b (fun i => ((if i ≤ t then D i else dg i : ℕ) : ℝ)) =
      val b (fun i => (D i : ℝ)) + val b fun i => (dg i : ℝ) - bg i := by
  have hb := h.two_le
  have h1 : ∀ i, (if i ≤ t then D i else dg i) < b := fun i => by
    split_ifs
    exacts [hS.lt i, h.subset _ (hdg i)]
  rw [← sub_eq_iff_eq_add', ← val_sub hb (digit_abs h1) (digit_abs hS.lt)]
  congr 1
  funext i
  split_ifs with hi
  · have : dg i = bg i := by
      by_contra hne
      have h2 := (hsupp i hne).1
      have h3 := (abs_le.1 hS.near).2
      have h4 : (i : ℝ) ≤ t := by exact_mod_cast hi
      have h5 : u * x ≤ 1 / 2 * x := by gcongr
      linarith
    rw [this]; simp
  · rw [hS.after i (by omega)]

theorem period_facts {b L : ℕ} (hb : 2 ≤ b) (hL : 0 < L) :
    0 < b ^ L - 1 ∧ (b ^ L - 1).Coprime b := by
  have h1 : 2 ^ 1 ≤ b ^ L := (Nat.pow_le_pow_left hb 1).trans (Nat.pow_le_pow_right (by omega) hL)
  refine ⟨by omega, ?_⟩
  have h2 : (b ^ L - 1).Coprime (b ^ L) := by
    have h3 : b ^ L = (b ^ L - 1) + 1 := by omega
    conv => arg 2; rw [h3]
    simp
  exact Nat.Coprime.coprime_dvd_right (dvd_pow_self b hL.ne') h2

/-- Assembling a gadget of degree at least two from its algebraic numbers. -/
theorem build_gadget {b c k : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) (hk : 2 ≤ k)
    {u δ Λ s : ℝ} (hu : u ≤ 1 / 2) (hδ : 0 < δ) (R : ℝ) {E : ℕ} (hE : 0 < E)
    (al : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ)
    (hal : ∀ M x y z t P, al M x y z t P = startRat b M t P + c * f x y z)
    {φ : ℤ × ℤ × ℤ → ℝ} (hφ : IsLau b (δ / k) ((1 - 1 / k) * δ) (-1) φ)
    (hf : ∀ K : ℝ, ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x y z : ℕ, x0 ≤ x →
      Near (δ / k) ((1 - 1 / k) * δ) K x y z → |f x y z - φ (x, y, z)| ≤ (b : ℝ) ^ (κ - R * x))
    (hsplit : ∀ (L : ℝ) (M : ℕ), 0 < M → M.Coprime b → ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ,
      ∀ x y z t P : ℕ, x0 ≤ x → StageData b k M L u δ x y z t P → E ∣ y →
        ∃ Z D N g, Split b k Λ s κ x (al M x y z t P) (intMinpoly (al M x y z t P)) Z D N g)
    (hlow : ∀ (L : ℝ) (M : ℕ), 0 < M → ∀ m, 0 < m → m < k → ∀ E : ℝ, ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ,
      ∀ x y z t P : ℕ, x0 ≤ x → StageData b k M L u δ x y z t P →
        ∀ G : Polynomial ℤ, G.natDegree = m → Polynomial.aeval (al M x y z t P) G ≠ 0 →
        (height G : ℝ) ≤ (b : ℝ) ^ (E * x) →
        (b : ℝ) ^ (-(3 * m ^ 2 + 6 * m : ℝ) * x - κ) ≤
          (height G : ℝ) ^ m * |Polynomial.aeval (al M x y z t P) G|) :
    Nonempty (Gadget b A c k u Λ s R) := by
  have hb := h.two_le
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ (1 - 1 / (k : ℝ)) * δ := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact mul_nonneg (by linarith) hδ.le
  obtain ⟨L, ρ, R', bg, Y, Z, dig, hL, hR', bg1, bg2, bg3, hYZ, κ1, k1, x1, hd⟩ :=
    digit_part h hE (p := δ / k) (by positivity) hr hφ R
  obtain ⟨hM0, hMc⟩ := period_facts hb hL
  have hbg : ∀ i, bg i < b := fun i => h.subset _ (bg1 i)
  have hdata : ∀ x t D, Start b c L ρ u bg x t D →
      StageData b k (b ^ L - 1) L u δ x (Y x) (Z x) t (numer b L bg t D) := fun x t D hS => by
    obtain ⟨-, n2, n3⟩ := numer_spec hb h.coprime hL hbg bg2 hS.lt hS.pos hS.dvd hS.top hS.after
    exact ⟨(hYZ x).2.1, (hYZ x).2.2, hS.near, n2, n3⟩
  refine ⟨⟨L, ρ, R', bg, dig, fun x t D => al (b ^ L - 1) x (Y x) (Z x) t (numer b L bg t D), hL,
    hR', bg1, bg2, bg3, ⟨x1, fun x hx hm => ⟨(hd x hx hm).1, (hd x hx hm).2.1⟩⟩, ?_, ?_, ?_⟩⟩
  · obtain ⟨κ2, k2, x2, h2⟩ := hf L
    obtain ⟨κ3, k3, h3⟩ := exists_rpow_ge hb1 (1 + c : ℝ)
    obtain ⟨x3, hx3⟩ := slope_ge (ε := 1 / 4) (by norm_num) (L + 1)
    refine ⟨κ1 + κ2 + κ3, by positivity, max x1 (max x2 x3), fun x t D hx hS => ?_⟩
    obtain ⟨d1, d2, d3⟩ := hd x (by omega) hS.hx
    obtain ⟨n1, -, -⟩ := numer_spec hb h.coprime hL hbg bg2 hS.lt hS.pos hS.dvd hS.top hS.after
    have a1 := h2 x (Y x) (Z x) (by omega) (hYZ x).2
    have a2 := hx3 x (by omega)
    rw [val_replace h hu hS (by linarith) d1 d2, n1, hal, add_sub_add_left_eq_sub]
    calc _ ≤ |(val b fun i => (dig x i : ℝ) - bg i) - c * φ (x, Y x, Z x)| +
          |c * φ (x, Y x, Z x) - c * f x (Y x) (Z x)| := abs_sub_le _ _ _
      _ ≤ (b : ℝ) ^ (κ1 - R * x) + c * (b : ℝ) ^ (κ2 - R * x) := by
          rw [← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm (φ _)]
          gcongr
      _ ≤ (b : ℝ) ^ (κ1 + κ2 - R * x) + c * (b : ℝ) ^ (κ1 + κ2 - R * x) := by
          have m1 : (b : ℝ) ^ (κ1 - R * x) ≤ (b : ℝ) ^ (κ1 + κ2 - R * x) :=
            Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
          have m2 : (b : ℝ) ^ (κ2 - R * x) ≤ (b : ℝ) ^ (κ1 + κ2 - R * x) :=
            Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
          gcongr
      _ = (1 + c) * (b : ℝ) ^ (κ1 + κ2 - R * x) := by ring
      _ ≤ (b : ℝ) ^ κ3 * (b : ℝ) ^ (κ1 + κ2 - R * x) := by gcongr
      _ = _ := by rw [← Real.rpow_add hb0]; congr 1; ring
  · obtain ⟨κ, k0, x0, hx0⟩ := hsplit L _ hM0 hMc
    exact ⟨κ, k0, x0, fun x t D hx hS => hx0 x _ _ t _ hx (hdata x t D hS) (hYZ x).1⟩
  · intro m hm hmk E
    obtain ⟨κ, k0, x0, hx0⟩ := hlow L _ hM0 m hm hmk E
    exact ⟨κ, k0, x0, fun x t D hx hS => hx0 x _ _ t _ hx (hdata x t D hS)⟩

/-- The height exponent `A_k` of the text. -/
def stageA (u Δ : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then u else if k * Δ / (k - 1) < 1 then k else k * (1 + u)

/-- The separation exponent `s_k` of the text. -/
def stageS (u Δ : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then 0 else if k * Δ / (k - 1) < 1 then k * Δ / (k - 1)
    else (1 + u) * (k * Δ / (k - 1))

/-- **The gadgets exist in every degree.** -/
theorem exists_gadget {b c k : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) (hk : 1 ≤ k)
    {u Δ : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) (h0 : 2 ≤ k → 0 ≤ k * Δ / (k - 1))
    (h1 : 2 ≤ k → k * Δ / (k - 1) < 2 / (1 + u)) (R : ℝ) :
    Nonempty (Gadget b A c k u (stageA u Δ k) (stageS u Δ k) R) := by
  have hb := h.two_le
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · obtain ⟨a1, ha1, a0, ha0, e⟩ := h.one_mem
    have e' : a0 + c = a1 := by zify; linarith
    obtain ⟨hM0, hMc⟩ := period_facts hb (L := 1) one_pos
    obtain ⟨κ, k0, hκ⟩ := split_deg_one hb hM0 (1 : ℕ) u
    refine ⟨⟨1, 0, R - 1, fun _ => a0, fun _ _ => a0, fun _ _ D => val b fun i => (D i : ℝ),
      one_pos, by linarith, fun _ => ha0, fun _ => rfl, by rw [e']; exact ha1,
      ⟨0, fun x _ _ => ⟨fun _ => ha0, fun i hi => absurd rfl hi⟩⟩,
      ⟨0, le_rfl, 0, fun x t D _ hS => ?_⟩, ⟨κ, k0, 0, fun x t D _ hS => ?_⟩, fun m h1 h2 => by omega⟩⟩
    · have : (fun i => ((if i ≤ t then D i else a0 : ℕ) : ℝ)) = fun i => (D i : ℝ) := by
        funext i; split_ifs with hi
        · rfl
        · rw [hS.after i (by omega)]
      rw [this, sub_self, abs_zero]; positivity
    · obtain ⟨n1, n2, n3⟩ := numer_spec hb h.coprime one_pos (fun _ => h.subset _ ha0) (fun _ => rfl)
        hS.lt hS.pos hS.dvd hS.top hS.after
      rw [n1]
      have := hκ x t _ hS.near n2 n3
      simpa [stageA, stageS] using this
  have hk0 : 0 < k := by omega
  obtain ⟨a, E, ha, hE, hka, hshift⟩ := exists_shift hb hk0
  have d0 := h0 hk2
  have d1 := h1 hk2
  have hne : ¬ k = 1 := by omega
  rw [stageA, stageS, ite_eq_right hne, ite_eq_right hne]
  set d := (k : ℝ) * Δ / (k - 1) with hd
  by_cases hd1 : d < 1
  · rw [ite_eq_left hd1, ite_eq_left hd1]
    have hδ : 0 < 1 - d := by linarith
    have hδ1 : 1 - d ≤ 1 := by linarith
    obtain ⟨φ, p1, p2⟩ := lau_one hb hk0 hka hδ hδ1 R
    refine build_gadget h hk2 hu hδ R hE (alphaOne b k a c) (fun x y z => (1 + (b : ℝ) ^ z) *
      (rootZ b k a y - (b : ℝ) ^ y) / (b : ℝ) ^ x) (fun M x y z t P => ?_) p1 p2 (fun L M hM hMc => ?_)
      fun L M hM m hm hmk E => low_one hb hm hmk ha hM hu hδ hδ1 E
    · rw [alphaOne]; ring
    · obtain ⟨κ, k0, x0, hx⟩ := split_one hb hk2 ha h.coprime h.pos hMc hM (L := L) hu0 hu hδ hδ1
      rw [show 1 - (1 - d) = d by ring] at hx
      exact ⟨κ, k0, x0, fun x y z t P h1 h2 h3 => hx x y z t P h1 h2 (hshift y h3)⟩
  · rw [ite_eq_right hd1, ite_eq_right hd1]
    rw [lt_div_iff₀ (by linarith)] at d1
    have hδ : 0 < 2 - (1 + u) * d := by linarith
    have hδ1 : 2 - (1 + u) * d < 1 := by nlinarith
    obtain ⟨φ, p1, p2⟩ := lau_two hb hk0 hka hδ hδ1 R
    refine build_gadget h hk2 hu hδ R hE (alphaTwo b k a c) (fun x y z => 1 / ((b : ℝ) ^ x -
      (1 + (b : ℝ) ^ z) * rootZ b k a y)) (fun M x y z t P => ?_) p1 p2 (fun L M hM hMc => ?_)
      fun L M hM m hm hmk E => low_two hb hm hmk ha hM hu hδ hδ1 E
    · rw [alphaTwo]; ring
    · obtain ⟨κ, k0, x0, hx⟩ := split_two hb hk2 ha h.pos hM (L := L) hu0 hδ hδ1
      rw [show 2 - (2 - (1 + u) * d) = (1 + u) * d by ring] at hx
      exact ⟨κ, k0, x0, fun x y z t P h1 h2 h3 => hx x y z t P h1 h2 (hshift y h3)⟩

end

end CantorMahlerKoksma
