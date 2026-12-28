import Conjectures.ErdosPurdyIsoscelesTriangles.Build
import Conjectures.ErdosPurdyIsoscelesTriangles.Leading

/-!
# Structure and value of the maximum
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `S` maximizes the count among sets of the same size. -/
def IsExt (b : Prop) (S : Finset E) : Prop := ∀ S' : Finset E, #S' = #S → cnt b S' ≤ cnt b S

lemma cnt_real (b : Prop) (S : Finset E) {L : ℝ} (h : (nc b S S S : ℝ) ≤ L) :
    (#S : ℝ) ^ 3 - 3 * (#S : ℝ) ^ 2 - L ≤ ordCnt b S := by
  have h1 := ordCnt_add_nc b S
  rw [← choose_three_int] at h1
  have h2 : (ordCnt b S : ℝ) + nc b S S S = #S * ((#S - 1) * (#S - 2)) := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  nlinarith

lemma IsExt.ord_ge {b : Prop} {S S' : Finset E} (h : IsExt b S) (hc : #S' = #S) {L : ℝ}
    (hL : (nc b S' S' S' : ℝ) ≤ L) : (#S : ℝ) ^ 3 - 3 * (#S : ℝ) ^ 2 - L ≤ ordCnt b S := by
  have h1 := cnt_real b S' hL
  rw [hc] at h1
  refine h1.trans ?_
  have h2 := h S' hc
  rw [ordCnt_eq, ordCnt_eq]
  exact_mod_cast Nat.mul_le_mul_left 6 h2

lemma IsExt.nc_le {b : Prop} {S S' : Finset E} (h : IsExt b S) (hc : #S' = #S) :
    nc b S S S ≤ nc b S' S' S' := by
  have h1 := cnt_add_nc b S
  have h2 := cnt_add_nc b S'
  rw [hc] at h2
  have h3 := h S' hc
  omega

lemma exists_ext (b : Prop) (n : ℕ) (hex : ∃ S : Finset E, #S = n) :
    ∃ S : Finset E, #S = n ∧ IsExt b S := by
  have hne : {k | ∃ S : Finset E, #S = n ∧ cnt b S = k}.Nonempty := by
    obtain ⟨S, hS⟩ := hex; exact ⟨_, S, hS, rfl⟩
  have hbd : BddAbove {k | ∃ S : Finset E, #S = n ∧ cnt b S = k} := by
    refine ⟨n.choose 3, ?_⟩
    rintro k ⟨S, hS, rfl⟩
    have := cnt_add_nc b S
    rw [hS] at this
    omega
  obtain ⟨S, hS, hk⟩ := Nat.sSup_mem hne hbd
  refine ⟨S, hS, fun S' hS' => ?_⟩
  rw [hk]
  exact le_csSup hbd ⟨S', hS'.trans hS, rfl⟩

/-- The value of the maximum from the minimum loss. -/
lemma isGreatest_of {b : Prop} {n : ℕ} {L : ℤ}
    (h1 : ∃ S : Finset E, #S = n ∧ (nc b S S S : ℤ) ≤ 6 * L)
    (h2 : ∀ S : Finset E, #S = n → 6 * L ≤ (nc b S S S : ℤ)) :
    IsGreatest {k : ℤ | ∃ S : Finset E, #S = n ∧ (cnt b S : ℤ) = k} ((n.choose 3 : ℤ) - L) := by
  constructor
  · obtain ⟨S, hS, hL⟩ := h1
    refine ⟨S, hS, ?_⟩
    have h3 := cnt_add_nc b S
    have h4 := h2 S hS
    rw [hS] at h3; omega
  · rintro k ⟨S, hS, rfl⟩
    have h3 := cnt_add_nc b S
    have h4 := h2 S hS
    rw [hS] at h3; omega

/-- The numerical condition for containment. -/
lemma contain_num {n j u v β : ℝ} {p : ℕ} (hβ : 0 < β) (hn : 320 / β ^ 2 < n)
    (hj : j ≤ (p + 1) * (β ^ 2 / (32 * (p + 1))) * n) (hu : β / 2 * n ≤ u) (hv : β / 2 * n ≤ v) :
    2 * j * n + 40 * n < u * v := by
  have hn0 : 0 < n := lt_trans (by positivity) hn
  have h1 : (p + 1) * (β ^ 2 / (32 * (p + 1))) * n = β ^ 2 / 32 * n := by
    have : ((p : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [h1] at hj
  rw [div_lt_iff₀ (by positivity)] at hn
  have h2 : (β / 2 * n) * (β / 2 * n) ≤ u * v :=
    mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu)
  have h3 : 2 * j * n ≤ β ^ 2 / 16 * n * n := by nlinarith
  have h4 : 0 < β ^ 2 * n * n := by positivity
  nlinarith

variable [FiniteDimensional ℝ E] {p : ℕ}

variable (E) in
/-- The structure of maximizing sets in odd dimension. -/
theorem odd_structure (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p + 1) (b : Prop) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ S : Finset E, N ≤ #S → IsExt b S →
      ∃ (P : Fin p → Submodule ℝ E) (W : Submodule ℝ E) (o : E) (ρ : ℝ),
        IsFrame P ∧ Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧
        (∀ z ∈ S, (∃ l, OnCirc o (P l) ρ z) ∨ z - o ∈ W) ∧
        (∀ l, (alpha p / p - δ) * #S ≤ #(circ S o (P l) ρ)) ∧
        (1 - alpha p - δ) * #S ≤ #(lin S o W) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hal := alpha_bounds hp
  set β : ℝ := 1 / (4 * (p : ℝ) ^ 2 + 2) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ alpha p / p := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  set δ' := min δ (min (β / 2) (β ^ 2 / (32 * (p + 1)))) with hδ'
  have hδ0 : 0 < δ' := by rw [hδ']; positivity
  have hd1 : δ' ≤ δ := min_le_left _ _
  have hd2 : δ' ≤ β / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ' ≤ β ^ 2 / (32 * (p + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη, N₀, hN₀⟩ := stability_odd (E := E) hp hE hδ0
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((3 * (p : ℝ) ^ 2 + 17) / η)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (320 / β ^ 2)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / β)
  refine ⟨max (max N₀ 1) (max N₁ (max N₂ N₃)), fun S hS hext => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨⟨s0, s1⟩, s2, s3, s4⟩ := hS
  set n := #S with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast s1
  have t2 : (N₁ : ℝ) ≤ n := by exact_mod_cast s2
  have t3 : (N₂ : ℝ) ≤ n := by exact_mod_cast s3
  have t4 : (N₃ : ℝ) ≤ n := by exact_mod_cast s4
  -- a good competitor
  obtain ⟨c, m, h1, h2, h3⟩ := odd_upper hp n
  have hm4 : 4 ≤ m := by
    have h4 := hN₃.trans_le t4
    rw [div_lt_iff₀ hβ0] at h4
    have : (4 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  obtain ⟨S', hS'1, hS'2, _⟩ := odd_build hE c hm4
  have h5 : (nc b S' S' S' : ℝ) ≤ 6 * oddLoss c m := by exact_mod_cast hS'2 b
  have h6 := hext.ord_ge (hS'1.trans h1) (h5.trans h3)
  rw [← hn] at h6
  have h7 : (alpha p ^ 2 - η) * (n : ℝ) ^ 3 ≤ ordCnt b S := by
    refine le_trans ?_ h6
    have h8 := hN₁.trans_le t2
    rw [div_lt_iff₀ hη] at h8
    have h9 : (3 * (p : ℝ) ^ 2 + 17) * (n : ℝ) ^ 2 ≤ n * η * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h8.le (by positivity)
    have h10 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h11 : (3 * (p : ℝ) ^ 2 + 14) * n ≤ (3 * (p : ℝ) ^ 2 + 14) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h10 (by positivity)
    linarith
  obtain ⟨P, W, o, ρ, hP, hW, hPW, hρ, hc, hl⟩ := hN₀ b S s0 h7
  have hA := arr_odd hE hP hW hPW hρ
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hcβ : ∀ l, β / 2 * n ≤ #(circ S o (P l) ρ) := fun l =>
    (mul_le_mul_of_nonneg_right (by linarith) hn0).trans (hc l)
  have hlβ : β / 2 * n ≤ #(lin S o W) := (mul_le_mul_of_nonneg_right (by linarith) hn0).trans hl
  have hj : (#(junk S o P W fun _ => ρ) : ℝ) ≤ (p + 1) * (β ^ 2 / (32 * (p + 1))) * n := by
    have h8 := card_split hA S o
    rw [← hn] at h8
    have h8' : (n : ℝ) = ∑ l, (#(circ S o (P l) ρ) : ℝ) + #(lin S o W) +
      #(junk S o P W fun _ => ρ) := by exact_mod_cast h8
    have h9 : (p : ℝ) * ((alpha p / p - δ') * n) ≤ ∑ l, (#(circ S o (P l) ρ) : ℝ) := by
      have := card_nsmul_le_sum univ (fun l => (#(circ S o (P l) ρ) : ℝ)) _ fun l _ => hc l
      simpa using this
    have h10 : (p : ℝ) * ((alpha p / p - δ') * n) = (alpha p - p * δ') * n := by field_simp
    have h11 : ((p : ℝ) + 1) * δ' * n ≤ (p + 1) * (β ^ 2 / (32 * (p + 1))) * n := by gcongr
    rw [h10] at h9
    linarith
  have hnum := hN₂.trans_le t3
  refine ⟨P, W, o, ρ, hP, hW, hPW, hρ, ?_, fun l =>
    (mul_le_mul_of_nonneg_right (by linarith) hn0).trans (hc l),
    (mul_le_mul_of_nonneg_right (by linarith) hn0).trans hl⟩
  refine hA.contain hext (fun l k _ => ?_) fun l => Or.inl ⟨hW, ?_⟩
  · have := contain_num hβ0 hnum hj (hcβ k) (hcβ k)
    exact_mod_cast this
  · have h12 := contain_num hβ0 hnum hj (hcβ l) hlβ
    have h13 : (0 : ℝ) ≤ (#(circ S o (P l) ρ) : ℝ) * #(lin S o W) := by positivity
    have : 2 * (#(junk S o P W fun _ => ρ) : ℝ) * n + 40 * n <
      2 * ((#(circ S o (P l) ρ) : ℝ) * #(lin S o W)) := by linarith
    exact_mod_cast this

variable (E) in
/-- The structure of maximizing sets in even dimension, before the center and the radii. -/
theorem even_structure_aux (hp : 2 ≤ p) (hE : Module.finrank ℝ E = 2 * p) (b : Prop) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ S : Finset E, N ≤ #S → IsExt b S →
      ∃ (P : Fin p → Submodule ℝ E) (o : E) (ρ : Fin p → ℝ),
        IsFrame P ∧ (∀ l, 0 < ρ l) ∧
        (∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k) ∧
        (∀ z ∈ S, (∃ l, OnCirc o (P l) (ρ l) z) ∨ z - o ∈ (⊥ : Submodule ℝ E)) ∧
        (∀ l, (1 / (p : ℝ) - δ) * #S ≤ #(circ S o (P l) (ρ l))) := by
  have hp0 : 0 < p := by omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set β : ℝ := 1 / p with hβ
  have hβ0 : 0 < β := by positivity
  have hpβ : p * β = 1 := by rw [hβ]; field_simp
  set δ' := min δ (min (β / 2) (β ^ 2 / (32 * (p + 1)))) with hδ'
  have hδ0 : 0 < δ' := by rw [hδ']; positivity
  have hd1 : δ' ≤ δ := min_le_left _ _
  have hd2 : δ' ≤ β / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ' ≤ β ^ 2 / (32 * (p + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη, N₀, hN₀⟩ := stability_even (E := E) hp hE hδ0
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((3 + 7 * (p : ℝ) + 9 + 6 * p) / η)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (320 / β ^ 2)
  refine ⟨max (max N₀ 1) (max N₁ N₂), fun S hS hext => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨⟨s0, s1⟩, s2, s3⟩ := hS
  set n := #S with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast s1
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have t2 : (N₁ : ℝ) ≤ n := by exact_mod_cast s2
  have t3 : (N₂ : ℝ) ≤ n := by exact_mod_cast s3
  obtain ⟨c, h1, h3⟩ := even_upper b hp0 (n - 1)
  obtain ⟨S', hS'1, hS'2⟩ := even_build hp0 hE b c
  have h5 : (nc b S' S' S' : ℝ) ≤ 6 * ((∑ i, BB b (c i) : ℤ) : ℝ) := by exact_mod_cast hS'2
  have h6 := hext.ord_ge (hS'1.trans (by omega)) (h5.trans h3)
  rw [← hn] at h6
  have h7 : (1 - 1 / (p : ℝ) ^ 2 - η) * (n : ℝ) ^ 3 ≤ ordCnt b S := by
    refine le_trans ?_ h6
    have h8 := hN₁.trans_le t2
    rw [div_lt_iff₀ hη] at h8
    have hN : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
    have h9 : (3 + 7 * (p : ℝ) + 9 + 6 * p) * (n : ℝ) ^ 2 ≤ n * η * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h8.le (by positivity)
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := hn1.trans hsq
    have h10 : p * (((n - 1 : ℕ) : ℝ) / p + 1) ^ 3 ≤ p * ((n : ℝ) / p + 1) ^ 3 := by gcongr
    have h11 : p * ((n : ℝ) / p + 1) ^ 3 =
        1 / (p : ℝ) ^ 2 * (n : ℝ) ^ 3 + 3 * (β * (n : ℝ) ^ 2) + 3 * n + p := by
      rw [hβ]; field_simp; ring
    have hβ2 : β * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hβ, div_le_one (by linarith)]; linarith
    have hpn : (p : ℝ) * 1 ≤ p * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq1 (by linarith)
    have hpn2 : (2 : ℝ) * (n : ℝ) ^ 2 ≤ p * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hp' (by positivity)
    linarith
  obtain ⟨P, o, ρ, hP, hρ, hc, hr⟩ := hN₀ b S s0 h7
  have hA := arr_even hp0 hE hP hρ hr
  have hcβ : ∀ l, β / 2 * n ≤ #(circ S o (P l) (ρ l)) := fun l =>
    (mul_le_mul_of_nonneg_right (by linarith) hn0).trans (hc l)
  have hj : (#(junk S o P ⊥ ρ) : ℝ) ≤ (p + 1) * (β ^ 2 / (32 * (p + 1))) * n := by
    have h8 := card_split hA S o
    rw [← hn] at h8
    have h8' : (n : ℝ) = ∑ l, (#(circ S o (P l) (ρ l)) : ℝ) + #(lin S o ⊥) +
      #(junk S o P ⊥ ρ) := by exact_mod_cast h8
    have h9 : (p : ℝ) * ((β - δ') * n) ≤ ∑ l, (#(circ S o (P l) (ρ l)) : ℝ) := by
      have := card_nsmul_le_sum univ (fun l => (#(circ S o (P l) (ρ l)) : ℝ)) _ fun l _ => hc l
      rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h10 : (p : ℝ) * ((β - δ') * n) = n - p * δ' * n := by
      calc _ = (p * β) * n - p * δ' * n := by ring
        _ = _ := by rw [hpβ, one_mul]
    have h11 : ((p : ℝ) + 1) * δ' * n ≤ (p + 1) * (β ^ 2 / (32 * (p + 1))) * n := by gcongr
    have h12 : (0 : ℝ) ≤ #(lin S o ⊥) := Nat.cast_nonneg _
    have h13 : 0 ≤ δ' * n := by positivity
    rw [h10] at h9
    linarith
  have hnum := hN₂.trans_le t3
  refine ⟨P, o, ρ, hP, hρ, hr, ?_, fun l =>
    (mul_le_mul_of_nonneg_right (by linarith) hn0).trans (hc l)⟩
  refine hA.contain hext (fun l k _ => ?_) fun l => Or.inr ⟨rfl, ?_⟩
  · have := contain_num hβ0 hnum hj (hcβ k) (hcβ k)
    exact_mod_cast this
  · obtain ⟨m, hm⟩ : ∃ m, m ≠ l := by
      have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.2 hp
      exact exists_ne l
    refine ⟨m, hm, ?_⟩
    have h12 := contain_num hβ0 hnum hj (hcβ l) (hcβ m)
    have h13 : (0 : ℝ) ≤ (#(circ S o (P l) (ρ l)) : ℝ) * #(circ S o (P m) (ρ m)) := by positivity
    have : 2 * (#(junk S o P ⊥ ρ) : ℝ) * n + 40 * n <
      2 * ((#(circ S o (P l) (ρ l)) : ℝ) * #(circ S o (P m) (ρ m))) := by linarith
    exact_mod_cast this

lemma BB_le (b : Prop) (c : ℕ) : B c ≤ BB b c ∧ BB b c ≤ B c + 1 := by
  unfold BB B₀; split_ifs <;> constructor <;> omega

lemma B_drop (b : Prop) {c p : ℕ} (hp : 2 ≤ p) (hc : 8 * p ≤ c) : BB b (c - 1) + p < B c := by
  obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
  have h1 := (six_BB b a).2
  have h2 := (six_B_bounds (a + 1)).1
  rw [Nat.add_sub_cancel]
  have ha : 8 * (p : ℤ) ≤ a + 1 := by exact_mod_cast hc
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  push_cast at h1 h2
  nlinarith

variable (E) in
/-- The structure of maximizing sets in even dimension. -/
theorem even_structure (hp : 2 ≤ p) (hE : Module.finrank ℝ E = 2 * p) (b : Prop) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ S : Finset E, N ≤ #S → IsExt b S →
      ∃ (P : Fin p → Submodule ℝ E) (o : E) (ρ : ℝ),
        IsFrame P ∧ 0 < ρ ∧ o ∈ S ∧ (∀ z ∈ S, (∃ l, OnCirc o (P l) ρ z) ∨ z = o) ∧
        (∀ l, (1 / (p : ℝ) - δ) * #S ≤ #(circ S o (P l) ρ)) ∧
        #S = ∑ l, #(circ S o (P l) ρ) + 1 ∧
        6 * ∑ l, BB b #(circ S o (P l) ρ) ≤ nc b S S S := by
  have hp0 : 0 < p := by omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨N₀, hN₀⟩ := even_structure_aux E hp hE b (δ := min δ (1 / (2 * p))) (by positivity)
  refine ⟨max N₀ (16 * p * p), fun S hS hext => ?_⟩
  obtain ⟨P, o, ρ, hP, hρ, hr, hsup, hc⟩ := hN₀ S (le_of_max_le_left hS) hext
  have hS16 : 16 * (p : ℝ) * p ≤ #S := by exact_mod_cast le_of_max_le_right hS
  have h8p : ∀ l, 8 * p ≤ #(circ S o (P l) (ρ l)) := by
    intro l
    have h1 := hc l
    have h2 : (1 / (2 * p) : ℝ) * #S ≤ (1 / (p : ℝ) - min δ (1 / (2 * p))) * #S := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h3 := min_le_right δ (1 / (2 * (p : ℝ)))
      have h4 : 1 / (p : ℝ) = 1 / (2 * p) + 1 / (2 * p) := by field_simp; norm_num
      linarith
    have h5 : (1 / (2 * p) : ℝ) * (16 * p * p) ≤ 1 / (2 * p) * #S :=
      mul_le_mul_of_nonneg_left hS16 (by positivity)
    have h6 : (1 / (2 * p) : ℝ) * (16 * p * p) = 8 * p := by field_simp; norm_num
    have : 8 * (p : ℝ) ≤ #(circ S o (P l) (ρ l)) := by linarith
    exact_mod_cast this
  have h8 : ∀ l, 8 ≤ #(circ S o (P l) (ρ l)) := fun l => le_trans (by omega) (h8p l)
  obtain ⟨hin, hout⟩ := even_loss_ge hp0 hE hP hρ hr b hsup h8
  by_cases ho : o ∈ S
  · obtain ⟨h1, h2, h3⟩ := hin ho
    have hrad : ∀ l m, ρ l = ρ m := by
      by_contra hne
      push Not at hne
      obtain ⟨S', hS'1, hS'2⟩ := even_build hp0 hE b fun l => #(circ S o (P l) (ρ l))
      have h4 := hext.nc_le (hS'1.trans h1.symm)
      have h5 := h3 hne
      have h6 : (nc b S S S : ℤ) ≤ nc b S' S' S' := by exact_mod_cast h4
      linarith
    have hρc : ρ = fun _ => ρ ⟨0, hp0⟩ := funext fun l => hrad _ _
    refine ⟨P, o, ρ ⟨0, hp0⟩, hP, hρ _, ho, fun z hz => ?_, fun l => ?_, ?_, ?_⟩
    · rcases hsup z hz with ⟨l, hl⟩ | h
      · exact Or.inl ⟨l, by rw [hrad _ l]; exact hl⟩
      · exact Or.inr (sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 h))
    · rw [hrad _ l]
      exact (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ (1 / (2 * (p : ℝ)))])
        (Nat.cast_nonneg _)).trans (hc l)
    · rw [hρc] at h1; exact h1
    · rw [hρc] at h2; exact h2
  · obtain ⟨h1, h2⟩ := hout ho
    exfalso
    set c := fun l => #(circ S o (P l) (ρ l)) with hcdef
    have hc8 : 8 ≤ c ⟨0, hp0⟩ := h8 ⟨0, hp0⟩
    have hs := sum_update_one (fun x => (x : ℤ)) c ⟨0, hp0⟩ (c ⟨0, hp0⟩ - 1)
    obtain ⟨S', hS'1, hS'2⟩ := even_build hp0 hE b
      (Function.update c ⟨0, hp0⟩ (c ⟨0, hp0⟩ - 1))
    have h3 : ∑ i, Function.update c ⟨0, hp0⟩ (c ⟨0, hp0⟩ - 1) i + 1 = #S := by
      rw [h1]; zify; rw [hs, Nat.cast_sub (by omega)]; push_cast; ring
    have h4 : (nc b S S S : ℤ) ≤ nc b S' S' S' := by
      exact_mod_cast hext.nc_le (hS'1.trans h3)
    rw [sum_update_one (BB b)] at hS'2
    have h5 : ∑ l, BB b (c l) ≤ ∑ l, B (c l) + p := by
      calc ∑ l, BB b (c l) ≤ ∑ l, (B (c l) + 1) := sum_le_sum fun l _ => (BB_le b _).2
        _ = _ := by rw [sum_add_distrib]; simp
    have h6 := B_drop b hp (c := c ⟨0, hp0⟩) (h8p ⟨0, hp0⟩)
    have h7 := (BB_le b (c ⟨0, hp0⟩)).1
    linarith

end ErdosPurdyIsoscelesTriangles
