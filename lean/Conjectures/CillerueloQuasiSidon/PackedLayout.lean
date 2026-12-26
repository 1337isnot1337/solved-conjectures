import Conjectures.CillerueloQuasiSidon.StageAppend
import Conjectures.CillerueloQuasiSidon.PackedTriples
import Conjectures.CillerueloQuasiSidon.StageLine
import Mathlib.Tactic

/-!
# The lower value of a stage with three further positions

The old stage of a consolidation has the label, plane and secondary positions `0`, `1`, `2` and
three further positions `3`, `4`, `5` (an option and two lines, appended with `Stage.appendPos`).
`Stage.lower_triple` splits its packed lower value into the three base positions and the mixed-radix
value of the three further digits, and `triple_mem_packTriple` puts that value into the set
`packTriple` of the option and the two lines, which is the old digit set of
`exists_consolidation_triples`. `Stage.appendPos_digit` gives the digit of an appended position.
-/

open Finset

namespace CillerueloQuasiSidon

lemma pack_append (M u : ℕ → ℕ) (a b : ℕ) :
    pack M u (a + b) =
      pack M u a + (∏ j ∈ range a, M j) * pack (fun j => M (a + j)) (fun j => u (a + j)) b := by
  induction b with
  | zero => simp [pack]
  | succ b ih =>
    rw [← add_assoc]
    simp only [pack]
    rw [ih, prod_range_add]
    ring

lemma pack_three (M u : ℕ → ℕ) : pack M u 3 = u 0 + M 0 * u 1 + M 0 * M 1 * u 2 := by
  simp [pack, prod_range_succ]

lemma lineDigit_mem_lineSet {L : ℕ} [NeZero L] {i c : ℕ} (hc : c < L) :
    (Stage.lineDigit L i c : ℤ) ∈ lineSet L (i : ZMod L) := by
  unfold lineSet Stage.lineDigit ptPack
  refine mem_image.2 ⟨c, mem_range.2 hc, ?_⟩
  simp only [ZMod.val_natCast_of_lt hc]
  push_cast
  ring

/-- A packed triple of an option digit and two line digits lies in `packTriple`. -/
theorem triple_mem_packTriple (q p₂ p₃ : ℕ) [NeZero p₂] [NeZero p₃] (lam : ZMod q) (a x R₁ : ℕ)
    (hx : x < R₁) (i₂ c₂ i₃ c₃ m₁ m₂ : ℕ) (h₂ : c₂ < p₂) (h₃ : c₃ < p₃) :
    ((optDigit q lam a x + m₁ * Stage.lineDigit p₂ i₂ c₂ + m₁ * m₂ * Stage.lineDigit p₃ i₃ c₃ : ℕ) : ℤ) ∈
      packTriple (m₁ : ℤ) (m₂ : ℤ) ((range R₁).image fun x => (optDigit q lam a x : ℤ))
        (lineSet p₂ (i₂ : ZMod p₂)) (lineSet p₃ (i₃ : ZMod p₃)) := by
  unfold packTriple
  refine mem_image.2 ⟨⟨⟨(optDigit q lam a x : ℤ), (Stage.lineDigit p₂ i₂ c₂ : ℤ)⟩,
    (Stage.lineDigit p₃ i₃ c₃ : ℤ)⟩, ?_, ?_⟩
  · simp only [mem_product]
    exact ⟨⟨mem_image.2 ⟨x, mem_range.2 hx, rfl⟩, lineDigit_mem_lineSet h₂⟩,
      lineDigit_mem_lineSet h₃⟩
  · push_cast
    ring

namespace Stage

/-- The lower value of a stage with six positions. -/
theorem lower_triple (s : Stage) (hT : s.T = 6) (m : s.Mk) :
    s.lower m = pack s.rad (s.digit m) 3 + (∏ j ∈ range 3, s.rad j) *
      (s.digit m 3 + s.rad 3 * s.digit m 4 + s.rad 3 * s.rad 4 * s.digit m 5) := by
  unfold lower
  rw [hT, show (6 : ℕ) = 3 + 3 from rfl, pack_append, pack_three (fun j => s.rad (3 + j))]

/-- The digit of the position appended by `appendPos` is the given digit of the choice there. -/
lemma appendPos_digit (s : Stage) (R Rd : ℕ) (hRpos : 0 < R) (hRdpos : 0 < Rd) (η : ℝ)
    (hη0 : 0 ≤ η) (dg : ℕ → ℕ → ℕ) (hdg hinj hinc) (X0 : ℕ) (step : ℕ → ℕ)
    (shift : ℕ → ℕ → ℕ) (Cv : ℝ) (hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le) :
    let t := s.appendPos R Rd hRpos hRdpos η hη0 dg hdg hinj hinc X0 step shift Cv hCv hX0 hX0le
      hXstep hcop hU hup hvol_ge hvol_le
    ∀ m : t.Mk, t.digit m s.T = dg m.1.1 (m.2.2.2.2 ⟨s.T, Nat.lt_succ_self _⟩) := by
  intro t m
  have h1 : s.T ≠ t.jL := Nat.ne_of_gt s.hjL
  have h2 : s.T ≠ t.jA := Nat.ne_of_gt s.hjA
  have h3 : s.T ≠ t.jS := Nat.ne_of_gt s.hjS
  have h4 : s.T < t.T := Nat.lt_succ_self _
  rw [t.digit_other m h4 h1 h2 h3]
  show (if s.T = s.T then dg else s.dg s.T) _ _ = _
  rw [ite_eq_left rfl]

section unchanged

variable (s : Stage) (R Rd : ℕ) (hRpos : 0 < R) (hRdpos : 0 < Rd) (η : ℝ) (hη0 : 0 ≤ η)
  (dg : ℕ → ℕ → ℕ) (hdg : ∀ i < s.n, ∀ c' < R, 2 * dg i c' < Rd)
  (hinj : ∀ i < s.n, ∀ c₁ < R, ∀ c₂ < R, dg i c₁ = dg i c₂ → c₁ = c₂)
  (hinc : ∀ i < s.n, (Nat.card {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
    dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' → dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} : ℝ) ≤
      η * s.n)
  (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ) (hCv : 0 < Cv) (hX0 : 0 < X0)
  (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
  (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
  (hU : s.U₂ * Rd ≤ 4 ^ s.h)
  (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
    2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * Rd) + 1)
  (hvol_ge : (2 : ℝ) ^ s.h ≤
    Cv * ((s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R)))
  (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R) ≤
    Cv * 2 ^ s.h)

local notation "tt" => s.appendPos R Rd hRpos hRdpos η hη0 dg hdg hinj hinc X0 step shift Cv hCv hX0
  hX0le hXstep hcop hU hup hvol_ge hvol_le

/-- The radices of the old positions are unchanged by `appendPos`, and the new one is `Rd`. -/
lemma appendPos_rad (k : ℕ) : (tt).rad k = if k = s.T then Rd else s.rad k := rfl

lemma appendPos_rad_of_lt {k : ℕ} (hk : k < s.T) : (tt).rad k = s.rad k := by
  rw [appendPos_rad, ite_eq_right (by omega)]

/-- The old choice positions keep their digits. -/
lemma appendPos_dg_of_lt {k : ℕ} (hk : k < s.T) : (tt).dg k = s.dg k := by
  show (if k = s.T then dg else s.dg k) = s.dg k
  rw [ite_eq_right (by omega)]

/-- The label, plane and secondary positions and the data of the marks are unchanged. -/
lemma appendPos_same :
    (tt).jL = s.jL ∧ (tt).jA = s.jA ∧ (tt).jS = s.jS ∧ (tt).labDig = s.labDig ∧
      (tt).secDig = s.secDig ∧ (tt).n = s.n ∧ (tt).S = s.S ∧ (tt).P = s.P ∧ (tt).h = s.h ∧
      (tt).W = s.W := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end unchanged

end Stage

end CillerueloQuasiSidon
