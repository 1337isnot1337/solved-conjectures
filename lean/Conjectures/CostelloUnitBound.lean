import Conjectures.CostelloAgreement
import Conjectures.CostelloPalette
import Conjectures.CostelloChange

namespace Costello
open Finset
noncomputable section

variable {q p : ℕ} [NeZero q] [NeZero p] {D : ℕ} {s : Finset (ZMod q)} {F : s → ZMod p}
  {I : Type} [Fintype I] [DecidableEq I] {a : I → ℤ}
  {ε δ c : ℝ}

def error (q k : ℕ) (δ ε c : ℝ) :=
  (k:ℝ) * (6*δ + 3/(q:ℝ) + c⁻¹*(2*ε) + ε)

theorem unit_bound (ha : Rich a) (hu : InvertibleAt a q) (hv : InvertibleAt a p)
    (hs : s.Nonempty) (hF : Preserves a s F) (he : 0 < ε) (h1 : 1-ε ≤ corr s 1)
    (hd : 0 < δ) (hc : 0 < c) (hap : Apart δ c)
    {f : ZMod q → ℝ} {g : ZMod p → ℝ} (hf : UnitRange f) (hg : UnitRange g)
    (hh : ∀ z, ε < ‖hat f z‖ → 1-ε ≤ corr s z)
    (h : ∀ y, |g y - transport F f y| ≤ leakage F D y) :
    |mono a g - mono a f| ≤ error q (Fintype.card I) δ ε c := by
  have h0 : UnitRange (smooth s f) := transport_unit _ hs hf
  have hsm := mono_change ha hu h0 hf he.le (smooth_close s hs hf hh)
  have hm := mismatch F D hs hF h1 hd hc hap
  have hh' := mono_change ha hv hg (transport_unit F hs hf)
    (avg_nonneg (leakage_nonneg F D)) (fun t => (hat_dist _ _ t).trans (avg_mono h))
  apply (abs_sub_le _ (mono a (transport F f)) _).trans
  unfold error
  rw [agreement ha hu hv hF] at hh' ⊢
  rw [mul_add]
  exact add_le_add (hh'.trans (mul_le_mul_of_nonneg_left hm (by positivity))) hsm

def Palette.both (a : I → ℤ) (P : Palette D q) := mono a P.red + mono a P.blue

theorem palette_bound (P : Palette D q) (ha : Rich a)
    (hu : InvertibleAt a q) (hv : InvertibleAt a p)
    (hs : s.Nonempty) (hF : Preserves a s F) (he : 0 < ε) (h1 : 1-ε ≤ corr s 1)
    (hd : 0 < δ) (hc : 0 < c) (hap : Apart δ c)
    (hh : ∀ z, ε < ‖hat P.red z‖ ∨ ε < ‖hat P.blue z‖ ∨ ε < ‖hat (mask D) z‖ →
      1-ε ≤ corr s z) :
    |(P.move F hs).both a - P.both a| ≤ 2*error q (Fintype.card I) δ ε c ∧
    |mono a (mask (q:=p) D) - mono a (mask (q:=q) D)| ≤ error q (Fintype.card I) δ ε c := by
  have hr := unit_bound ha hu hv hs hF he h1 hd hc hap P.red_unit (P.move F hs).red_unit
    (fun z h => hh z (.inl h)) (fun y => (P.move_error F hs y).1)
  have hb := unit_bound ha hu hv hs hF he h1 hd hc hap P.blue_unit (P.move F hs).blue_unit
    (fun z h => hh z (.inr (.inl h))) (fun y => (P.move_error F hs y).2)
  constructor
  · rw [Palette.both,Palette.both,add_sub_add_comm,two_mul]
    exact (abs_add_le _ _).trans (add_le_add hr hb)
  · exact unit_bound ha hu hv hs hF he h1 hd hc hap (mask_unit _) (mask_unit _)
      (fun z h => hh z (.inr (.inr h))) fun y => by rw [abs_sub_comm];exact leak_bounds F D hs y

end
end Costello
