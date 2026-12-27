module

public import Conjectures.SobolewskiUlasExceptionBlockDefs

@[expose] public section
namespace SobolewskiUlasException

/-- Every base value is one modulo four. -/
private theorem align_base_mod (s : ℕ) : baseValue s % 4 = 1 := by
  unfold baseValue layerOffset
  split_ifs <;> omega

/-- Scaled exceptions occupy only residues zero and one modulo four. -/
private theorem align_residue {x : ℕ} (hx : inScaled x) : x % 4 ≤ 1 := by
  rcases (inScaled_unfold x).mp hx with ⟨s,hs⟩ | ⟨z,_,hz⟩
  · have h := align_base_mod s
    omega
  · omega

/-- Removing a power of four preserves membership. -/
private theorem align_unscale (r x : ℕ) : inScaled (4^r * x) ↔ inScaled x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Nat.mul_assoc]
    rw [inScaled_multiple_four_iff (by omega)]
    have h : 4 * (4^r * x) / 4 = 4^r * x := by omega
    rw [h, ih]

/-- A window of length twelve times the scale meets the scaled base layer. -/
private theorem align_witness (A d : ℕ) (hd : 0 < d) :
    ∃ i s : ℕ, i ≤ 12 * d ∧ A + i = d * baseValue s := by
  obtain ⟨s,hlo,hhi⟩ := base_between (A / d)
  have hl : A < baseValue s * d := (Nat.div_lt_iff_lt_mul hd).mp hlo
  have hu : baseValue s * d ≤ A + 12 * d := by
    calc
      baseValue s * d ≤ (A / d + 12) * d := Nat.mul_le_mul_right d hhi
      _ = A / d * d + 12 * d := Nat.add_mul _ _ _
      _ ≤ A + 12 * d := Nat.add_le_add_right (Nat.div_mul_le_self A d) _
  refine ⟨baseValue s * d - A, s, by omega, ?_⟩
  rw [Nat.mul_comm d (baseValue s)]
  omega

/-- Equal exception windows force alignment at every scale they contain. -/
theorem equal_windows_pow_dvd (A B q : ℕ) (hab : A ≤ B)
    (he : ∀ i : ℕ, i ≤ q → (inScaled (A+i) ↔ inScaled (B+i))) :
    ∀ r : ℕ, 12 * 4^r ≤ q → 4^r ∣ B-A := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [pow_zero]
    exact one_dvd _
  | succ r ih =>
    intro hq
    rw [pow_succ] at hq ⊢
    have hd : 0 < (4 : ℕ)^r := by positivity
    have hsmall : 12 * 4^r ≤ q := by omega
    obtain ⟨u,hu⟩ := ih hsmall
    have hshift : B = A + 4^r * u := by omega
    obtain ⟨i,s,hi,hs⟩ := align_witness A (4^r) hd
    have hforward : inScaled (baseValue s + u) := by
      apply (align_unscale r _).mp
      have hB : B + i = 4^r * (baseValue s + u) := by
        rw [Nat.mul_add]
        omega
      rw [← hB]
      exact (he i (hi.trans hsmall)).mp ⟨r,s,hs.symm⟩
    obtain ⟨j,t,hj,ht⟩ := align_witness B (4^r) hd
    have hut : u ≤ baseValue t := by
      apply Nat.le_of_mul_le_mul_left _ hd
      omega
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hut
    have hbackward : inScaled v := by
      apply (align_unscale r v).mp
      have hA : A + j = 4^r * v := by
        rw [hv, Nat.mul_add] at ht
        omega
      rw [← hA]
      exact (he j (hj.trans hsmall)).mpr ⟨r,t,ht.symm⟩
    have hf := align_residue hforward
    have hb := align_residue hbackward
    have hrs := align_base_mod s
    have hrt := align_base_mod t
    have hfour : 4 ∣ u := by omega
    obtain ⟨w,hw⟩ := hfour
    refine ⟨w, ?_⟩
    rw [hu, hw, Nat.mul_assoc]

end SobolewskiUlasException
