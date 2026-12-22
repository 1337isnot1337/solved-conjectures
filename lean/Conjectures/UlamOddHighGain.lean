import Conjectures.UlamOddHighMatching

/-! When many retained sets have a common kernel, pack a matching in each pair of links. Normalize the two matching bounds by a common fixed loss. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Ulam.Odd.Align

def tariff (d : ℕ) (C : ℝ) := ((d:ℝ)+1)*(C^2*2^d + 4*(arity d*2:ℝ)^d)

theorem tariff_pos (d : ℕ) (pc : 0 < C) : 0 < tariff d C := by
  unfold tariff
  positivity

theorem match_pair (hd : 2 ≤ d) (a : Source d C t A) (b : Uniform (d+1) B)
    (pn : 0 < n) (hl : 1 ≤ log n) (pt : 0 < t) (pc : 0 < C)
    (ph : 0 < (height n t:ℝ)) (upper : (height n t:ℝ) ≤ 2*t*log n)
    (mass : (n:ℝ)^d*t^(d+1) ≤ 4*((arity d:ℝ)*height n t)^d*B.card) :
    Hit A B (max 1 (t/((log n)^d*tariff d C))) := by
  have pl := zero_lt_one.trans_le hl
  have pp := tariff_pos d pc
  have enough {f : ℕ} (hit : t ≤ (f:ℝ)*(log n)^d*tariff d C) :
      max 1 (t/((log n)^d*tariff d C)) ≤ (f:ℝ) := by
    have pos : 0 < f := Nat.pos_of_ne_zero (fun z => by rw [z] at hit; norm_num at hit; linarith)
    exact max_le (by exact_mod_cast pos)
      ((div_le_iff₀ (by positivity)).mpr (by rwa [← mul_assoc]))
  have cap (x) : (degree A x:ℝ) ≤ C*(height n t:ℝ)^d := by
    simpa [single] using a.cap {x} (by simp) (by simp)
  obtain ⟨F,f,fm,fs⟩ := disjoint_edges a.uniform cap (by positivity)
  obtain ⟨G,g,gm,gs⟩ := disjoint_edges b (vertex_bound b) (by positivity)
  have first : t ≤ (F.card:ℝ)*(log n)^d*tariff d C := by
    obtain ⟨P,_,_,share⟩ := a.proj 1 le_rfl (by omega)
    have base := share.trans (mul_le_mul_of_nonneg_left
      (((Nat.cast_le (α:=ℝ)).mpr (card_filter_le _ _)).trans fs) pc.le)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < t^d)
    calc
      _ = t^(d+1) := (pow_succ' _ _).symm
      _ ≤ C*(F.card*((d:ℝ)+1)*(C*(2*t*log n)^d)) := base.trans (by gcongr)
      _ ≤ _ := by
        unfold tariff
        rw [mul_pow,mul_pow]
        have h : 0 ≤ (F.card:ℝ)*((d:ℝ)+1)*(log n)^d*(4*(arity d*2:ℝ)^d)*t^d := by positivity
        linarith only [h]
  have second : t ≤ (G.card:ℝ)*(log n)^d*tariff d C := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < t^d*(n:ℝ)^d)
    calc
      _ = (n:ℝ)^d*t^(d+1) := by rw [pow_succ]; ring
      _ ≤ 4*((arity d:ℝ)*(2*t*log n))^d*(G.card*((d:ℝ)+1)*(n:ℝ)^d) :=
        mass.trans (by gcongr)
      _ ≤ _ := by
        unfold tariff
        rw [show (arity d:ℝ)*(2*t*log n) = (arity d:ℝ)*2*(t*log n) by ring,
          mul_pow (↑(arity d)*2 : ℝ) (t*log n),mul_pow t]
        have h : 0 ≤ (G.card:ℝ)*((d:ℝ)+1)*(log n)^d*(C^2*2^d)*t^d*(n:ℝ)^d := by positivity
        linarith only [h]
  exact (hit_match (h:=min F.card G.card) (Nat.succ_pos d) (fun _ he => a.uniform _ (f he))
    (fun _ he => b _ (g he)) f g fm gm (min_le_left _ _) (min_le_right _ _)).mono
      (by rw [Nat.cast_min]; exact le_min (enough first) (enough second))

end
end Ulam.Odd.High
