import Conjectures.FastJLPayment
import Conjectures.FastJLPowers

/-! Phase parameters and the last, possibly empty, sparse support. -/
namespace FastJL
open Real
noncomputable section

def size (b l : ℕ) := b^(16*l)
def damping (b l : ℕ) : ℝ := (size b l:ℝ)⁻¹
def child (B p l : ℕ) := if 2*l ≤ p then width B p (2*l) else 0
def capSize (b p l : ℕ) := width (b^1024) p l * (size b l)^32

variable {b p l j m : ℕ}

theorem size_ge (hb : 1 < b) (hl : 0 < l) : b ≤ size b l :=
  le_self_pow₀ hb.le (by omega)

theorem size_floor (hb : 1 < b) (hl : 0 < l) (hf : floorSize m ≤ (b:ℝ)) :
    floorSize m ≤ (size b l:ℝ) :=
  hf.trans (by exact_mod_cast size_ge hb hl)

theorem damp_pos (hb : 1 < b) (l : ℕ) : 0 < damping b l := by
  have : 0 < b := by omega
  unfold damping size
  positivity

theorem damp_small (hb : 1 < b) (hl : 0 < l) (hf : floorSize m ≤ (b:ℝ)) :
    floorSize m * damping b l ≤ 1 := by
  have h : 0 < size b l := lt_of_lt_of_le (by omega) (size_ge hb hl)
  rw [damping,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact size_floor hb hl hf

theorem damp_double (b l : ℕ) : damping b (2*l) = damping b l ^2 := by
  rw [damping,damping,size,size,show 16*(2*l)=16*l*2 by ring,pow_mul,Nat.cast_pow,inv_pow]

theorem damp_interpolate (hb : 1 < b) (hj : j ≤ 2*l) :
    damping b l ≤ rate b 8 ^j := by
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb.le
  rw [damping,size,Nat.cast_pow,rate,inv_pow,← pow_mul]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hb' (by omega))

theorem child_le (hb : 1 < b) (p l : ℕ) : child b p l ≤ width b p l := by
  unfold child
  split
  · exact width_mono hb p (by omega)
  exact Nat.zero_le _

theorem size_width (b : ℕ) (hl : l ≤ p) :
    (b^1024)^p = width (b^1024) p l * size b l ^64 := by
  rw [size,← pow_mul b (16*l) 64,show 16*l*64=1024*l by ring,pow_mul,mul_comm,width_ratio _ hl]

theorem size_end (hb : 1 < b) (p l : ℕ) :
    (b^1024)^p ≤ max 1 (child (b^1024) p l) * size b l ^128 := by
  have h : size b l ^128 = (b^1024)^(2*l) := by
    rw [size,← pow_mul,← pow_mul,show 16*l*128=1024*(2*l) by ring]
  rw [h]
  by_cases he : 2*l ≤ p
  · rw [child,ite_eq_left he]
    exact le_trans (le_of_eq (by rw [mul_comm,width_ratio _ he]))
      (Nat.mul_le_mul_right _ (le_max_right 1 (width (b^1024) p (2*l))))
  exact (Nat.pow_le_pow_right (grid_big hb).le (by omega : p ≤ 2*l)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

theorem size_compress (hb : 1 < b) (hl : l ≤ p) :
    capSize b p l ≤ max 1 (child (b^1024) p l) * size b l ^96 := by
  have h := size_end hb p l
  have hz : 0 < size b l := by unfold size; exact pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hz 32)
  rw [capSize,mul_assoc,mul_assoc (max _ _),← pow_add,← pow_add]
  rwa [size_width b hl] at h

theorem heavy_size (b : ℕ) (hl : l ≤ p) :
    (size b l ^4)^8 * capSize b p l = (b^1024)^p := by
  rw [capSize,← pow_mul,mul_left_comm,← pow_add,← size_width b hl]

end
end FastJL
