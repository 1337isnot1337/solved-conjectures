import Conjectures.YanPengPlaceSlots
import Conjectures.YanPengCoreLocal

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

def binSize (r q n : ℕ) := ⌈(n:ℝ)/(4*K r*q)⌉₊

def threshold (r q : ℕ) := 16*K r*q*(r+1)

def slack (r q : ℕ) : ℝ := 1/(16*K r*q)

theorem slack_pos (r : ℕ) (hq : 0 < q) : 0 < slack r q := by
  have := K_pos r
  unfold slack
  positivity

theorem binSize_pos (r : ℕ) (hq : 0 < q) (hn : 0 < n) : 0 < binSize r q n := by
  have := K_pos r
  exact Nat.ceil_pos.mpr (by positivity)

theorem binSize_scale (hq : 2*r+2 ≤ q) (ht : t = q+1) (ne : a ≠ b) (n : ℕ) :
    (n:ℝ) ≤ 8*(K r:ℝ)*((((slots a b).card-r)*binSize r q n:ℕ):ℝ) := by
  have hk := K_pos r
  have hq' : 0 < q := by omega
  have d : (q:ℝ) ≤ 2*(((slots a b).card-r:ℕ):ℝ) := by
    exact_mod_cast (show q ≤ 2*((slots a b).card-r) by rw [slots_card ne]; omega)
  have lo : (n:ℝ) ≤ (binSize r q n:ℝ) * (4*K r*q) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  rw [Nat.cast_mul]
  linarith only [lo,mul_le_mul_of_nonneg_left d
    (show 0 ≤ (binSize r q n:ℝ) * (4*K r) by positivity)]

theorem binSize_upper (hq : 0 < q) (hn : threshold r q ≤ n) :
    (binSize r q n:ℝ) + r + slack r q*n ≤ (n:ℝ)/(2*K r*q) := by
  have hk := K_pos r
  have hi : (binSize r q n:ℝ) ≤ (n:ℝ)/(4*K r*q) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have he : 16*(K r:ℝ)*q*(r+1) ≤ n := by exact_mod_cast hn
  have hr : (r:ℝ)+1 ≤ (n:ℝ)/(16*K r*q) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [he])
  have eq : (n:ℝ)/(2*K r*q) = n/(4*(K r:ℝ)*q) + 4*(n/(16*(K r:ℝ)*q)) := by
    field_simp
    ring
  have eq' : slack r q*n = (n:ℝ)/(16*K r*q) := by unfold slack; ring
  rw [eq,eq']
  linarith [show 0 ≤ (n:ℝ)/(16*K r*q) by positivity]

theorem rich_half (r n : ℕ) (hq : 0 < q) :
    (n:ℝ)/(2*K r*q) + slack r q*n + slack r q*n ≤ (1/(q:ℝ))*n := by
  have hk := K_pos r
  have lo : (1:ℝ) ≤ K r := by exact_mod_cast Nat.succ_le_of_lt hk
  unfold slack
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) n)]

end Place

end
end YanPengSparsePerfection.Turan
