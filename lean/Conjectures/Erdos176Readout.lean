import Conjectures.Erdos176Grid

/-!
# Reading coarse cells on a longer progression

The resolution B and the length m can now be different. A larger
multiple of B simultaneously bounds the length and the digit precision.
-/

namespace E176.Grid
open Finset Module
open scoped Classical
noncomputable section

def size (B m : ℕ) := B * (4*(m+1))

theorem size_basic {B : ℕ} (hb : 10 ≤ B) (m : ℕ) :
    10 ≤ size B m ∧ B ≤ size B m ∧ 3*(m+1) ≤ size B m := by
  have h : B ≤ size B m := Nat.le_mul_of_pos_right B (by omega : 0 < 4*(m+1))
  refine ⟨hb.trans h,h,?_⟩
  unfold size
  nlinarith

theorem coarse {B D m : ℕ} (hb : 10 ≤ B) (hd : 0 < D)
    {ι α : Type} [Fintype ι] [Fintype α] (hn : Fintype.card ι ≤ 2 * size B m ^ 3)
    (hr : Fintype.card α ≤ 10*D^2) (l : ι → Dual ℝ (α → ℝ)) :
    ∃ W : Finset (ι → ℤ × ℤ), W.card ≤ budget (size B m) D ∧
      ∀ v, (∀ i, |l i v| ≤ (K (size B m):ℝ)) → (fun i => readout B (l i v)) ∈ W := by
  let N := size B m
  obtain ⟨W,hw,he⟩ := measurements (size_basic hb m).1 hd hn hr l
  let t := (4*(m+1))^12
  have h : U N = U B * t := by unfold N size U t; rw [mul_pow]
  have ht : 0 < t := by unfold t; positivity
  let f := fun u : ι → ℤ × ℤ => fun i => ((u i).1,(u i).2 / (t:ℤ))
  refine ⟨W.image f,card_image_le.trans hw,fun v hv => mem_image.mpr ⟨_,he v hv,?_⟩⟩
  funext i
  apply Prod.ext
  · rfl
  change ⌊(U N:ℝ) * Int.fract (l i v)⌋ / (t:ℤ) = ⌊(U B:ℝ) * Int.fract (l i v)⌋
  rw [← Int.floor_div_natCast,h,Nat.cast_mul,mul_right_comm, mul_div_cancel_right₀]
  exact_mod_cast ht.ne'

abbrev Input := Fin 3
abbrev Coeff (m : ℕ) := Fin m → Input → ℕ

def Fits {m : ℕ} (w : Coeff m) := ∀ i k, w i k ≤ m+1
def value {m : ℕ} (w : Coeff m) (a : Input → ℤ) (i : Fin m) :=
  ∑ k, (w i k:ℤ) * a k

def carry (H : ℕ) (a : ℤ) (d : ℕ) (i : ℕ) :=
  ⌊Int.fract ((a:ℝ)/H) + (i:ℝ)*Int.fract ((d:ℝ)/H)⌋

def weights (m : ℕ) (c : Fin m → ℤ) : Coeff m :=
  fun i k => if k = 0 then 1 else if k = 1 then i.val else (c i).toNat

private theorem bounds (H : ℕ) (a : ℤ) (d : ℕ) {m : ℕ} (i : Fin m) :
    0 ≤ Int.fract ((a:ℝ)/H) + (i.val:ℝ)*Int.fract ((d:ℝ)/H) ∧
      Int.fract ((a:ℝ)/H) + (i.val:ℝ)*Int.fract ((d:ℝ)/H) ≤ m := by
  have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  refine ⟨add_nonneg (Int.fract_nonneg _)
    (mul_nonneg (by positivity) (Int.fract_nonneg _)),?_⟩
  linarith [Int.fract_lt_one ((a:ℝ)/H),mul_le_of_le_one_right
    (Nat.cast_nonneg (α:=ℝ) i.val) (Int.fract_lt_one ((d:ℝ)/H)).le]

theorem fits_weights (H : ℕ) (a : ℤ) (d m : ℕ) :
    Fits (weights m (fun i => carry H a d i.val)) := by
  intro i k
  have h : carry H a d i.val ≤ (m:ℤ) := by
    unfold carry
    rw [← Int.floor_natCast (R:=ℝ) m]
    exact Int.floor_mono (bounds H a d i).2
  simp only [weights]
  split_ifs <;> omega

theorem values {B D : ℕ} (g : Grid B D) (a : ℤ) (d m : ℕ) (i : Fin m) :
    value (weights m (fun i => carry g.H a d i.val))
        (fun k => if k = 0 then g.idx a else if k = 1 then g.idx d else 1) i =
      g.idx (pt a d i.val) := by
  have hc : 0 ≤ carry g.H a d i.val := Int.floor_nonneg.mpr (bounds g.H a d i).1
  have hf (x : ℤ) : g.idx x = ⌊(x:ℝ)/g.H⌋ := by
    rw [idx,Int.floor_div_natCast,Int.floor_intCast]
  have h' : ((pt a d i.val:ℤ):ℝ)/g.H =
      Int.fract ((a:ℝ)/g.H) + i.val * Int.fract ((d:ℝ)/g.H) +
        ((g.idx a + (i.val:ℤ) * g.idx d:ℤ):ℝ) := by
    rw [hf,hf]
    unfold pt Int.fract
    push_cast
    ring
  rw [hf (pt a d i.val),h',Int.floor_add_intCast]
  simp [value,Input,Fin.sum_univ_succ,weights,Int.toNat_of_nonneg hc]
  unfold carry
  ring

theorem carry_list {B D : ℕ} (g : Grid B D) (m : ℕ) :
    ∃ W : Finset (Coeff m), W.card ≤ budget (size B m) D ∧
      (∀ w ∈ W, Fits w) ∧ ∀ a d, weights m (fun i => carry g.H a d i.val) ∈ W := by
  let N := size B m
  obtain ⟨hn,_,hm⟩ := size_basic g.hb m
  have hh : 0 < D := lt_of_lt_of_le (by decide) g.hd
  let l := fun i : Fin m => (LinearMap.proj false + (i.val:ℝ) •
    LinearMap.proj true : Dual ℝ (Bool → ℝ))
  have h₁ : Fintype.card (Fin m) ≤ 2 * N^3 := by
    rw [Fintype.card_fin]
    have : N ≤ N^3 := Nat.le_self_pow (by decide) _
    change 3*(m+1) ≤ N at hm
    omega
  have h₂ : Fintype.card Bool ≤ 10 * D^2 := by
    have := one_le_pow₀ (show 1 ≤ D from hh) (n:=2)
    simp only [Fintype.card_bool]
    omega
  obtain ⟨W,hw,he⟩ := measurements hn hh h₁ h₂ l
  let F := fun u : Fin m → ℤ × ℤ => weights m (fun i => (u i).1)
  refine ⟨(W.image F).filter Fits, (card_filter_le ..).trans (card_image_le.trans hw),
    fun _ h => (mem_filter.mp h).2,fun a d => mem_filter.mpr ⟨?_,fits_weights g.H a d m⟩⟩
  let v : Bool → ℝ := fun b => if b then Int.fract ((d:ℝ)/g.H) else Int.fract ((a:ℝ)/g.H)
  have h (i : Fin m) : |l i v| ≤ (K (size B m):ℝ) := by
    have h₃ : m ≤ K (size B m) := by
      have h₄ : size B m ≤ size B m ^ 3 := Nat.le_self_pow (by decide) _
      unfold K
      omega
    obtain ⟨h₀,h₁⟩ := bounds g.H a d i
    change |Int.fract ((a:ℝ)/g.H) + (i.val:ℝ)*Int.fract ((d:ℝ)/g.H)| ≤ _
    rw [abs_of_nonneg h₀]
    exact h₁.trans (by exact_mod_cast h₃)
  exact mem_image.mpr ⟨_,he v h,rfl⟩

end
end E176.Grid
