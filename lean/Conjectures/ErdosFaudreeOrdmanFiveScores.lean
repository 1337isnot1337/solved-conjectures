import Conjectures.ErdosFaudreeOrdmanFiveMiddle

/-! The four size pairs with remaining demand. All constants are exact
rationals, including the interpolation nodes in the high-score case. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing
open scoped Classical
noncomputable section

inductive Kind
  | two
  | cross
  | wide
  | triple
deriving DecidableEq

def kind (a b : ℕ) : Kind :=
  if a = 3 ∧ b = 3 then .triple else
  if max a b = 2 then .two else if max a b = 3 then .cross else .wide

def kept (a b d : ℕ) : Prop :=
  d = 1 ∧ ((min a b = 2 ∧ max a b ≤ 4) ∨ (a = 3 ∧ b = 3))

instance (a b d : ℕ) : Decidable (kept a b d) := by unfold kept; infer_instance

def Kind.floor : Kind → ℕ
  | .two => 322665
  | .cross => 289520
  | .wide => 299106
  | .triple => 275665

def Kind.den : Kind → ℕ
  | .two => 132000
  | .cross => 165299
  | .wide => 184363
  | .triple => 276000

def price : ℕ → ℕ → ℕ
  | 2, 2 => 4
  | 2, 3 => 6
  | 3, 2 => 5
  | _, _ => 10

def Kind.init (k : Kind) : ℝ := if k = .triple then 211/10000 else 0
def Kind.mid (k : Kind) : ℝ := if k = .triple then 2440/10000 else 3580/10000
def Kind.top (k : Kind) : ℝ :=
  if k = .triple then 9170/10000 else if k = .cross then 14121/10000 else 14140/10000

def Kind.high (k : Kind) (p : ℝ) : ℝ :=
  if p ≤ 5858/10000 then
    ((5858/10000-p)*k.init + (p-501/1000)*k.mid) / (5858/10000-501/1000)
  else ((1-p)*k.mid + (p-5858/10000)*k.top) / (1-5858/10000)

def Kind.demand (k : Kind) (p : ℝ) : ℝ :=
  if p ≤ 501/1000 then (if k = .triple then 42/1000*p else 0) else k.high p

theorem Kind.nonnegative (k : Kind) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ k.demand p := by
  unfold demand
  split
  · split <;> positivity
  unfold high
  split <;> cases k <;> norm_num [init,mid,top] <;> linarith

theorem Kind.square (k : Kind) {p : ℝ} (hp : 501/1000 < p) (hu : p ≤ 1) :
    k.demand p ^ 2 ≤ (2*p-1)*(2*p) := by
  rw [demand,ite_eq_right hp.not_ge,high]
  split
  · next h =>
      have q := mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr h)
      cases k <;> norm_num [init,mid] <;> linarith only [q,hp,h]
  next h =>
    have hi := le_of_not_ge h
    have q := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hu)
    cases k <;> norm_num [mid,top] <;>
      linarith only [q,hi,hu,sq_nonneg (p-5858/10000)]

theorem Kind.cover (k : Kind) {p g : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : (k.floor:ℝ)/1000000 ≤ g) :
    charge p g - target p ≤ k.demand p * ((k.den:ℝ)/1000000) := by
  have h1 : p ≤ slope p := le_max_left _ _
  have h2 : 2*p-5858/10000 ≤ slope p := le_max_right _ _
  have h3 := mul_le_mul_of_nonneg_right hg (hp.trans h1)
  unfold charge target
  rcases le_total (2*p) 1 with h|h
  · rw [min_eq_right h,demand,ite_eq_left (by linarith : p ≤ 501/1000)]
    cases k <;> norm_num [floor,den] at h3 ⊢ <;> linarith only [h1,h3,hp]
  rw [min_eq_left h,demand]
  split
  · cases k <;> norm_num [floor,den] at h3 ⊢ <;> linarith
  unfold high
  split <;> cases k <;> norm_num [floor,den,init,mid,top] at h3 ⊢ <;> linarith

theorem kind_swap (a b : ℕ) : kind a b = kind b a := by
  simp only [kind,max_comm a b,and_comm]

theorem classify {a b d : ℕ} (ha : a < 5) (hb : b < 5) (hd : 1 ≤ d)
    (da : d ≤ a) (db : d ≤ b) (overlap : a+b ≤ 5+d) (ne : d ≠ a ∨ d ≠ b) :
    (90000:ℝ) ≤ 14*14142*((prod a b d:ℝ)/10^12) ∨
    kept a b d ∧ ((kind a b).floor:ℝ)/1000000 ≤ (prod a b d:ℝ)/10^12 ∧
    (((kind a b).den:ℝ)/1000000)^2 ≤
      ((unused a:ℝ)/1000)*((unused b:ℝ)/1000)*((price a b:ℝ)/10)*((price b a:ℝ)/10) := by
  have table : ∀ i ∈ range 5, ∀ j ∈ range 5, ∀ e ∈ range 5,
      1 ≤ e → e ≤ i → e ≤ j → i+j ≤ 5+e → (e ≠ i ∨ e ≠ j) →
      90000*10^12 ≤ 14*14142*prod i j e ∨ kept i j e ∧
      (kind i j).floor*1000000 ≤ prod i j e ∧
      (kind i j).den^2 ≤ 10000*unused i*unused j*price i j*price j i := by decide +kernel
  rcases table a (mem_range.mpr ha) b (mem_range.mpr hb) d (mem_range.mpr (by omega))
    hd da db overlap ne with h|⟨h,hg,hs⟩
  · have he : (90000:ℝ)*10^12 ≤ 14*14142*prod a b d := by exact_mod_cast h
    exact Or.inl (by linarith only [he])
  have hg' : ((kind a b).floor:ℝ)*1000000 ≤ prod a b d := by exact_mod_cast hg
  have hs' : ((kind a b).den:ℝ)^2 ≤
      10000*unused a*unused b*price a b*price b a := by exact_mod_cast hs
  exact Or.inr ⟨h,by linarith only [hg'],by linarith only [hs']⟩

end
end ErdosFaudreeOrdmanRectangle.Five
