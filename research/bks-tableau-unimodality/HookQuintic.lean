import HookWave

/-!
# Bounding the periodic error

On each residue class write the correction as a*x²+b*x+d. Absorb
the linear term into 2400*x²+b²/9600. We use the same bounds for
the zero extension just below the origin and check those cases directly.
-/

namespace HookAudit.Seven
open Five (ext)

def Curve.fits (c : Curve) (v : Row) : Prop :=
  2400-c.B ≤ v.1 ∧ v.1 ≤ c.B-2400 ∧
    v.2.1^2-9600*v.2.2 ≤ 9600*c.E ∧ v.2.1^2+9600*v.2.2 ≤ 9600*c.E

instance (c : Curve) (v : Row) : Decidable (c.fits v) := by
  unfold Curve.fits
  infer_instance

def Curve.lower (c : Curve) (x : ℤ) : ℤ := c.main x - c.B*x^2 - c.E

def Curve.upper (c : Curve) (x : ℤ) : ℤ := c.main x + c.B*x^2 + c.E

def Curve.bounds (c : Curve) : Prop :=
  17 ≤ c.s ∧ c.s ≤ 27 ∧ 0 < c.scale ∧
  c.value 0 ≤ 60000000 ∧ c.value 1 ≤ 60000000 ∧
  0 < c.period ∧ (∀ w ∈ c.waves, w.length ∣ c.period) ∧
  (∀ i : Fin c.period, c.fits (coeff c.waves i.val)) ∧
  ∀ i : Fin 48, let x := (i.val:ℤ)-22
    x ≤ c.s-2 → c.lower x ≤ 0 ∧ 0 ≤ c.upper x

instance (c : Curve) : Decidable c.bounds := by unfold Curve.bounds; infer_instance

structure Valid (c : Curve) : Prop where
  bounds : c.bounds
  hooks : ∀ i ∈ c.H, 0 < i
  denom : factors c.H c.value = fun i => c.scale * start i

theorem nonneg {c : Curve} (h : Valid c) (n : ℤ) : 0 ≤ ext c.value n := by
  have a : ∀ i, 0 ≤ factors c.H c.value i := by
    intro i
    rw [h.denom]
    have := h.bounds.2.2.1
    simp only [start]
    split <;> simp; omega
  unfold ext
  split
  · exact le_rfl
  exact Five.positive_of_factors _ h.hooks _ a _

theorem before {c : Curve} (h : c.bounds) (n : ℤ) (le : n ≤ 1) :
    ext c.value n ≤ 60000000 := by
  by_cases l : n < 0
  · simp [ext,l]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · simpa [ext] using h.2.2.2.1
  · simpa [ext] using h.2.2.2.2.1

private theorem periodic (ws : List Wave) (n p : ℕ) (h : ∀ w ∈ ws, w.length ∣ p) :
    coeff ws (n % p) = coeff ws n := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e := ih fun v hv => h v (List.mem_cons_of_mem w hv)
    simp only [coeff,e,atWave,Nat.mod_mod_of_dvd n (h w List.mem_cons_self)]

private theorem absorb {c : Curve} {v : Row} (h : c.fits v) (x : ℤ) :
    c.lower x ≤ c.main x + quad v x ∧ c.main x + quad v x ≤ c.upper x := by
  obtain ⟨a,b,d,e⟩ := h
  unfold Curve.lower Curve.upper quad
  constructor
  · linarith only [d,mul_le_mul_of_nonneg_right a (sq_nonneg x),sq_nonneg (4800*x+v.2.1)]
  · linarith only [e,mul_le_mul_of_nonneg_right b (sq_nonneg x),sq_nonneg (4800*x-v.2.1)]

theorem envelope {c : Curve} (h : c.bounds) (n : ℤ) (lo : -22 ≤ 2*n+c.s) :
    c.lower (2*n+c.s) ≤ ext c.value n ∧ ext c.value n ≤ c.upper (2*n+c.s) := by
  obtain ⟨_,hi,_,_,_,pos,hp,fit,base⟩ := h
  unfold ext
  split
  · let x := 2*n+c.s
    have e := base ⟨(x+22).toNat,by unfold x; omega⟩
    have t : ((x+22).toNat:ℤ)-22 = x := by unfold x; omega
    simp only [t] at e
    exact e (by unfold x; omega)
  have r := fit ⟨n.toNat % c.period,Nat.mod_lt _ pos⟩
  change c.fits (coeff c.waves (n.toNat % c.period)) at r
  rw [periodic c.waves _ _ hp] at r
  simp only [Curve.value,Curve.top,Curve.correction,show ((n.toNat):ℤ)=n by omega]
  exact absorb r _

end HookAudit.Seven
