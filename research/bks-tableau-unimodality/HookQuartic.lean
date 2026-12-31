import HookCubic

/-!
# Five reciprocal hooks

After clearing the denominator the scaled coefficients are monic
quartics in 2n+s with a correction of degree at most two on each
residue class. We verify the starting interval and prove the
recurrence with the fifth difference. As in the five-cell proof
we include a short range of negative indices in the estimates.
-/

namespace HookAudit.Six

open Five (ext)

abbrev Row := ℤ × ℤ × ℤ

structure Curve where
  H : List ℕ
  scale : ℤ
  table : List Row

def Curve.s (c : Curve) : ℤ := c.H.sum

def Curve.coeff (c : Curve) (n : ℕ) : Row :=
  c.table[n % c.table.length]?.getD (0,0,0)

def Curve.value (c : Curve) (n : ℕ) : ℤ :=
  let x := 2 * (n : ℤ) + c.s
  let v := c.coeff n
  x^4 + v.1*x^2 + v.2.1*x + v.2.2

def law (p i : ℕ) (f : Seq) : Prop :=
  f (i+p+p+p+p+p) - 5*f (i+p+p+p+p) + 10*f (i+p+p+p) -
    10*f (i+p+p) + 5*f (i+p) - f i = 0

private theorem quartic (c : Curve) (i : ℕ) : law c.table.length i c.value := by
  simp only [law,Curve.value,Curve.coeff,Nat.add_mod_right,Nat.cast_add]
  ring

private theorem apply_law (c : Curve) (A : List ℕ) (i : ℕ) (lo : A.sum ≤ i) :
    law c.table.length i (factors A c.value) := by
  induction A generalizing i with
  | nil => exact quartic c i
  | cons a A ih =>
    rw [List.sum_cons] at lo
    have row := ih i (by omega)
    have col := ih (i-a) (by omega)
    let p := c.table.length
    have flip (j : ℕ) (le : a ≤ j) : j+p-a = j-a+p := by omega
    rw [factors,← factors_comm]
    change law p _ _ at row col ⊢
    simp only [law, diff, ite_eq_left (show a ≤ i by omega),
      ite_eq_left (show a ≤ i+p by omega), ite_eq_left (show a ≤ i+p+p by omega),
      ite_eq_left (show a ≤ i+p+p+p by omega),ite_eq_left (show a ≤ i+p+p+p+p by omega),
      ite_eq_left (show a ≤ i+p+p+p+p+p by omega),flip _ (show a ≤ i+p+p+p+p by omega),
      flip _ (show a ≤ i+p+p+p by omega),flip _ (show a ≤ i+p+p by omega),
      flip _ (show a ≤ i+p by omega),flip _ (show a ≤ i by omega)] at row col ⊢
    omega

def Curve.check (c : Curve) :=
  ∀ n : Fin (c.H.sum+5*c.table.length+1),
    factors c.H c.value n.val = c.scale * start n.val

instance (c : Curve) : Decidable c.check := by unfold Curve.check; infer_instance

theorem reciprocal {c : Curve} (period : 0 < c.table.length) (base : c.check) :
    factors c.H c.value = fun k => c.scale * start k := by
  suffices ∀ i, factors c.H c.value i = c.scale * start i by exact funext this
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases near : i < c.H.sum+5*c.table.length+1
    · exact base ⟨i,near⟩
    let p := c.table.length
    let j := i - 5*p
    have a (k : ℕ) (pos : 0 < k) (lt : k < i) : factors c.H c.value k = 0 := by
      rw [ih k lt,start,ite_eq_right (by omega),mul_zero]
    have h := apply_law c c.H j (by omega)
    change law p _ _ at h
    rw [law,show j+p+p+p+p+p = i by omega,a (j+p+p+p+p) (by omega) (by omega),
      a (j+p+p+p) (by omega) (by omega),a (j+p+p) (by omega) (by omega),
      a (j+p) (by omega) (by omega),a j (by omega) (by omega)] at h
    rw [start,ite_eq_right (by omega),mul_zero]
    omega

def fits (v : Row) : Prop :=
  -360 ≤ v.1 ∧ v.1 ≤ 24 ∧ -2560 ≤ v.2.1 ∧ v.2.1 ≤ 2560 ∧
    -66960 ≤ v.2.2 ∧ v.2.2 ≤ 66960

instance (v : Row) : Decidable (fits v) := by unfold fits; infer_instance

def Curve.bounds (c : Curve) : Prop :=
  13 ≤ c.s ∧ c.s ≤ 20 ∧ 0 < c.scale ∧ c.scale ≤ 276480 ∧ ∀ i ∈ c.table, fits i

instance (c : Curve) : Decidable c.bounds := by unfold Curve.bounds; infer_instance

structure Valid (c : Curve) : Prop where
  bounds : c.bounds
  hooks : ∀ i ∈ c.H, 0 < i
  denom : factors c.H c.value = fun k => c.scale * start k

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

theorem before {c : Curve} (h : Valid c) (n : ℤ) (le : n ≤ 0) :
    ext c.value n ≤ 276480 := by
  by_cases l : n < 0
  · simp [ext,l]
  have r : ∀ H : List ℕ, (∀ i ∈ H, 0 < i) → ∀ f : Seq, factors H f 0 = f 0 := by
    intro H
    induction H with
    | nil => exact fun _ _ => rfl
    | cons a H ih =>
      intro p f
      rw [factors,ih (fun i hi => p i (List.mem_cons_of_mem a hi))]
      have := p a List.mem_cons_self
      simp [diff,show ¬a ≤ 0 by omega]
  have e := r _ h.hooks c.value
  rw [h.denom] at e
  simp [start] at e
  rw [show n=0 by omega]
  simpa [ext,← e] using h.bounds.2.2.2.1

private theorem below (x : ℤ) (l : -12 ≤ x) (u : x ≤ 18) :
    x^4 - 400*x^2 - 108000 ≤ 0 ∧ 0 ≤ x^4 + 64*x^2 + 108000 := by
  have cert : ∀ t : Fin 31, let y := (t.val:ℤ)-12
      y^4 - 400*y^2 - 108000 ≤ 0 ∧ 0 ≤ y^4 + 64*y^2 + 108000 := by decide +kernel
  have a := cert ⟨(x+12).toNat,by omega⟩
  simpa only [show ((x+12).toNat:ℤ)-12=x by omega] using a

theorem envelope {c : Curve} (h : c.bounds) (n : ℤ) (lo : -12 ≤ 2*n+c.s) :
    (2*n+c.s)^4 - 400*(2*n+c.s)^2 - 108000 ≤ ext c.value n ∧
    ext c.value n ≤ (2*n+c.s)^4 + 64*(2*n+c.s)^2 + 108000 := by
  obtain ⟨hs,ht,_,_,he⟩ := h
  unfold ext
  split
  · exact below _ lo (by omega)
  have a : fits (c.coeff n.toNat) := by
    unfold Curve.coeff
    cases e : c.table[n.toNat % c.table.length]? with
    | none => decide
    | some y => exact he y (List.mem_of_getElem? e)
  obtain ⟨v,w,d,e,f,g⟩ := a
  have pos : 0 ≤ 2*n+c.s := by omega
  have err : 2560*(2*n+c.s) ≤ 40*(2*n+c.s)^2+40960 := by
    linarith only [sq_nonneg (2*n+c.s-32)]
  simp only [Curve.value,show ((n.toNat):ℤ)=n by omega]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (2*n+c.s)),
      mul_le_mul_of_nonneg_right d pos,err,f]
  · linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg (2*n+c.s)),
      mul_le_mul_of_nonneg_right e pos,err,g]

def b6 : Curve := ⟨[6,5,4,3,2],276480,
  [(0,2560,65280),(-360,-2560,-3696),(0,0,-55296),(-360,2560,-3696),
   (0,-2560,9984),(-360,0,66960),(0,2560,-24576),(-360,-2560,-3696),
   (0,0,-20736),(-360,2560,-3696),(0,-2560,30720),(-360,0,11664),
   (0,2560,9984),(-360,-2560,-3696),(0,0,-55296),(-360,2560,51600),
   (0,-2560,9984),(-360,0,11664),(0,2560,-24576),(-360,-2560,-3696),
   (0,0,34560),(-360,2560,-3696),(0,-2560,-24576),(-360,0,11664),
   (0,2560,9984),(-360,-2560,51600),(0,0,-55296),(-360,2560,-3696),
   (0,-2560,9984),(-360,0,11664),(0,2560,30720),(-360,-2560,-3696),
   (0,0,-20736),(-360,2560,-3696),(0,-2560,-24576),(-360,0,66960),
   (0,2560,9984),(-360,-2560,-3696),(0,0,-55296),(-360,2560,-3696),
   (0,-2560,65280),(-360,0,11664),(0,2560,-24576),(-360,-2560,-3696),
   (0,0,-20736),(-360,2560,51600),(0,-2560,-24576),(-360,0,11664),
   (0,2560,9984),(-360,-2560,-3696),(0,0,0),(-360,2560,-3696),
   (0,-2560,9984),(-360,0,11664),(0,2560,-24576),(-360,-2560,51600),
   (0,0,-20736),(-360,2560,-3696),(0,-2560,-24576),(-360,0,11664)]⟩

private theorem check6 : b6.check := by decide +kernel

theorem certified6 : Valid b6 :=
  ⟨by decide,by decide,reciprocal (by decide) check6⟩

def b51 : Curve := ⟨[6,4,3,2,1],55296,
  [(-96,512,6144),(-168,0,4752),(-96,-512,-768),(-168,512,1680),
   (-96,0,0),(-168,-512,1680),(-96,512,-768),(-168,0,4752),
   (-96,-512,6144),(-168,512,1680),(-96,0,-6912),(-168,-512,1680)]⟩

private theorem check51 : b51.check := by decide +kernel

theorem certified51 : Valid b51 :=
  ⟨by decide,by decide,reciprocal (by decide) check51⟩

def b42 : Curve := ⟨[5,4,2,2,1],30720,
  [(-40,0,144),(-160,0,6144),(-40,0,144),(-160,0,-3840),
   (-40,0,144),(-160,0,6144),(-40,0,144),(-160,0,2304),
   (-40,0,-6000),(-160,0,6144),(-40,0,144),(-160,0,2304),
   (-40,0,144),(-160,0,0),(-40,0,144),(-160,0,2304),
   (-40,0,144),(-160,0,6144),(-40,0,-6000),(-160,0,2304)]⟩

private theorem check42 : b42.check := by decide +kernel

theorem certified42 : Valid b42 :=
  ⟨by decide,by decide,reciprocal (by decide) check42⟩

def b411 : Curve := ⟨[6,3,2,2,1],27648,
  [(-72,256,-240),(-144,-256,3072),(-72,0,1296),(-144,256,3072),
   (-72,-256,-240),(-144,0,0)]⟩

private theorem check411 : b411.check := by decide +kernel

theorem certified411 : Valid b411 :=
  ⟨by decide,by decide,reciprocal (by decide) check411⟩

def b33 : Curve := ⟨[4,3,3,2,2],55296,
  [(24,1024,-2160),(-192,-1024,0),(24,0,-2160),(-192,1024,6912),
   (24,-1024,-2160),(-192,0,0),(24,1024,-2160),(-192,-1024,6912),
   (24,0,-2160),(-192,1024,0),(24,-1024,-2160),(-192,0,6912)]⟩

private theorem check33 : b33.check := by decide +kernel

theorem certified33 : Valid b33 :=
  ⟨by decide,by decide,reciprocal (by decide) check33⟩

def b321 : Curve := ⟨[5,3,3,1,1],17280,
  [(-90,320,-231),(-90,0,4185),(-90,-320,-231),(-90,320,-231),
   (-90,0,729),(-90,-320,-231),(-90,320,3225),(-90,0,729),
   (-90,-320,-231),(-90,320,-231),(-90,0,729),(-90,-320,3225),
   (-90,320,-231),(-90,0,729),(-90,-320,-231)]⟩

private theorem check321 : b321.check := by decide +kernel

theorem certified321 : Valid b321 :=
  ⟨by decide,by decide,reciprocal (by decide) check321⟩

end HookAudit.Six
