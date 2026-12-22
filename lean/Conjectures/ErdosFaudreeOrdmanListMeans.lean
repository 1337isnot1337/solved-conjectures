import Conjectures.ErdosFaudreeOrdmanDual

/-! Average the profile constraint over lists with prescribed mean
occupancies. For a group of types use an integer number of independent
draws, then interpolate between the two neighboring lengths. -/

namespace ErdosFaudreeOrdmanRectangle.Matching
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {Y : I → I → ℝ} {S : C → Finset I}
  {s : Finset I} {v u : I → ℝ} {a d : ℝ}

def Clique (S : C → Finset I) (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∈ s, meet S i j

structure On (s : Finset I) (v : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ v i
  mem : ∀ i, 0 < v i → i ∈ s

structure Law (s : Finset I) (u : I → ℝ) : Prop extends On s u where
  one : ∑ i, u i = 1

theorem bleft (Y : I → I → ℝ) (x y z : I → ℝ) :
    bilinear (x+y) Y z = bilinear x Y z + bilinear y Y z := by
  simp only [bilinear,Pi.add_apply,add_mul,sum_add_distrib]

theorem bright (Y : I → I → ℝ) (x y z : I → ℝ) :
    bilinear x Y (y+z) = bilinear x Y y + bilinear x Y z := by
  simp only [bilinear,Pi.add_apply,add_mul,sum_add_distrib,mul_add]

theorem bscale (a : ℝ) (x : I → ℝ) (Y : I → I → ℝ) (y : I → ℝ) :
    bilinear (a • x) Y y = a * bilinear x Y y := by
  simp only [bilinear,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem bscale' (a : ℝ) (x : I → ℝ) (Y : I → I → ℝ) (y : I → ℝ) :
    bilinear x Y (a • y) = a * bilinear x Y y := by
  simp only [bilinear,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bmass (x : I → ℝ) (Y : I → I → ℝ) (y : I → ℝ) :
    bilinear x Y y = ∑ i, x i * mass Y y i := by
  unfold bilinear mass
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (sum_congr rfl fun _ _ => mul_comm _ _)

def base (Y : I → I → ℝ) {n : ℕ} (f : Fin n → I) :=
  ∑ i, ((∑ j, Y (f i) (f j)) - Y (f i) (f i))

def cross (Y : I → I → ℝ) {n : ℕ} (f : Fin n → I) (v : I → ℝ) :=
  ∑ i, mass Y v (f i)

def Valid (s : Finset I) (Y : I → I → ℝ) (v : I → ℝ) (d : ℝ) :=
  ∀ (n : ℕ) (f : Fin n → I), (∀ i, f i ∈ s) →
    base Y f + 2 * cross Y f v + d ≤ 2

theorem start (h : Dual S Y) (cl : Clique S s) : Valid s Y 0 0 := by
  intro n f hf
  simpa [base,cross,mass] using h.profile (Fin n) f (fun i j _ => cl _ (hf i) _ (hf j))

theorem Valid.empty (h : Valid s Y v d) : d ≤ 2 := by
  simpa [base,cross] using h 0 Fin.elim0 (fun i => i.elim0)

private theorem cross_add {n : ℕ} (f : Fin n → I) (Y : I → I → ℝ) (x y : I → ℝ) :
    cross Y f (x+y) = cross Y f x + cross Y f y := by
  simp only [cross,mass,Pi.add_apply,mul_add,sum_add_distrib]

private theorem cross_scale {n : ℕ} (f : Fin n → I) (Y : I → I → ℝ) (a : ℝ) (x : I → ℝ) :
    cross Y f (a • x) = a * cross Y f x := by
  simp only [cross,mass,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype I] in
private theorem base_cons {n : ℕ} (f : Fin n → I) (i : I) (hs : ∀ i j, Y i j = Y j i) :
    base Y (Fin.cons i f) = base Y f + 2 * ∑ t, Y (f t) i := by
  have eq : ∑ t, Y i (f t) = ∑ t, Y (f t) i := sum_congr rfl fun _ _ => hs _ _
  simp only [base,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    sum_sub_distrib,sum_add_distrib,eq]
  ring

theorem Valid.step (h : Valid s Y v d) (hs : ∀ i j, Y i j = Y j i) (hu : Law s u) :
    Valid s Y (v+u) (d + 2*bilinear u Y v) := by
  intro n f hf
  let F (i : I) := ∑ t, Y (f t) i
  let k := base Y f + 2 * cross Y f v + d
  have hi (i : I) (hp : 0 < u i) : k + 2*(F i + mass Y v i) ≤ 2 := by
    have hh := h (n+1) (Fin.cons i f) (by
      intro t
      refine Fin.cases ?_ (fun j => ?_) t
      · exact hu.mem i hp
      exact hf j)
    rw [base_cons f i hs,show cross Y (Fin.cons i f) v = mass Y v i + cross Y f v by
      simp only [cross,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]] at hh
    unfold k F
    linarith
  have avg : (∑ i, u i * (k + 2*(F i + mass Y v i))) ≤ ∑ i, u i * 2 := by
    apply sum_le_sum
    intro i _
    rcases (hu.nn i).eq_or_lt with he|hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hi i hp) hp.le
  have eq : ∑ i, u i * F i = cross Y f u := by
    simp only [F,cross,mass,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  simp only [mul_add,sum_add_distrib,← sum_mul,hu.one,one_mul,
    mul_left_comm (u _) (2:ℝ),← mul_sum,eq] at avg
  rw [cross_add,bmass]
  unfold k at avg
  linarith

theorem Valid.repeat (h : Valid s Y v d) (hs : ∀ i j, Y i j = Y j i) (hu : Law s u) (n : ℕ) :
    Valid s Y (v+(n:ℝ) • u)
      (d + 2*n*bilinear u Y v + n*((n:ℝ)-1)*bilinear u Y u) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h' := ih.step hs hu
    rw [bright,bscale'] at h'
    rw [Nat.cast_succ,add_smul,one_smul,← add_assoc v]
    convert h' using 1
    ring

theorem Law.nonpos (hu : Law s u) (h : Dual S Y) (cl : Clique S s) :
    bilinear u Y u ≤ 0 := by
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / bilinear u Y u)
  have hn' := (div_lt_iff₀ hp).mp hn
  have hh := ((start h cl).repeat h.sym hu (n+1)).empty
  have hz : bilinear u Y 0 = 0 := by simp [bilinear]
  rw [hz,Nat.cast_succ] at hh
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) hp.le]

def gain (a : ℝ) := a - (a - ⌊a⌋₊) * (1 - (a - ⌊a⌋₊))

theorem gain_nn (a : ℝ) : 0 ≤ gain a := by
  unfold gain
  nlinarith [sq_nonneg (a-(⌊a⌋₊:ℝ)),Nat.cast_nonneg (α:=ℝ) ⌊a⌋₊]

theorem Valid.interpolate (h : Valid s Y v d) (hs : ∀ i j, Y i j = Y j i)
    (hu : Law s u) (ha : 0 ≤ a) :
    Valid s Y (v+a • u)
      (d + 2*a*bilinear u Y v + (a^2-gain a)*bilinear u Y u) := by
  intro n f hf
  let k := ⌊a⌋₊
  have h₀ := h.repeat hs hu k n f hf
  have h₁ := h.repeat hs hu (k+1) n f hf
  rw [cross_add,cross_scale] at h₀ h₁ ⊢
  rw [Nat.cast_succ] at h₁
  have h' := add_le_add (mul_le_mul_of_nonneg_left h₀
    (sub_nonneg.mpr (Nat.lt_floor_add_one a).le))
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (Nat.floor_le ha)))
  unfold gain
  unfold k at h'
  linarith only [h']

/-- The correction beyond the quadratic form is additive across groups. -/
def Realized (s : Finset I) (Y : I → I → ℝ) (v : I → ℝ) (r : ℝ) :=
  Valid s Y v (bilinear v Y v + r)

theorem realized_zero (h : Dual S Y) (cl : Clique S s) : Realized s Y 0 0 := by
  simpa [Realized,bilinear] using start h cl

theorem Realized.append {r : ℝ} (h : Realized s Y v r)
    (hs : ∀ i j, Y i j = Y j i) (hu : Law s u) (ha : 0 ≤ a) :
    Realized s Y (v+a • u) (r - gain a * bilinear u Y u) := by
  have h' := Valid.interpolate h hs hu ha
  unfold Realized
  rw [bleft,bright,bright,bscale,bscale',bscale',bscale,transpose hs v u]
  convert h' using 1
  ring

def norm (v : I → ℝ) (i : I) := v i / ∑ j, v j

theorem On.total (hv : On s v) : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => hv.nn i

theorem On.recover (hv : On s v) : (∑ i, v i) • norm v = v := by
  ext i
  have hh : v i ≤ ∑ j, v j := single_le_sum (fun j _ => hv.nn j) (mem_univ i)
  rw [Pi.smul_apply,smul_eq_mul,norm]
  rcases hv.total.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact (hv.nn i).antisymm (hh.trans_eq h.symm)
  exact mul_div_cancel₀ _ h.ne'

theorem On.norm_law (hv : On s v) : Law s (norm v) ∨ norm v = 0 := by
  rcases hv.total.eq_or_lt with h|h
  · exact Or.inr (funext fun i => by simp [norm,← h])
  left
  refine ⟨⟨fun i => div_nonneg (hv.nn i) h.le,fun i hi => hv.mem i
    ((div_pos_iff_of_pos_right h).mp hi)⟩,?_⟩
  unfold norm
  rw [← sum_div,div_self h.ne']

theorem On.nonpos (hv : On s v) (h : Dual S Y) (cl : Clique S s) : bilinear v Y v ≤ 0 := by
  have hh : bilinear (norm v) Y (norm v) ≤ 0 := by
    rcases hv.norm_law with hh|hh
    · exact hh.nonpos h cl
    simp [hh,bilinear]
  have hz := mul_nonpos_of_nonneg_of_nonpos hv.total
    (mul_nonpos_of_nonneg_of_nonpos hv.total hh)
  rwa [← bscale',← bscale,hv.recover] at hz

theorem Realized.group {r : ℝ} (h : Realized s Y v r)
    (hs : ∀ i j, Y i j = Y j i) (hu : On s u) (ha : 0 ≤ a) :
    Realized s Y (v+a • u)
      (r - gain (a * ∑ i, u i) * bilinear (norm u) Y (norm u)) := by
  rcases hu.norm_law with hh|hh
  · have h' := h.append hs hh (mul_nonneg ha hu.total)
    rwa [mul_smul,hu.recover] at h'
  have he := hu.recover
  rw [hh,smul_zero] at he
  rw [hh,← he]
  simpa [bilinear] using h

theorem Realized.free {r : ℝ} (hv : Realized s Y v r) (h : Dual S Y)
    (cl : Clique S s) (hu : On s u) (ha : 0 ≤ a) :
    Realized s Y (v+a • u) r := by
  have hn : bilinear (norm u) Y (norm u) ≤ 0 := by
    rcases hu.norm_law with hh|hh
    · exact hh.nonpos h cl
    simp [hh,bilinear]
  intro n f hf
  have hh := hv.group h.sym hu ha n f hf
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (gain_nn (a * ∑ i, u i)) hn]

end
end ErdosFaudreeOrdmanRectangle.Matching
