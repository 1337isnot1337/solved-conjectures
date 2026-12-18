module

public import Conjectures.MajorityRegular.ProfileGrid

/-!
# A comparison of two exact-count functionals
-/

@[expose] public section

/-! The arithmetic comparison, as a linear inequality on arrays of real numbers. -/
namespace RegularMajority.Paired.Counts
noncomputable section
open Finset
abbrev Profile := ℕ → ℕ → ℕ → ℝ

def dot (p : Cube) (f : Profile) :=
  ∑ i ∈ range 77, ∑ j ∈ range 77, ∑ k ∈ range 77, (p i j k : ℝ) * f i j k

def rot (p : Cube) (i j k : ℕ) := p j i k

def band (p : Cube) (n : ℕ) := ∀ i j k, p i j k ≠ 0 → i+j+k ≤ n

def lower (f g : Profile) (n : ℕ) := ∀ i j k, i+j+k ≤ n → f i j k ≤ g i j k

theorem push_sum (a : ℕ → ℕ) (b : ℕ → ℝ) (ha : a 76 = 0) :
    (∑ i ∈ range 77, ((if i = 0 then 0 else a (i-1) : ℕ) : ℝ) * b i) =
      ∑ i ∈ range 77, (a i : ℝ) * b (i+1) := by
  conv_lhs => rw [sum_range_succ']
  conv_rhs => rw [sum_range_succ]
  simp [ha]

theorem push_x {p : Cube} (f : Profile) (hp : band p 75) :
    dot (pushX p) f = dot p (fun i j k => f (i+1) j k) := by
  unfold dot pushX
  rw [sum_comm, sum_comm (s := range 77) (t := range 77) (f := fun i j =>
    ∑ k ∈ range 77, (p i j k : ℝ) * f (i+1) j k)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm, sum_comm (f := fun i k => (p i j k : ℝ) * f (i+1) j k)]
  apply sum_congr rfl
  intro k _
  exact push_sum (fun i => p i j k) (fun i => f i j k) (by
    by_contra e
    have := hp 76 j k e
    omega)

theorem push_y {p : Cube} (f : Profile) (hp : band p 75) :
    dot (pushY p) f = dot p (fun i j k => f i (j+1) k) := by
  unfold dot pushY
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_comm (f := fun j k => (p i j k : ℝ) * f i (j+1) k)]
  apply sum_congr rfl
  intro k _
  exact push_sum (fun j => p i j k) (fun j => f i j k) (by
    by_contra e
    have := hp i 76 k e
    omega)

theorem push_z {p : Cube} (f : Profile) (hp : band p 75) :
    dot (pushZ p) f = dot p (fun i j k => f i j (k+1)) := by
  unfold dot pushZ
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact push_sum (p i j) (f i j) (by
    by_contra e
    have := hp i j 76 e
    omega)

lemma band.weaker {p : Cube} {n m : ℕ} (h : band p n) (e : n ≤ m) : band p m :=
  fun i j k hp => (h i j k hp).trans e
lemma band.py {p : Cube} {n : ℕ} (h : band p n) : band (pushY p) (n+1) := by
  intro i j k hn
  unfold pushY at hn
  split at hn
  · contradiction
  have := h i (j-1) k hn
  omega
lemma band.pz {p : Cube} {n : ℕ} (h : band p n) : band (pushZ p) (n+1) := by
  intro i j k hn
  unfold pushZ at hn
  split at hn
  · contradiction
  have := h i j (k-1) hn
  omega

theorem dot_mono {p : Cube} {f g : Profile} {n : ℕ} (hp : band p n) (h : lower f g n) :
    dot p f ≤ dot p g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro k _
  by_cases e : p i j k = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (h i j k (hp i j k e)) (Nat.cast_nonneg _)

theorem dot_add (p q : Cube) (f : Profile) :
    dot (fun i j k => p i j k + q i j k) f = dot p f + dot q f := by
  simp only [dot,Nat.cast_add,add_mul,sum_add_distrib]

theorem dot_times (r : ℕ) (p : Cube) (f : Profile) :
    dot (fun i j k => r * p i j k) f = r * dot p f := by
  simp only [dot,Nat.cast_mul,mul_assoc,mul_sum]

theorem dot_sum (p : Cube) (f g : Profile) :
    dot p (fun i j k => f i j k + g i j k) = dot p f + dot p g := by
  simp only [dot,mul_add,sum_add_distrib]

theorem data_band (r a : ℕ) : band (data r a) (76-r) := by
  intro i j k h
  unfold data at h
  split at h
  · omega
  contradiction

theorem inner_band : band interior 73 := by
  intro i j k h
  unfold interior at h
  split at h
  · assumption
  contradiction

structure Positive (f : Profile) : Prop where
  x : lower (fun i j k => f (i+1) j k) f 75
  y : lower (fun i j k => f i (j+1) k) f 75
  z : lower (fun i j k => f i j (k+1)) f 75
  xy : lower (fun i j k => f (i+1) j k + f i (j+1) k) (fun i j k => f i j k + f (i+1) (j+1) k) 74
  xz : lower (fun i j k => f (i+1) j k + f i j (k+1)) (fun i j k => f i j k + f (i+1) j (k+1)) 74
  yz : lower (fun i j k => f i (j+1) k + f i j (k+1)) (fun i j k => f i j k + f i (j+1) (k+1)) 74
  xyz : lower (fun i j k => f (i+1) j k + f i (j+1) k + f i j (k+1) + f (i+1) (j+1) (k+1))
    (fun i j k => f (i+1) (j+1) k + f (i+1) j (k+1) + f i (j+1) (k+1) + f i j k) 73

set_option maxHeartbeats 2000000
theorem compare {f : Profile} (h : Positive f) (e : dot demand f ≤ dot supply f + dot lost f) :
    den * (vol : ℝ) * (dot goal f + dot (rot goal) f) ≤
      two * (dot pos f - dot neg f) + dot lost f := by
  have a := dot_mono (data_band 1 0) h.x
  have b := dot_mono (data_band 1 1) h.y
  have c := dot_mono (data_band 1 2) h.z
  have d := dot_mono (data_band 2 0) h.xy
  have u := dot_mono (data_band 2 1) h.xz
  have v := dot_mono (data_band 2 2) h.yz
  have w := dot_mono inner_band h.xyz
  simp only [dot_sum] at d u v w
  unfold demand supply plus minus at e
  simp only [dot_add,dot_times,Nat.cast_mul] at e
  have idb (r : ℕ) (a : ℕ) (hr : 1 ≤ r) : band (data r a) 75 :=
    (data_band r a).weaker (by omega)
  have p2 (i : ℕ) := (data_band 2 i).py
  have q2 (i : ℕ) := (data_band 2 i).pz
  have ib : band interior 75 := inner_band.weaker (by decide)
  have iy : band (pushY interior) 75 := inner_band.py.weaker (by decide)
  have iz : band (pushZ interior) 75 := inner_band.pz.weaker (by decide)
  have iyz : band (pushY (pushZ interior)) 75 := inner_band.pz.py
  have id1 (i : ℕ) := idb 1 i le_rfl
  have id2 (i : ℕ) := idb 2 i (by decide)
  simp only [push_x _ (id1 _),push_y _ (id1 _),push_z _ (id1 _),
    push_x _ (id2 _),push_y _ (id2 _),push_z _ (id2 _),push_x _ (p2 _),push_x _ (q2 _),
    push_y _ (q2 _),push_x _ ib,push_y _ ib,push_z _ ib,push_x _ iy,push_x _ iz,push_y _ iz,
    push_x _ iyz] at e
  unfold rot
  have g := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add a b) (add_le_add c d)) (add_le_add (add_le_add u v) w))
      (Nat.cast_nonneg two (α := ℝ))
  linarith only [e,g]

end
end RegularMajority.Paired.Counts

namespace RegularMajority.Paired.Counts
open Finset
noncomputable section

set_option maxHeartbeats 4000000 in
lemma small_table : checkBelow (fun n => decide (Encoding.level n = 0)) 62 := by
  decide +kernel

lemma small_inner {i j k : ℕ} (h : i+j+k < 62) : interior i j k = 0 := by
  have he : Encoding.level (i+j+k) = 0 := of_decide_eq_true (checked small_table h)
  simp [interior,he,Encoding.unpack]

lemma small_lost {i j k : ℕ} (h : i+j+k < 62) : lost i j k = 0 := by
  have so (d x y z : ℕ) (hd : d ≤ 14) (hn : x+y+z < 62) : ox d x y z = 0 := by
    have hi : d < 76-d+d-(x+y+z) := by omega
    simp [ox,one,Nat.choose_eq_zero_of_lt hi]
  have sb (d x y z : ℕ) (hd : d ≤ 14) (hn : x+y+z < 62) : bx d x y z = 0 := by
    have hi : d < 76-d+d-(x+y+z) := by omega
    simp [bx,both,Nat.choose_eq_zero_of_lt hi]
  have low (x y z : ℕ) (hx : x+y+z < 62) (a : ℕ) :
      data 1 a x y z = 0 ∧ data 2 a x y z = 0 := by
    simp [data,show x+y+z+1 ≠ 76 by omega,show x+y+z+2 ≠ 76 by omega]
  have ne : neg i j k = 0 := by
    simp (disch := omega) only [neg,oz,oy,by',so,sb,mul_zero,add_zero]
  have he : demand i j k = 0 := by
    simp (disch := omega) only [demand,goal,ite_eq_right (show ¬(i=38 ∧ j+k=38) by omega),
      ite_eq_right (show ¬(j=38 ∧ i+k=38) by omega),ne,minus,pushX,pushY,pushZ,
      small_inner,(low _ _ _ _ _).1,(low _ _ _ _ _).2,ite_self,mul_zero,add_zero]
  simp [lost,he]

lemma tsum_spec (a : ℕ → ℕ) (n : ℕ) : tsum a n = ∑ i ∈ range n, a i := by
  induction n with
  | zero => simp [tsum]
  | succ n ih => rw [tsum,ih,sum_range_succ]

def onPlane (n i j k : ℕ) : ℕ := if i+j+k = n then lost i j k else 0

lemma plane_sum (n : ℕ) (hn : n ≤ 76) :
    (∑ i ∈ range 77, ∑ j ∈ range 77, ∑ k ∈ range 77, onPlane n i j k) = slice n := by
  simp only [slice,tsum_spec]
  rw [← sum_subset (s₁ := range (n+1)) (s₂ := range 77)
    (range_mono (show n+1 ≤ 77 by omega))]
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [← sum_subset (s₁ := range (n-i+1)) (s₂ := range 77)
      (range_mono (show n-i+1 ≤ 77 by omega))]
    · apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [sum_eq_single_of_mem (n-i-j) (mem_range.mpr (by omega))]
      · simp [onPlane,show i+j+(n-i-j) = n by omega]
      · intro k _ hk
        simp [onPlane,show i+j+k ≠ n by omega]
    · intro j _ hj
      rw [mem_range] at hj
      apply sum_eq_zero
      intro k _
      simp [onPlane,show i+j+k ≠ n by omega]
  · intro i _ hi
    rw [mem_range] at hi
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k _
    simp [onPlane,show i+j+k ≠ n by omega]

lemma lost_le {f : Profile} {z : ℝ} (hz : 0 ≤ z) (hnn : ∀ i j k, 0 ≤ f i j k) (hf : ∀ i j k, f i j k ≤ 400*z)
    (hzero : ∀ i j k, 76 < i+j+k → f i j k = 0) :
    dot lost f ≤ (tsum (fun i => slice (62+i)) 15 : ℝ) * (400*z) := by
  have t : tsum (fun i => slice (62+i)) 15 =
      ∑ i ∈ range 77, ∑ j ∈ range 77, ∑ k ∈ range 77,
        ∑ r ∈ range 15, onPlane (62+r) i j k := by
    rw [tsum_spec]
    conv_rhs =>
      enter [2,i,2,j]
      rw [sum_comm]
    conv_rhs =>
      enter [2,i]
      rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun r hr => (plane_sum _ (by rw [mem_range] at hr; omega)).symm
  rw [t]
  simp only [dot,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro k _
  by_cases h : 62 ≤ i+j+k ∧ i+j+k ≤ 76
  · rw [← sum_mul]
    apply mul_le_mul _ (hf i j k) _ _
    · have he := single_le_sum (f := fun r => (onPlane (62+r) i j k : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (show i+j+k-62 < 15 by omega))
      have e : onPlane (62+(i+j+k-62)) i j k = lost i j k := ite_eq_left (by omega)
      rwa [e] at he
    · exact hnn i j k
    · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have he : lost i j k = 0 ∨ f i j k = 0 := by
    rcases le_or_gt 62 (i+j+k) with a|a
    · exact Or.inr (hzero _ _ _ (by omega))
    exact Or.inl (small_lost a)
  refine le_trans (b := 0) ?_ (sum_nonneg (fun _ _ => by positivity))
  rcases he with he|he <;> simp [he]

def ready (f : Profile) (z : ℝ) : Prop :=
  Positive f ∧ (∀ i j k, 0 ≤ f i j k) ∧ (∀ i j k, f i j k ≤ 400*z) ∧
    (∀ i j k, 76 < i+j+k → f i j k = 0)

def fee (n : ℕ) : ℝ := if n = 1 then 10264 / 10000 else 105 / 100

def step (f : Profile) (z : ℝ) (a : ℕ) (p : ℕ → Cube) : Prop :=
  ∀ d : ℕ, d < 76 → z ≤ dot (p d) f ∧ dot (p (d+1)) f ≤ fee a * dot (p d) f

set_option maxHeartbeats 2000000
theorem estimate {f : Profile} {z : ℝ} (hx : step f z 1 ox) (hy : step f z 1 oy)
    (ht : step f z 1 oz) (ha : step f z 2 bx) (hb : step f z 2 by')
    (he : dot (bx 0) f = z) (hz : 0 ≤ z) :
    dot pos f - dot neg f ≤ (2 * (den : ℝ) * (22962/10000)) * z := by
  have x := hx 11 (by decide)
  have y := hy 11 (by decide)
  have t := ht 0 (by decide)
  have u := ht 3 (by decide)
  have v := ht 4 (by decide)
  have a := ha 10 (by decide)
  have b := ha 11 (by decide)
  have c := ha 13 (by decide)
  have d := hb 10 (by decide)
  have e := hb 11 (by decide)
  have g := hb 13 (by decide)
  norm_num only [fee,show (1:ℕ) = 1 by rfl, show (2:ℕ) ≠ 1 by decide,ite_false,ite_true,
    Nat.reduceAdd] at x y t u v a b c d e g
  unfold pos neg
  simp only [dot_add,dot_times,den,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [x.1,x.2,y.1,y.2,t.1,t.2,u.1,u.2,v.1,v.2,a.2,b.2,c.2,d.2,e.2,g.2,he,hz]

theorem paired_dual {f : Profile} {z : ℝ}
    (cert : tsum (fun i => slice (62+i)) 15 * 10^6 ≤ 4 * two * vol * den)
    (hf : ready f z) (hz : 0 ≤ z) (he : dot (bx 0) f = vol * z)
    (hx : step f (vol*z) 1 ox) (hy : step f (vol*z) 1 oy) (ht : step f (vol*z) 1 oz)
    (ha : step f (vol*z) 2 bx) (hb : step f (vol*z) 2 by') :
    dot goal f + dot (rot goal) f ≤ 2 * (two : ℝ) * (2297/1000) * z := by
  obtain ⟨hp,hn,hm,hz'⟩ := hf
  have le : dot demand f ≤ dot supply f + dot lost f := by
    simp only [dot,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro k _
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hn i j k)
    exact_mod_cast (show demand i j k ≤ supply i j k + lost i j k by unfold lost; omega)
  have h₁ := RegularMajority.Paired.Counts.compare hp le
  have h₂ := mul_le_mul_of_nonneg_left (estimate hx hy ht ha hb he (by positivity))
    (Nat.cast_nonneg two (α := ℝ))
  have h₃ := lost_le hz hn hm hz'
  have e := Nat.cast_le (α := ℝ) |>.mpr cert
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  have h₄ := mul_le_mul_of_nonneg_right e hz
  have p : (0:ℝ) < den * (vol : ℝ) := by norm_num [den,vol]
  apply le_of_mul_le_mul_left _ p
  linarith only [h₁,h₂,h₃,h₄]
end
end RegularMajority.Paired.Counts
