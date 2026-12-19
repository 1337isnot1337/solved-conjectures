import Conjectures.FastJLExtend

/-! Polarization and extension of an energy bound on a finite bank of test vectors. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {S : Finset (V I)}
  {k : ℕ} {u : ℝ} {F : Lin I J} {x y : V I}

def diff (F : Lin I J) (x y : V I) := ip (F x) (F y) - ip x y

def form (F : Lin I J) (x : V I) : V I →ₗ[ℝ] ℝ where
  toFun := diff F x
  map_add' y z := by simp [diff,ip_add']; ring
  map_smul' r y := by simp [diff,ip_smul',mul_sub]

theorem represented (f : V I →ₗ[ℝ] ℝ) : ∃ v : V I, ∀ y : V I, ip v y = f y := by
  let e (i : I) : V I := Pi.single i 1
  refine ⟨fun i => f (e i),?_⟩
  intro y
  have eq : ∑ i, y i • e i = y := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply]
  calc
    _ = f (∑ i, y i • e i) := by simp [ip,map_sum,mul_comm]
    _ = _ := by rw [eq]

theorem Net.linear (net : Net k S) (hu : 0 ≤ u) (f : V I →ₗ[ℝ] ℝ)
    (h : ∀ z ∈ S, |f z| ≤ u) (hy : Ball k y) : |f y| ≤ 2*u := by
  obtain ⟨v,hv⟩ := represented f
  rw [← hv y]
  exact (net.cap hu fun z hz => (congrArg abs (hv z)).le.trans (h _ hz)).test hy

theorem diff_comm (F : Lin I J) (x y : V I) : diff F x y = diff F y x := by
  rw [diff,diff,ip_comm (F x),ip_comm x]

theorem Net.diagonal (net : Net k S) (hu : 0 ≤ u)
    (h : ∀ a ∈ S, ∀ b ∈ S, |diff F a b| ≤ u) (hx : Ball k x) :
    |en (F x)-en x| ≤ 4*u := by
  have ht (z : V I) (hz : z ∈ S) : |form F x z| ≤ 2*u := by
    change |diff F x z| ≤ _
    rw [diff_comm]
    exact net.linear hu (form F z) (h z hz) hx
  have hh := net.linear (by positivity) (form F x) ht hx
  change |diff F x x| ≤ _ at hh
  simpa [diff,show 2*(2*u) = 4*u by ring] using hh

theorem preserves_abs (x : V I) (y : V J) (u : ℝ) :
    Preserves u x y ↔ |en y - en x| ≤ u*en x := by
  rw [Preserves,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem polar (hu : 0 ≤ u) (hx : len x ≤ 1) (hy : len y ≤ 1)
    (h₁ : Preserves u (x+y) (F (x+y))) (h₂ : Preserves u (x-y) (F (x-y))) :
    |diff F x y| ≤ u := by
  rw [preserves_abs,abs_le] at h₁ h₂
  have em (I : Type) [Fintype I] (a b : V I) : en (a-b) = en a + en b - 2*ip a b := by
    rw [← ip_self,ip_sub,ip_comm a,ip_comm b,ip_sub,ip_sub,ip_self,ip_self,ip_comm b]
    ring
  rw [map_add,en_add,en_add] at h₁
  rw [map_sub,em,em] at h₂
  have h₃ := mul_le_of_le_one_right hu (unit_en hx)
  have h₄ := mul_le_of_le_one_right hu (unit_en hy)
  rw [diff,abs_le]
  constructor <;> linarith

end
end FastJL
