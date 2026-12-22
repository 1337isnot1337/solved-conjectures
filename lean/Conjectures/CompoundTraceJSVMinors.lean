import Conjectures.CompoundTraceJSVSwitch

/-!
# A product inequality for permanent minors

Join two incomplete matchings by an edge. The two possible positions
of the incomplete columns, on the same cycle or on different cycles,
give two invertible maps to a perfect and an incomplete matching.
-/

namespace CompoundTrace.RandomTape.JSV
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

def edge (M : Input n) (x v : Fin n) : ℝ := M v x

def full (M : Input n) (σ : Matching n) : ℝ := ∏ j, edge M j (σ j)

def cut (M : Input n) (x : Fin n) (σ : Matching n) : ℝ :=
  ∏ j, if j = x then 1 else edge M j (σ j)

def total (M : Input n) : ℝ := ∑ σ, full M σ

def openWeight (M : Input n) (x v : Fin n) (σ : Matching n) :=
  if σ x = v then cut M x σ else 0

def minor (M : Input n) (x v : Fin n) : ℝ := ∑ σ, openWeight M x v σ

variable (M : Input n)

theorem edge_nn (x v : Fin n) : 0 ≤ edge M x v := Nat.cast_nonneg _

theorem full_nn (σ : Matching n) : 0 ≤ full M σ := prod_nonneg fun _ _ => edge_nn _ _ _

theorem cut_nn (x : Fin n) (σ : Matching n) : 0 ≤ cut M x σ := by
  unfold cut
  exact prod_nonneg fun _ _ => ite_nonneg zero_le_one (edge_nn _ _ _)

theorem open_nn (x v : Fin n) (σ : Matching n) : 0 ≤ openWeight M x v σ :=
  ite_nonneg (cut_nn _ _ _) le_rfl

theorem full_eq (x : Fin n) (σ : Matching n) :
    full M σ = cut M x σ * edge M x (σ x) := by
  unfold cut full
  rw [← prod_erase_mul univ (fun j => edge M j (σ j)) (mem_univ x),
    ← prod_erase_mul univ (fun j => if j = x then 1 else edge M j (σ j)) (mem_univ x),
    ite_eq_left rfl,mul_one]
  exact congrArg (· * edge M x (σ x)) (prod_congr rfl fun j hj =>
    (ite_eq_right (mem_erase.mp hj).1).symm)

theorem exchange_prod (s : Finset (Fin n)) (p : Duo n) (j : Fin n) :
    edge M j ((exchange s p).1 j) * edge M j ((exchange s p).2 j) =
      edge M j (p.1 j) * edge M j (p.2 j) := by
  by_cases h : meet s p j
  · rw [(exchange_on h).1,(exchange_on h).2,mul_comm]
  rw [(exchange_off h).1,(exchange_off h).2]

theorem exchange_full (s : Finset (Fin n)) (p : Duo n) :
    full M (exchange s p).1 * full M (exchange s p).2 = full M p.1 * full M p.2 := by
  unfold full
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => exchange_prod _ _ _ _

def trade (s : Finset (Fin n)) : Duo n ≃ Duo n :=
  ⟨exchange s,exchange s,exchange_twice s,exchange_twice s⟩

private def twist (x y : Fin n) : Duo n ≃ Duo n :=
  let f : Duo n → Duo n := fun p => (p.1 * swap x y,p.2)
  have e : Function.Involutive f := by
    intro p
    apply Prod.ext
    · apply Equiv.ext
      intro j
      simp [f]
    rfl
  ⟨f,f,e,e⟩

private def separate (x y : Fin n) : Duo n ≃ Duo n :=
  (trade {x}).trans ((prodComm _ _).trans (twist x y))

private def together (x y : Fin n) : Duo n ≃ Duo n :=
  (twist x y).trans ((trade {y}).trans (twist x y))

private def target (p q : Duo n) (x y : Fin n) : Prop :=
  q.1 x = p.2 y ∧ (x = y → q.2 y = p.1 x) ∧
  (x ≠ y → q.2 x = p.2 x ∧
    edge M y (q.1 y) * edge M y (q.2 y) = edge M y (p.1 y) * edge M y (p.1 x)) ∧
  ∀ j, j ≠ x → j ≠ y → edge M j (q.1 j)*edge M j (q.2 j) = edge M j (p.1 j)*edge M j (p.2 j)

theorem meet_one (x : Fin n) (p : Duo n) (j : Fin n) :
    meet {x} p j ↔ (next p).SameCycle x j := by simp [meet]

private theorem separate_ok {p : Duo n} {x y : Fin n} (h : ¬ (next p).SameCycle x y) :
    target M p (separate x y p) x y := by
  have a := exchange_on ((meet_one x p x).mpr SameCycle.rfl)
  have b := exchange_off (mt (meet_one x p y).mp h)
  let q := exchange {x} p
  change target M p (q.2 * swap x y,q.1) x y
  refine ⟨?_,fun e => (h (e.sameCycle _)).elim,fun _ => ⟨a.1,?_⟩,?_⟩
  · rw [mul_apply,swap_apply_left]; exact b.2
  · rw [mul_apply,swap_apply_right,mul_comm]
    exact congrArg₂ (fun v w => edge M y v * edge M y w) b.1 a.2
  intro j jx jy
  rw [mul_apply,swap_apply_of_ne_of_ne jx jy,mul_comm]
  exact exchange_prod M _ _ _

private theorem together_ok {p : Duo n} {x y : Fin n} (h : (next p).SameCycle x y) :
    target M p (together x y p) x y := by
  let r : Duo n := (p.1 * swap x y,p.2)
  let q := exchange {y} r
  change target M p (q.1 * swap x y,q.2) x y
  have b := exchange_on ((meet_one y r y).mpr SameCycle.rfl)
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_apply,swap_apply_left]; exact b.1
  · intro _
    change (exchange {y} r).2 y = _
    rw [b.2]
    simp [r]
  · intro ne
    have eq : next r = ((next p)⁻¹ * swap x y)⁻¹ := by simp [r,next,mul_assoc]
    have no : ¬ (next r).SameCycle y x := by
      rw [eq,sameCycle_inv,sameCycle_comm]
      exact split_cycle ne h.inv
    have a := exchange_off (mt (meet_one y r x).mp no)
    refine ⟨a.2,?_⟩
    rw [mul_apply,swap_apply_right]
    exact congrArg₂ (fun v w => edge M y v * edge M y w) (a.1.trans (by simp [r]))
      (b.2.trans (by simp [r]))
  intro j jx jy
  rw [mul_apply,swap_apply_of_ne_of_ne jx jy]
  exact (exchange_prod M {y} r j).trans (by simp [r,swap_apply_of_ne_of_ne jx jy])

private theorem target_weight {p q : Duo n} {x y : Fin n} (ok : target M p q x y) :
    cut M x p.1 * cut M y p.2 * edge M y (p.1 x) = cut M x q.1 * full M q.2 := by
  have ins : edge M y (p.1 x) = ∏ j, if j = y then edge M j (p.1 x) else 1 := by simp
  unfold cut full
  rw [ins,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases jx : j = x
  · subst j
    by_cases xy : x = y
    · subst y
      simp [ok.2.1 rfl]
    simp [xy,(ok.2.2.1 xy).1]
  by_cases jy : j = y
  · subst j
    simp [jx]
    exact (ok.2.2.1 (Ne.symm jx)).2.symm
  simp [jx,jy,ok.2.2.2 j jx jy]

/-- Each source contributes to at least one of two permutations of the
target sum. This also covers coincident holes and zero entries. -/
theorem minor_bound (x y v a : Fin n) :
    minor M x v * minor M y a * edge M y v ≤ 2 * (minor M x a * total M) := by
  let src (p : Duo n) := openWeight M x v p.1 * openWeight M y a p.2 * edge M y v
  let dst (q : Duo n) := openWeight M x a q.1 * full M q.2
  have nn (p : Duo n) : 0 ≤ dst p := mul_nonneg (open_nn M _ _ _) (full_nn M _)
  have bound (p : Duo n) : src p ≤ dst (separate x y p) + dst (together x y p) := by
    have good (q : Duo n) (ok : target M p q x y) : src p ≤ dst q := by
      by_cases xv : p.1 x = v
      · by_cases ya : p.2 y = a
        · have qa := ok.1.trans ya
          unfold src dst openWeight
          rw [ite_eq_left xv,ite_eq_left ya,ite_eq_left qa,← xv,target_weight M ok]
        simp only [src,openWeight,ite_eq_right ya,mul_zero,zero_mul]
        exact nn _
      simp only [src,openWeight,ite_eq_right xv,zero_mul]
      exact nn _
    by_cases h : (next p).SameCycle x y
    · exact (good _ (together_ok M h)).trans (le_add_of_nonneg_left (nn _))
    exact (good _ (separate_ok M h)).trans (le_add_of_nonneg_right (nn _))
  have s := sum_le_sum (s:=univ) (fun p _ => bound p)
  rw [sum_add_distrib,Equiv.sum_comp (separate x y) dst,Equiv.sum_comp (together x y) dst,
    ← two_mul] at s
  simpa only [src,dst,Fintype.sum_prod_type,minor,total,← sum_mul,← mul_sum] using s

end
end CompoundTrace.RandomTape.JSV
