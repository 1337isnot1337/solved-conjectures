import Conjectures.Asides.Xkcd2529Mass

/-! # Upper and lower finite renewal inequalities -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def combine (back : Bool) (a b : Path) := if back then join b a else join a b

variable {a b w : Path} {m n : ℕ}

theorem combine_arch (back : Bool) (ha : Arch a) (hb : Arch b) :
    Arch (combine back a b) := by
  cases back
  · exact ha.join hb
  · exact hb.join ha

theorem W_combine (back : Bool) (ha : Valid a) (hb : Valid b) :
    W (combine back a b) = W a * W b := by
  cases back
  · exact W_join ha hb
  · exact (W_join hb ha).trans (mul_comm _ _)

theorem combine_pos (back : Bool) (hw : Arch w) (h : w ≠ [origin]) :
    ∃ a b, Atom a ∧ Arch b ∧ combine back a b = w ∧ len a + len b = len w := by
  have hp : 0 < len w := Nat.pos_of_ne_zero (fun e => h (hw.1.trivial e))
  cases back
  · obtain ⟨a,b,ha,hb,rfl⟩ := first_atom hw hp
    exact ⟨a,b,ha,hb,rfl,(len_join ha.1.1 hb.1).symm⟩
  · obtain ⟨a,b,ha,hb,rfl⟩ := last_atom hw hp
    exact ⟨b,a,hb,ha,rfl,(Nat.add_comm _ _).trans (len_join ha.1 hb.1.1).symm⟩

theorem sum_split (back : Bool) (n : ℕ) (F : Path → ℝ) (hF : ∀ w, 0 ≤ F w) :
    ∑ w ∈ pool n, F w ≤ F [origin] +
      ∑ a ∈ atoms n, ∑ b ∈ pool (n-1), F (combine back a b) := by
  rw [← add_sum_erase _ _ (nil_mem n)]
  apply add_le_add le_rfl
  rw [← sum_product' (atoms n) (pool (n-1)) (fun a b => F (combine back a b))]
  refine sum_cover (fun p => combine back p.1 p.2) (fun _ _ => hF _) ?_
  intro w hw
  obtain ⟨h,hw⟩ := mem_erase.mp hw
  obtain ⟨hw,hl⟩ := mem_pool.mp hw
  obtain ⟨a,b,ha,hb,e,he⟩ := combine_pos back hw h
  have := ha.2.1
  exact ⟨(a,b),mem_product.mpr ⟨mem_atoms.mpr ⟨ha,by dsimp; omega⟩,
    mem_pool.mpr ⟨hb,by dsimp; omega⟩⟩,e,(congrArg F e).symm.le⟩

theorem mass_lower (h : m ≤ n) :
    1 + ∑ a ∈ atoms m, W a * mass (pool (n-len a)) ≤ mass (pool n) := by
  unfold mass
  rw [← add_sum_erase _ _ (nil_mem n),W_nil]
  apply add_le_add le_rfl
  simp_rw [Finset.mul_sum]
  rw [sum_sigma' (σ := fun _ => Path)]
  apply sum_le_sum_of_injOn (fun p => join p.1 p.2)
  · intro p hp q hq e
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    obtain ⟨hc,hd⟩ := mem_sigma.mp hq
    obtain ⟨ea,eb⟩ := atom_injective (mem_atoms.mp ha).1 (mem_pool.mp hb).1
      (mem_atoms.mp hc).1 (mem_pool.mp hd).1 e
    exact Sigma.ext ea (heq_of_eq eb)
  · apply image_subset_iff.mpr
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    obtain ⟨ha,hl⟩ := mem_atoms.mp ha
    obtain ⟨hb,hk⟩ := mem_pool.mp hb
    have hj := len_join ha.1.1 hb.1
    have := ha.2.1
    refine mem_erase.mpr ⟨?_,mem_pool.mpr ⟨ha.1.join hb,by omega⟩⟩
    intro e
    rw [e,show len [origin] = 0 from rfl] at hj
    omega
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    exact (W_join (mem_atoms.mp ha).1.1.1 (mem_pool.mp hb).1.1).symm.le
  · exact fun w _ _ => (W_pos w).le

theorem mass_mult (m n : ℕ) :
    1 + mass (atoms m) * mass (pool n) ≤ mass (pool (n+m)) := by
  refine le_trans ?_ (mass_lower (Nat.le_add_left m n))
  rw [mass,Finset.sum_mul]
  apply add_le_add le_rfl
  refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (mass_le (pool_mono ?_)) (W_pos a).le
  have := (mem_atoms.mp ha).2
  omega

theorem mass_atoms (m : ℕ) : mass (atoms m) ≤ 1 := by
  by_contra! h
  have h₁ (k : ℕ) : (k:ℝ) ≤ mass (pool (m*k)) := by
    induction k with
    | zero => exact Nat.cast_zero.le.trans (mass_nonneg _)
    | succ k ih =>
      rw [Nat.mul_succ,Nat.cast_succ,add_comm]
      exact (add_le_add (le_refl (1:ℝ))
        (ih.trans (le_mul_of_one_le_left (mass_nonneg _) h.le))).trans (mass_mult _ _)
  obtain ⟨k,hk⟩ := exists_nat_gt (m / (mass (atoms m) - 1))
  rw [div_lt_iff₀ (by linarith)] at hk
  have g := (mass_mult m (m*k)).trans (mass_incr _ _)
  linarith [mul_le_mul_of_nonneg_right (h₁ k) (sub_nonneg.mpr h.le)]

end
end MarbleWalk.Bridges
