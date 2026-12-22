import Conjectures.Asides.Xkcd2529Renewal

/-! # Consequences of a putative finite mean for irreducible bridges -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def low (n h : ℕ) := (pool n).filter fun w => (tip w).2 ≤ (h:ℤ)

theorem low_bound (n h : ℕ) : mass (low n h) ≤ h+1 := by
  induction h generalizing n with
  | zero =>
    have sub : low n 0 ⊆ {[origin]} := by
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      have ha := (mem_pool.mp hw).1
      rw [mem_singleton]
      exact ha.1.trivial (Nat.eq_zero_of_not_pos (fun hp => (ha.height hp).not_ge he))
    apply (mass_le sub).trans
    simp [mass,W_nil]
  | succ h ih =>
    let F (w : Path) := if (tip w).2 ≤ (↑(h+1:ℕ):ℤ) then W w else 0
    have hb : mass (low n (h+1)) = ∑ w ∈ pool n, F w := sum_filter _ _
    have hf : F [origin] = 1 := by simp [F,origin,tip,show W [(0,0)] = 1 from W_nil]; omega
    rw [hb]
    apply (sum_split false n F (by intro w; unfold F; split; exact (W_pos _).le; exact le_rfl)).trans
    rw [hf,Nat.cast_succ,add_comm (1:ℝ)]
    apply add_le_add _ le_rfl
    apply le_trans _ (show mass (atoms n) * mass (low (n-1) h) ≤ (h:ℝ)+1 from
      (mul_le_of_le_one_left (mass_nonneg _) (mass_atoms _)).trans (ih _))
    rw [mass,Finset.sum_mul]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨ha,_⟩ := mem_atoms.mp ha
    rw [mass,low,sum_filter,Finset.mul_sum]
    refine sum_le_sum fun b hb => ?_
    have hg := (mem_pool.mp hb).1
    change F (join a b) ≤ _
    have hp := ha.1.height ha.2.1
    unfold F
    rw [join_tip _ hg.1.walk,Prod.snd_add,W_join ha.1.1 hg.1]
    split
    · rw [ite_eq_left (by omega)]
    · split
      · exact mul_nonneg (W_pos a).le (W_pos b).le
      · rw [mul_zero]

def moment (n : ℕ) := ∑ a ∈ atoms n, W a * len a

/-- The missing mass is placed at the truncation level. -/
def truncated (n : ℕ) := moment n + n * (1 - mass (atoms n))

structure Bounded (C : ℕ) : Prop where
  pos : 1 ≤ C
  bound : ∀ n, truncated n ≤ C

variable {C : ℕ}

theorem Bounded.linear (hc : Bounded C) (n : ℕ) : (n:ℝ) ≤ mass (pool n) * C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply le_trans _ (mul_le_mul_of_nonneg_right (mass_lower (le_refl n)) (Nat.cast_nonneg C))
    rw [add_mul,one_mul,Finset.sum_mul]
    have he : (n:ℝ) * mass (atoms n) - moment n ≤
        ∑ a ∈ atoms n, W a * mass (pool (n-len a)) * C := by
      rw [mass,moment,Finset.mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha,hl⟩ := mem_atoms.mp ha
      have := ha.2.1
      have h := ih (n-len a) (by omega)
      rw [Nat.cast_sub hl] at h
      linarith [mul_le_mul_of_nonneg_left h (W_pos a).le]
    have hb := hc.bound n
    unfold truncated at hb
    linarith

theorem moment_nonneg (n : ℕ) : 0 ≤ moment n :=
  sum_nonneg fun a _ => mul_nonneg (W_pos a).le (Nat.cast_nonneg _)

theorem moment_le (n : ℕ) : moment n ≤ truncated n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (mass_atoms n)))

theorem Bounded.half (hc : Bounded C) {n : ℕ} (hn : 2*C ≤ n) :
    (1:ℝ)/2 ≤ mass (atoms n) := by
  have hb := hc.bound n
  unfold truncated at hb
  have h : 2*(C:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (mass_atoms n))
  have h₂ : (0:ℝ) < C := by exact_mod_cast hc.pos
  apply le_of_mul_le_mul_left _ h₂
  linarith [moment_nonneg n]

theorem Bounded.tail (hc : Bounded C) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, 2*C ≤ R ∧ ∀ n ≥ R, moment n - moment R ≤ ε := by
  have h : BddAbove (Set.range moment) := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (moment_le n).trans (hc.bound n)
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty moment)
    (sub_lt_self _ he)
  refine ⟨max m (2*C),le_max_right _ _,fun n _ => ?_⟩
  have hn := le_csSup h (Set.mem_range_self (f := moment) n)
  have hi : moment m ≤ moment (max m (2*C)) :=
    sum_le_sum_of_subset_of_nonneg (atoms_mono (le_max_left _ _)) fun a _ _ =>
      mul_nonneg (W_pos a).le (Nat.cast_nonneg _)
  linarith

end
end MarbleWalk.Bridges
