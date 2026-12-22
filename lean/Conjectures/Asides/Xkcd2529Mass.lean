import Conjectures.Asides.Xkcd2529Atom
import Conjectures.Asides.Xkcd2529Rare

/-! # Finite sums of critical weights -/

namespace MarbleWalk.Bridges
open Finset Patterns
open scoped Classical
noncomputable section

theorem sum_cover {α β : Type} {s : Finset α} {t : Finset β} (f : β → α)
    {u : α → ℝ} {v : β → ℝ} (hv : ∀ j ∈ t, 0 ≤ v j)
    (h : ∀ i ∈ s, ∃ j ∈ t, f j = i ∧ u i ≤ v j) :
    ∑ i ∈ s, u i ≤ ∑ j ∈ t, v j := by
  have hh (i : ↥s) : ∃ j ∈ t, f j = i.val ∧ u i.val ≤ v j := h i.val i.property
  choose g hg using hh
  rw [← s.sum_attach u]
  apply sum_le_sum_of_injOn g
  · intro i _ j _ e
    exact Subtype.ext ((hg i).2.1.symm.trans ((congrArg f e).trans (hg j).2.1))
  · exact image_subset_iff.mpr fun i _ => (hg i).1
  · exact fun i _ => (hg i).2.2
  · exact fun j hj _ => hv j hj

def pool (n : ℕ) := (upto n).filter Bridge
def atoms (n : ℕ) := (upto n).filter Atom

def W (w : Path) := Real.exp (-(len w:ℝ)*Real.log μ)
def mass (s : Finset Path) := ∑ w ∈ s, W w

variable {w a b : Path} {n m : ℕ} {s t : Finset Path}

theorem W_pos (w : Path) : 0 < W w := Real.exp_pos _

theorem W_nil : W [origin] = 1 := by simp [W,len]

theorem W_join (ha : Valid a) (hb : Valid b) : W (join a b) = W a * W b := by
  rw [W,W,W,len_join ha hb,Nat.cast_add,← Real.exp_add]
  congr 1
  ring

theorem mass_nonneg (s : Finset Path) : 0 ≤ mass s :=
  sum_nonneg fun w _ => (W_pos w).le

theorem mass_le (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun w _ _ => (W_pos w).le

theorem mass_union (s t : Finset Path) : mass (s ∪ t) ≤ mass s + mass t := by
  unfold mass
  exact (le_add_of_nonneg_right (mass_nonneg (s ∩ t))).trans_eq sum_union_inter

theorem upto_iff : w ∈ upto n ↔ Valid w ∧ len w ≤ n := by
  rw [mem_upto]
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨valid h,(len_eq h).le.trans hk⟩
  · exact fun h => ⟨_,h.2,h.1⟩

theorem mem_pool : w ∈ pool n ↔ Arch w ∧ len w ≤ n := by
  rw [pool,mem_filter,upto_iff,Arch]
  tauto

theorem mem_atoms : w ∈ atoms n ↔ Atom w ∧ len w ≤ n := by
  rw [atoms,mem_filter,upto_iff]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.1,h.2⟩,h.1⟩⟩

theorem nil_mem (n : ℕ) : [origin] ∈ pool n := mem_pool.mpr ⟨empty_arch,Nat.zero_le n⟩

theorem pool_mono (h : m ≤ n) : pool m ⊆ pool n := by
  intro w hw
  exact mem_pool.mpr (And.imp_right (fun h' => h'.trans h) (mem_pool.mp hw))

theorem atoms_mono (h : m ≤ n) : atoms m ⊆ atoms n := by
  intro w hw
  exact mem_atoms.mpr (And.imp_right (fun h' => h'.trans h) (mem_atoms.mp hw))

theorem pool_zero : pool 0 = {[origin]} := by
  ext w
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨h,e⟩ := mem_pool.mp h
    exact h.1.trivial (Nat.eq_zero_of_le_zero e)
  · rintro rfl; exact nil_mem 0

theorem mass_slice (n : ℕ) : mass (bridges n) ≤ 1 := by
  have h : mass (bridges n) = (bridges n).card * Real.exp (-(n:ℝ)*Real.log μ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun w hw => by rw [W,len_eq (mem_space.mp (mem_filter.mp hw).1)]
  rw [h]
  apply (mul_le_mul_of_nonneg_right (bridge_bound n) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]

theorem mass_incr (n m : ℕ) : mass (pool (n+m)) ≤ mass (pool n) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have sub : pool (n+(m+1)) ⊆ pool (n+m) ∪ bridges (n+m+1) := by
      intro w hw
      obtain ⟨h,e⟩ := mem_pool.mp hw
      by_cases hv : len w ≤ n+m
      · exact mem_union_left _ (mem_pool.mpr ⟨h,hv⟩)
      have he : len w = n+m+1 := by omega
      exact mem_union_right _ (mem_filter.mpr ⟨mem_space.mpr (he ▸ h.1.walk),h.2⟩)
    apply (mass_le sub).trans
    apply (mass_union _ _).trans
    rw [Nat.cast_succ,← add_assoc]
    exact add_le_add ih (mass_slice _)

theorem mass_bound (n : ℕ) : mass (pool n) ≤ n+1 := by
  have h := mass_incr 0 n
  rw [Nat.zero_add,pool_zero,show mass {[origin]} = W [origin] from sum_singleton _ _,W_nil,add_comm (1:ℝ)] at h
  exact h

end
end MarbleWalk.Bridges
