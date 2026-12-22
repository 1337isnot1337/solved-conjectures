import Conjectures.GrekosGrowthOrder

/-! Every set of indices, including the empty set and infinite sets,
has an attained maximum among the permitted orders and the base order. -/

namespace GrekosOrderGrowth
open Pointwise
noncomputable section

variable {A : Set ℕ} {b k : ℕ → ℕ} {h l : ℕ} {J : Set ℕ}

theorem Maximum.eq_sup (p : Maximum h k J l) : l = sSup (insert h (k '' J)) := by
  have bound : ∀ x ∈ insert h (k '' J), x ≤ l := by
    rintro _ (rfl|⟨i,hi,rfl⟩)
    · exact p.1
    exact p.2.1 i hi
  exact le_antisymm (le_csSup ⟨l,bound⟩ p.2.2)
    (csSup_le ⟨h,Set.mem_insert _ _⟩ bound)

theorem maximum_at (h : ℕ) (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2) (J : Set ℕ) :
    Maximum h k J (sSup (insert h (k '' J))) := by
  obtain ⟨l,p⟩ := maximum_exists h k hk J
  exact p.eq_sup ▸ p

theorem Prescribed.all_orders (a : Prescribed A b h k) (hh : 3 ≤ h)
    (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2) (J : Set ℕ) :
    let l := sSup (insert h (k '' J))
    let W := integers A \ (fun i => (b i : ℤ)) '' J
    order W = (l : ℕ∞) ∧ l • W = Set.Ici (0:ℤ) := by
  have p := maximum_at h hk J
  exact ⟨a.exact_order hh p,a.sumset p⟩

theorem Prescribed.marked (a : Prescribed A b h k) :
    integers A ⊆ Set.Ici (0:ℤ) ∧ 0 ∈ integers A ∧
      StrictMono (fun i => (b i : ℤ)) ∧ ∀ i, 0 < (b i : ℤ) ∧ (b i : ℤ) ∈ integers A := by
  refine ⟨?_,⟨0,a.zero,rfl⟩,fun i j hij => Int.ofNat_lt.mpr (a.strict hij),
    fun i => ⟨by exact_mod_cast a.pos i,⟨_,a.mem i,rfl⟩⟩⟩
  rintro _ ⟨x,_,rfl⟩
  exact Int.natCast_nonneg _

end
end GrekosOrderGrowth
