import Conjectures.GrekosGrowthExtraction

/-! Coverage at the prescribed order, and failure of cofinite
coverage one order below it, for every set of marked indices. -/

namespace GrekosOrderGrowth
open Pointwise
noncomputable section

variable {A : Set ℕ} {b k : ℕ → ℕ} {h l : ℕ} {J : Set ℕ}

namespace Prescribed
variable (a : Prescribed A b h k)
include a

theorem sumset (e : Maximum h k J l) :
    l • (integers A \ (fun i => (b i : ℤ)) '' J) = Set.Ici (0:ℤ) := by
  rw [← without_eq]
  ext z
  rw [sumset_iff,Set.mem_Ici]
  constructor
  · rintro ⟨_,_,rfl⟩
    exact Int.natCast_nonneg _
  intro hz
  exact ⟨z.toNat,a.cover J l e _,Int.toNat_of_nonneg hz⟩

theorem missing (e : Maximum h k J l) :
    ¬ Cof ((l-1) • (integers A \ (fun i => (b i : ℤ)) '' J)) := by
  rw [← without_eq]
  rintro ⟨R,hR⟩
  obtain ⟨n,hn,ng⟩ := a.gaps J l e R.toNat
  exact ng ((cast_mem _ _ n).mp (hR _ (by omega)))

theorem exact_order (hh : 3 ≤ h) (e : Maximum h k J l) :
    order (integers A \ (fun i => (b i : ℤ)) '' J) = (l : ℕ∞) := by
  have p := e.1
  have hl : 0 < l := by omega
  have co : Cof (l • (integers A \ (fun i => (b i : ℤ)) '' J)) := by
    rw [a.sumset e]
    exact ⟨0,fun _ hn => hn⟩
  have ne : (integers A \ (fun i => (b i : ℤ)) '' J).Nonempty := by
    rw [← without_eq]
    exact ⟨0,0,⟨a.zero,fun i _ => (a.pos i).ne'⟩,rfl⟩
  have low := le_order_of_not_cof ne (a.missing e)
  rw [Nat.sub_add_cancel hl] at low
  exact le_antisymm (order_le_of_cof hl co) low

theorem lower (hh : 3 ≤ h) (const : ∀ i, k i = 2*h-2) : LowerConstruction h := by
  have e : Maximum h k ∅ h := ⟨le_rfl,by simp,.inl rfl⟩
  refine ⟨integers A,integers_bdd A,?_,?_⟩
  · simpa using (a.exact_order hh e).le
  have inj : Function.Injective (fun i => (b i:ℤ)) :=
    fun _ _ h => a.strict.injective (Int.ofNat_inj.mp h)
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨i,rfl⟩
  have mx : Maximum h k {i} (2*h-2) :=
    ⟨by omega,fun j _ => (const j).le,.inr ⟨i,rfl,const i⟩⟩
  refine ⟨⟨_,a.mem i,rfl⟩,?_⟩
  simpa only [Set.image_singleton,show 2*h-2-1=2*h-3 by omega] using a.missing mx

end Prescribed
end
end GrekosOrderGrowth
