import Conjectures.ZanelloLevelInterval.Steps
import Conjectures.ZanelloLevelInterval.Chain

/-!
# Outer dimensions that force a common space

If the dimensions in degrees `1` and `e` of a system of `t` forms of degree `e + 1` are `t p + k`
and `p + t k`, and the numerical argument applies, then the forms have a block structure.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ ι : Type*}

theorem dspan_singleton (F : ι → Fun σ K) (i : ι) : dspan F {i} = D1 (F i) :=
  Finset.iSup_singleton _ _

theorem blocks_of_dimensions [Finite σ] [Infinite K] [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {F : ι → Fun σ K} {W : Submodule K (Fun σ K)} {b e k p : ℕ}
    (hF : ∀ i, F i ∈ Form σ K (e + 1)) (hW : ∀ i, F i ∈ W)
    (hb : ∀ i, finrank K (D1 (F i)) = b) (hmax : ∀ G ∈ W, finrank K (D1 G) ≤ b)
    (hdim : ∀ s : Finset ι, s.Nonempty → finrank K (dspan F s) = p + s.card * k ∧
      s.card * p + k + finrank K (rad F s) = finrank K (Pol σ K 1)) :
    ∃ (C : Submodule K (Fun σ K)) (X : ι → Submodule K (MvPolynomial σ K)),
      Blocks F C X (e + 1) k ∧ finrank K C = p := by
  let X : ι → Submodule K (MvPolynomial σ K) := fun i => rad F (Finset.univ.erase i)
  have hne : ∀ i : ι, (Finset.univ.erase i).Nonempty := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
  have hXdim : ∀ i, finrank K ((X i).map (con.flip (F i))) = p := by
    intro i
    have h1 := finrank_map_rad F i (Finset.univ.erase i)
    rw [Finset.insert_erase (Finset.mem_univ i)] at h1
    have h2 := (hdim _ (hne i)).2
    have h3 := (hdim _ (Finset.univ_nonempty (α := ι))).2
    have h4 := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [← h4, add_mul, one_mul] at h3
    change finrank K ((X i).map (con.flip (F i))) + _ = _ at h1
    omega
  have hpair : ∀ i j, i ≠ j → (X i).map (con.flip (F i)) = D1 (F i) ⊓ D1 (F j) := by
    intro i j hij
    have hfin := finite_of_le_form
      ((inf_le_left : D1 (F i) ⊓ D1 (F j) ≤ _).trans (D1_le_form (hF i)))
    refine Submodule.eq_of_le_of_finrank_eq
      (map_rad_le hW hb hmax (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)) ?_
    rw [hXdim]
    have h1 := finrank_inf_dspan hF i {j}
    have h2 := (hdim _ (Finset.singleton_nonempty i)).1
    have h3 := (hdim _ (Finset.singleton_nonempty j)).1
    have h4 := (hdim _ (Finset.insert_nonempty i {j})).1
    rw [Finset.card_insert_of_notMem (by simpa using hij), Finset.card_singleton] at h4
    rw [Finset.card_singleton, dspan_singleton] at h2
    rw [Finset.card_singleton] at h3
    rw [dspan_singleton] at h3
    rw [h4, dspan_singleton, h2, h3] at h1
    omega
  have hC : ∀ i j, (X i).map (con.flip (F i)) = (X j).map (con.flip (F j)) := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · rw [hpair i j hij, hpair j i (Ne.symm hij), inf_comm]
  let i₀ : ι := Classical.arbitrary ι
  have hkill : ∀ i l, i ≠ l → ∀ x ∈ X i, con x (F l) = 0 := fun i l hil x hx =>
    (mem_rad.1 hx).2 l (Finset.mem_erase.2 ⟨hil.symm, Finset.mem_univ l⟩)
  refine ⟨(X i₀).map (con.flip (F i₀)), X, ⟨hF, fun i => inf_le_left, hkill, fun i => hC i i₀,
    ?_, ?_⟩, hXdim i₀⟩
  · intro i x hx c hc
    obtain ⟨j, hj⟩ := exists_ne i
    rw [hC i₀ j] at hc
    obtain ⟨y, _, rfl⟩ := hc
    rw [LinearMap.flip_apply, con_comm, hkill i j hj.symm x hx, map_zero]
  · let f : MvPolynomial σ K →ₗ[K] (ι → Fun σ K) := LinearMap.pi fun i => con.flip (F i)
    have hXle : ⨆ i, X i ≤ Pol σ K 1 := iSup_le fun i => inf_le_left
    have hfin : FiniteDimensional K ↥(⨆ i, X i) := Submodule.finiteDimensional_of_le hXle
    have h1 := finrank_map_add_ker f (⨆ i, X i)
    have h2 : (⨆ i, X i).map f = Submodule.pi Set.univ fun i => (X i).map (con.flip (F i)) := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap]
        refine iSup_le fun i x hx l _ => ?_
        change con x (F l) ∈ _
        by_cases hil : i = l
        · subst hil; exact ⟨x, hx, rfl⟩
        · rw [hkill i l hil x hx]; exact zero_mem _
      · intro v hv
        choose x hx hxv using fun i => hv i trivial
        refine ⟨∑ i, x i, Submodule.sum_mem _ fun i _ =>
          Submodule.mem_iSup_of_mem i (hx i), ?_⟩
        funext l
        change con (∑ i, x i) (F l) = v l
        rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single l
          (fun i _ hi => hkill i l hi _ (hx i)) (fun h => absurd (Finset.mem_univ l) h)]
        exact hxv l
    have h3 : (⨆ i, X i) ⊓ LinearMap.ker f = rad F Finset.univ := by
      ext x
      rw [mem_rad, Submodule.mem_inf]
      constructor
      · exact fun h => ⟨hXle h.1, fun i _ => congrFun h.2 i⟩
      · refine fun h => ⟨Submodule.mem_iSup_of_mem i₀ (mem_rad.2 ⟨h.1, fun j _ =>
          h.2 j (Finset.mem_univ j)⟩), funext fun i => h.2 i (Finset.mem_univ i)⟩
    have : ∀ i, FiniteDimensional K ((X i).map (con.flip (F i))) := fun i => by
      have : FiniteDimensional K (X i) := Submodule.finiteDimensional_of_le inf_le_left
      infer_instance
    rw [h2, h3, finrank_submodule_pi, Finset.sum_congr rfl fun i _ => hXdim i, Finset.sum_const,
      smul_eq_mul] at h1
    have h4 := (hdim _ (Finset.univ_nonempty (α := ι))).2
    omega

/-- The numerical argument, in the form needed for forms of degree `e + 1`: the totals determine
the dimensions for all subfamilies. -/
def NumericalStep (e t k p : ℕ) : Prop :=
  ∀ (a κ : Finset (Fin t) → ℕ) (b n : ℕ), (∀ i, a {i} = b ∧ b + κ {i} = n) →
    (∀ s : Finset (Fin t), s.Nonempty → ∀ i, i ∉ s →
      κ s + a (insert i s) ≤ κ (insert i s) + b + a s) →
    (∀ s : Finset (Fin t), s.Nonempty → ∀ i, i ∉ s → a s ≤ a (insert i s)) →
    (∀ s : Finset (Fin t), s.Nonempty → ∀ i, i ∉ s →
      κ s ≤ κ (insert i s) + Nat.multichoose (a (insert i s) - a s) e) →
    a Finset.univ = p + t * k → t * p + k + κ Finset.univ = n →
    ∀ s : Finset (Fin t), s.Nonempty → a s = p + s.card * k ∧ s.card * p + k + κ s = n

/-- The outer dimensions of a system force the block structure. -/
theorem IsSystem.exists_blocks [Finite σ] [Infinite K] {W : Submodule K (Fun σ K)} {e t k p : ℕ}
    {h : ℕ → ℕ} (hW : IsSystem W (e + 1) h) (ht : 2 ≤ t) (hnum : NumericalStep e t k p)
    (h1 : h 1 = t * p + k) (h2 : h e = p + t * k) (h3 : h (e + 1) = t) :
    ∃ (F : Fin t → Fun σ K) (C : Submodule K (Fun σ K))
      (X : Fin t → Submodule K (MvPolynomial σ K)),
      Submodule.span K (Set.range F) = W ∧ Blocks F C X (e + 1) k ∧ finrank K C = p := by
  have hfin := finite_of_le_form hW.le_form
  have hdimW : finrank K W = t := by
    rw [← h3, ← hW.finrank_eq 0 (e + 1) (by omega), der_zero]
  obtain ⟨b, F, -, hspan, hFb, hmax⟩ := exists_basis_maximal (Pol σ K 1) con.flip W
  subst hdimW
  have hFW : ∀ i, F i ∈ W := fun i => by
    have : F i ∈ Submodule.span K (Set.range F) := Submodule.subset_span ⟨i, rfl⟩
    rwa [hspan] at this
  have hF : ∀ i, F i ∈ Form σ K (e + 1) := fun i => hW.le_form (hFW i)
  have : Nontrivial (Fin (finrank K W)) := Fin.nontrivial_iff_two_le.2 ht
  have hdim := hnum (fun s => finrank K (dspan F s)) (fun s => finrank K (rad F s)) b
    (finrank K (Pol σ K 1))
    (fun i => ⟨by rw [dspan_singleton]; exact hFb i, by
      rw [← finrank_D1_add_rad F i]; exact congrArg (· + _) (hFb i).symm⟩)
    (fun s hs i _ => step_rank hF hFW hFb hmax i hs)
    (fun s _ i _ => by
      have := finite_of_le_form (dspan_le_form hF (insert i s))
      rw [dspan_insert] at this ⊢
      exact Submodule.finrank_mono le_sup_right)
    (fun s _ i _ => step_monomials hF i s)
    (by
      rw [dspan_univ, hspan, ← h2]
      exact hW.finrank_eq 1 e (by omega))
    (by
      rw [← h1, ← hW.finrank_eq e 1 rfl, ← finrank_rad_univ hF, hspan])
  obtain ⟨C, X, hB, hC⟩ := blocks_of_dimensions hF hFW hFb hmax hdim
  exact ⟨F, C, X, hspan, hB, hC⟩

end ZanelloLevelInterval
