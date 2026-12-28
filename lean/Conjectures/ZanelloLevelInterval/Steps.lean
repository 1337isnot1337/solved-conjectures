import Conjectures.ZanelloLevelInterval.Blocks
import Conjectures.ZanelloLevelInterval.Generic

/-!
# First derivatives and common radicals of a family of forms

For a family of forms of maximal rank, adding one form increases the span of the first derivatives
by `α` and the codimension of the common radical by `ρ`, where `ρ ≤ b - α` and `ρ` is at most the
number of monomials of degree `e - 1` in `α` variables.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ ι : Type*}

/-- First derivatives of a form. -/
noncomputable def D1 (F : Fun σ K) : Submodule K (Fun σ K) := (Pol σ K 1).map (con.flip F)

/-- Span of the first derivatives of the members of a finite family. -/
noncomputable def dspan (F : ι → Fun σ K) (s : Finset ι) : Submodule K (Fun σ K) :=
  ⨆ i ∈ s, D1 (F i)

/-- Common radical of a finite family. -/
noncomputable def rad (F : ι → Fun σ K) (s : Finset ι) : Submodule K (MvPolynomial σ K) :=
  Pol σ K 1 ⊓ ⨅ i ∈ s, LinearMap.ker (con.flip (F i))

theorem mem_rad {F : ι → Fun σ K} {s : Finset ι} {x : MvPolynomial σ K} :
    x ∈ rad F s ↔ x ∈ Pol σ K 1 ∧ ∀ i ∈ s, con x (F i) = 0 := by
  simp [rad]

theorem D1_le_form {F : Fun σ K} {e : ℕ} (hF : F ∈ Form σ K (e + 1)) : D1 F ≤ Form σ K e := by
  rintro _ ⟨x, hx, rfl⟩
  exact con_mem hF hx (add_comm 1 e)

theorem dspan_le_form {F : ι → Fun σ K} {e : ℕ} (hF : ∀ i, F i ∈ Form σ K (e + 1))
    (s : Finset ι) : dspan F s ≤ Form σ K e :=
  iSup₂_le fun i _ => D1_le_form (hF i)

theorem dspan_insert [DecidableEq ι] (F : ι → Fun σ K) (i : ι) (s : Finset ι) :
    dspan F (insert i s) = D1 (F i) ⊔ dspan F s := Finset.iSup_insert _ _ _

theorem rad_insert [DecidableEq ι] (F : ι → Fun σ K) (i : ι) (s : Finset ι) :
    rad F (insert i s) = rad F s ⊓ LinearMap.ker (con.flip (F i)) := by
  ext x
  simp only [mem_rad, Submodule.mem_inf, Finset.mem_insert, LinearMap.mem_ker,
    LinearMap.flip_apply]
  constructor
  · exact fun ⟨h, h'⟩ => ⟨⟨h, fun j hj => h' j (Or.inr hj)⟩, h' i (Or.inl rfl)⟩
  · rintro ⟨⟨h, h'⟩, h''⟩
    refine ⟨h, ?_⟩
    rintro j (rfl | hj)
    · exact h''
    · exact h' j hj

/-- The common radical annihilates the span of the first derivatives. -/
theorem con_dspan {F : ι → Fun σ K} {s : Finset ι} {x : MvPolynomial σ K} (hx : x ∈ rad F s)
    {G : Fun σ K} (hG : G ∈ dspan F s) : con x G = 0 := by
  have : dspan F s ≤ LinearMap.ker (con x) := by
    refine iSup₂_le fun i hi => ?_
    rintro _ ⟨w, _, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.flip_apply, con_comm, (mem_rad.1 hx).2 i hi, map_zero]
  exact this hG

theorem finrank_D1_add_rad [Finite σ] (F : ι → Fun σ K) (i : ι) :
    finrank K (D1 (F i)) + finrank K (rad F {i}) = finrank K (Pol σ K 1) := by
  have := finrank_map_add_ker (con.flip (F i)) (Pol σ K 1)
  have h : rad F {i} = Pol σ K 1 ⊓ LinearMap.ker (con.flip (F i)) := by
    ext x; simp [mem_rad]
  rwa [h]

/-- Enlarging the family increases the codimension of the radical by the dimension of the
derivatives of the new form in directions of the old radical. -/
theorem finrank_map_rad [Finite σ] [DecidableEq ι] (F : ι → Fun σ K) (i : ι) (s : Finset ι) :
    finrank K ((rad F s).map (con.flip (F i))) + finrank K (rad F (insert i s)) =
      finrank K (rad F s) := by
  have : FiniteDimensional K (rad F s) := Submodule.finiteDimensional_of_le inf_le_left
  rw [rad_insert]
  exact finrank_map_add_ker _ _

/-- The derivatives of a new form in radical directions already occur among the old ones, if the
first form of the pencil has maximal rank. -/
theorem map_rad_le [Finite σ] [Infinite K] {F : ι → Fun σ K} {W : Submodule K (Fun σ K)} {b : ℕ}
    (hW : ∀ i, F i ∈ W) (hb : ∀ i, finrank K (D1 (F i)) = b)
    (hmax : ∀ G ∈ W, finrank K (D1 G) ≤ b) {i j : ι} {s : Finset ι} (hj : j ∈ s) :
    (rad F s).map (con.flip (F i)) ≤ D1 (F i) ⊓ D1 (F j) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := mem_rad.1 hx
  refine ⟨⟨x, hx'.1, rfl⟩, ?_⟩
  refine map_ker_le_of_maximal (Pol σ K 1) (con.flip (F j)) (con.flip (F i)) (fun c => ?_)
    hx'.1 (hx'.2 j hj)
  have h1 : con.flip (F j) + c • con.flip (F i) = con.flip (F j + c • F i) := by
    rw [map_add, map_smul]
  rw [h1]
  exact (hmax _ (W.add_mem (hW j) (W.smul_mem c (hW i)))).trans (hb j).ge

theorem finrank_inf_dspan [Finite σ] [DecidableEq ι] {F : ι → Fun σ K} {e : ℕ}
    (hF : ∀ i, F i ∈ Form σ K (e + 1)) (i : ι) (s : Finset ι) :
    finrank K ↥(D1 (F i) ⊓ dspan F s) + finrank K (dspan F (insert i s)) =
      finrank K (D1 (F i)) + finrank K (dspan F s) := by
  have := finite_of_le_form (D1_le_form (hF i))
  have := finite_of_le_form (dspan_le_form hF s)
  rw [dspan_insert, add_comm]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

/-- First step inequality. -/
theorem step_rank [Finite σ] [Infinite K] [DecidableEq ι] {F : ι → Fun σ K}
    {W : Submodule K (Fun σ K)} {b e : ℕ} (hF : ∀ i, F i ∈ Form σ K (e + 1))
    (hW : ∀ i, F i ∈ W) (hb : ∀ i, finrank K (D1 (F i)) = b)
    (hmax : ∀ G ∈ W, finrank K (D1 G) ≤ b) (i : ι) {s : Finset ι} (hs : s.Nonempty) :
    finrank K (rad F s) + finrank K (dspan F (insert i s)) ≤
      finrank K (rad F (insert i s)) + b + finrank K (dspan F s) := by
  obtain ⟨j, hj⟩ := hs
  have h1 := finrank_map_rad F i s
  have h2 := finrank_inf_dspan hF i s
  have := finite_of_le_form ((inf_le_left : D1 (F i) ⊓ dspan F s ≤ _).trans (D1_le_form (hF i)))
  have h3 : finrank K ((rad F s).map (con.flip (F i))) ≤ finrank K ↥(D1 (F i) ⊓ dspan F s) :=
    Submodule.finrank_mono ((map_rad_le hW hb hmax hj).trans
      (inf_le_inf_left _ (le_iSup₂_of_le j hj le_rfl)))
  rw [hb i] at h2
  omega

/-- Second step inequality. -/
theorem step_monomials [Finite σ] [DecidableEq ι] {F : ι → Fun σ K} {e : ℕ}
    (hF : ∀ i, F i ∈ Form σ K (e + 1)) (i : ι) (s : Finset ι) :
    finrank K (rad F s) ≤ finrank K (rad F (insert i s)) +
      Nat.multichoose (finrank K (dspan F (insert i s)) - finrank K (dspan F s)) e := by
  have h1 := finrank_map_rad F i s
  have h2 := finrank_inf_dspan hF i s
  let L : Submodule K (MvPolynomial σ K) := Pol σ K 1 ⊓ (dspan F s).comap (con.flip (F i))
  have hL : finrank K L + (finrank K (dspan F (insert i s)) - finrank K (dspan F s)) =
      finrank K (Pol σ K 1) := by
    have h3 := finrank_map_add_ker (con.flip (F i)) (Pol σ K 1)
    have : FiniteDimensional K L := Submodule.finiteDimensional_of_le inf_le_left
    have h4 := finrank_map_add_ker (con.flip (F i)) L
    have h5 : L.map (con.flip (F i)) = D1 (F i) ⊓ dspan F s := by
      ext G
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        exact ⟨x, ⟨hx, h⟩, rfl⟩
    have h6 : L ⊓ LinearMap.ker (con.flip (F i)) = Pol σ K 1 ⊓ LinearMap.ker (con.flip (F i)) := by
      ext x
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · refine fun h => ⟨⟨h.1, ?_⟩, h.2⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker.1 h.2]
        exact zero_mem _
    rw [h5, h6] at h4
    change finrank K (D1 (F i)) + _ = _ at h3
    have h7 : finrank K ↥(D1 (F i) ⊓ dspan F s) ≤ finrank K (D1 (F i)) := by
      have := finite_of_le_form (D1_le_form (hF i))
      exact Submodule.finrank_mono inf_le_left
    omega
  have h8 : finrank K ((rad F s).map (con.flip (F i))) ≤
      Nat.multichoose (finrank K (dspan F (insert i s)) - finrank K (dspan F s)) e := by
    refine finrank_le_multichoose (L := L) inf_le_left hL ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ l hl
      rw [LinearMap.flip_apply, con_comm]
      exact con_dspan hx hl.2
    · rintro _ ⟨x, hx, rfl⟩
      exact con_mem (hF i) (mem_rad.1 hx).1 (add_comm 1 e)
  omega

theorem dspan_univ [Fintype ι] (F : ι → Fun σ K) :
    dspan F Finset.univ = Der 1 (Submodule.span K (Set.range F)) := by
  apply le_antisymm
  · refine iSup₂_le fun i _ => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact con_mem_der hx (Submodule.subset_span ⟨i, rfl⟩)
  · refine der_le.2 fun g hg G hG => ?_
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨i, rfl⟩ := hG
      exact le_iSup₂ (f := fun i (_ : i ∈ Finset.univ) => D1 (F i)) i (Finset.mem_univ i)
        ⟨g, hg, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add G G' _ _ hG hG' => rw [map_add]; exact add_mem hG hG'
    | smul c G _ hG => rw [map_smul]; exact Submodule.smul_mem _ c hG

theorem mem_ann_span {F : ι → Fun σ K} {g : MvPolynomial σ K} :
    g ∈ ann (Submodule.span K (Set.range F)) ↔ ∀ i, con g (F i) = 0 := by
  constructor
  · exact fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h G hG
    have : Submodule.span K (Set.range F) ≤ LinearMap.ker (con g) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    exact this hG

theorem finrank_rad_univ [Finite σ] [Fintype ι] {F : ι → Fun σ K} {e : ℕ}
    (hF : ∀ i, F i ∈ Form σ K (e + 1)) :
    finrank K (Der e (Submodule.span K (Set.range F))) + finrank K (rad F Finset.univ) =
      finrank K (Pol σ K 1) := by
  have h : Submodule.span K (Set.range F) ≤ Form σ K (e + 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [← finrank_der_add_ann h (rfl : e + 1 = e + 1)]
  have : rad F Finset.univ =
      Pol σ K 1 ⊓ (ann (Submodule.span K (Set.range F))).restrictScalars K := by
    ext x
    rw [mem_rad, Submodule.mem_inf, Submodule.restrictScalars_mem, mem_ann_span]
    simp
  rw [this]

end ZanelloLevelInterval
