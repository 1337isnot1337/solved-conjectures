import Conjectures.RotaCommonReferenceDistance.Sparse
import Mathlib.Combinatorics.Matroid.Map

/-!
# An online last row

The first `n - 1` rows are placed by a cyclic Latin square with nonzero shifts.  The column with
missing label `a` is then a basis of the hyperplane spanned by the other labels.  In every
rank-preserving extension an exchange labelling of the last base completes all columns.
-/

open Set
open scoped Matroid

namespace RotaCommonReferenceDistance

variable {α : Type*}

/-- The nonzero residue `d` is forbidden for row `i`: some special cell of the row, with label
`x`, has the label `x + d` in its fundamental circuit. -/
def Forbidden {ι : Type*} {n : ℕ} (M : Matroid α) (e : ZMod n → α) (r : ι → α → α) (i : ι)
    (d : ZMod n) : Prop :=
  d ≠ 0 ∧ ∃ x, r i (e x) ≠ e x ∧ e (x + d) ∈ M.fundCircuit (r i (e x)) (range e)

/-- Closures are preserved by an extension of a matroid along `f`. -/
lemma map_mem_closure_of_extension {β : Type*} {M : Matroid α} {N : Matroid β} {f : α → β}
    (hf : InjOn f M.E) (hE : f '' M.E ⊆ N.E) (hN : N ↾ (f '' M.E) = M.map f hf) {X : Set α}
    (hX : X ⊆ M.E) {x : α} (hx : x ∈ M.closure X) : f x ∈ N.closure (f '' X) := by
  have h1 : f x ∈ (M.map f hf).closure (f '' X) := by
    rw [M.map_closure_eq]
    exact mem_image_of_mem f (M.closure_subset_closure (subset_preimage_image f X) hx)
  rw [← hN, N.restrict_closure_eq (image_mono hX) hE] at h1
  exact h1.1

/-- A base stays a base in a rank-preserving extension. -/
lemma isBase_image_of_extension {β : Type*} {M : Matroid α} {N : Matroid β} {f : α → β}
    (hf : InjOn f M.E) (hN : N ↾ (f '' M.E) = M.map f hf) {n : ℕ}
    (hr : M.eRank = n) (hrN : N.eRank = M.eRank) {B : Set α} (hB : M.IsBase B) :
    N.IsBase (f '' B) := by
  have h1 : (N ↾ (f '' M.E)).IsBase (f '' B) := by rw [hN]; exact hB.map hf
  have h2 : N.Indep (f '' B) := h1.indep.of_restrict
  obtain ⟨B', hB', hBB'⟩ := h2.exists_isBase_superset
  have h3 : B'.encard = n := hB'.encard_eq_eRank.trans (hrN.trans hr)
  have h4 : (f '' B).encard = n := by
    rw [(hf.mono hB.subset_ground).encard_image, hB.encard_eq_eRank, hr]
  rwa [(finite_of_encard_eq_coe h3).eq_of_subset_of_encard_le' hBB' (by rw [h3, h4])]

/-- **The online last-row theorem.**  Let `M` have rank `n ≥ 2` and a reference base labelled by
the residues modulo `n`.  Let `r i` be exchange labellings of `n - 1` input bases.  Suppose that
every row has at most `m` special cells, that the dependency digraph has all outdegrees at most
`D`, and that `U` bounds the number of forbidden residues of each row and the number of rows
forbidding each residue.  If `128 U ≤ n - 1` and `(1024 m + 4) D ≤ n - 1`, then the `n - 1` rows
have a placement `T` in `n` columns such that the following holds.

* The entries of column `a` are distinct and form a basis of the flat spanned by the reference
  elements other than `e a`.
* For every rank-preserving extension `N` of `M` (along an injection `f` of the ground set) and
  every base `L` of `N`, the row `L` can be placed so that all `n` columns are bases of `N`. -/
theorem exists_online_placement (M : Matroid α) (n : ℕ) (hn : 2 ≤ n) (hr : M.eRank = n)
    (e : ZMod n → α) (he : Function.Injective e) (hB : M.IsBase (range e))
    (Bs : Fin (n - 1) → Set α) (hBs : ∀ i, M.IsBase (Bs i)) (r : Fin (n - 1) → α → α)
    (hrl : ∀ i, IsExchangeLabelling M (range e) (Bs i) (r i)) (m D U : ℕ)
    (hm : ∀ i, {x | Special (range e) r (i, x)}.ncard ≤ m)
    (hD : ∀ c, {c' | Arc M (range e) r c c'}.ncard ≤ D)
    (hUr : ∀ i, {d | Forbidden M e r i d}.ncard ≤ U)
    (hUc : ∀ d, {i | Forbidden M e r i d}.ncard ≤ U)
    (hU : 128 * U ≤ n - 1) (hmD : (1024 * m + 4) * D ≤ n - 1) :
    ∃ T : Fin (n - 1) → ZMod n → α,
      (∀ i, BijOn (T i) univ (Bs i)) ∧
      (∀ a, Function.Injective (fun i => T i a) ∧
        M.IsBasis (range fun i => T i a) (M.closure (range e \ {e a}))) ∧
      ∀ {β : Type*} (N : Matroid β) (f : α → β) (hf : InjOn f M.E), f '' M.E ⊆ N.E →
        N ↾ (f '' M.E) = M.map f hf → N.eRank = M.eRank → ∀ L, N.IsBase L →
          ∃ t : ZMod n → β, IsTransversalDecomposition N
            (fun o : Option (Fin (n - 1)) => o.elim L fun i => f '' Bs i)
            (fun o a => o.elim (t a) fun i => f (T i a)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hN1 : 0 < n - 1 := by omega
  have heB : ∀ x, e x ∈ range e := mem_range_self
  have hBE : range e ⊆ M.E := hB.subset_ground
  have hrE : ∀ i x, r i (e x) ∈ M.E := fun i x =>
    (hBs i).subset_ground ((hrl i).bijOn.mapsTo (heB x))
  have hsp : ∀ i x, r i (e x) ≠ e x →
      r i (e x) ∉ range e ∧ e x ∈ M.fundCircuit (r i (e x)) (range e) := fun i x hx =>
    ⟨(hrl i).notMem (heB x) hx, (hrl i).mem_fundCircuit hB (heB x) hx⟩
  obtain ⟨D', hD', h4, h5⟩ := exists_outdegree (finite_range e) hN1 hm hD hmD (by norm_num)
  have hnR : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast hN1
  have hn2 : (n : ℝ) ≤ 2 * (n - 1 : ℕ) := by
    have : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast this
  have h4R : 4 * (D' : ℝ) < (n - 1 : ℕ) := by exact_mod_cast h4
  have h5R : (1024 * (m : ℝ) + 4) * D' ≤ (n - 1 : ℕ) := by exact_mod_cast h5
  have hUR : 128 * (U : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast hU
  obtain ⟨w1, w2⟩ := weight_le (N := (n - 1 : ℕ)) (n := n) (m := m) (D := D') (c := 2)
    (δ := 1 / 32) hnR (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn2 h4R (by nlinarith)
  have w3 : (U : ℝ) * (4 / (n - 1 : ℕ)) ≤ 1 / 32 := by
    rw [← mul_div_assoc, div_le_iff₀ hnR]; linarith
  let forb : Finset (Fin (n - 1) × ZMod n) :=
    Finset.univ.filter fun p => Forbidden M e r p.1 p.2
  obtain ⟨σ, hσ, hσK, hσf, hcl⟩ := exists_shifts_closure he hB hrE hsp
    (Finset.univ.erase 0) (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp [ZMod.card])
    forb (m := m) (D := D') (U := U) hm hD'
    (by
      intro i
      refine le_trans ?_ (hUr i)
      rw [← ncard_coe_finset]
      refine ncard_le_ncard_of_injOn Prod.snd ?_ ?_ (toFinite _)
      · intro p hp
        obtain ⟨h1, rfl⟩ : Forbidden M e r p.1 p.2 ∧ p.1 = i := by simpa [forb] using hp
        exact h1
      · intro p hp q hq h
        have h1 : p.1 = i := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        have h2 : q.1 = i := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
        exact Prod.ext (h1.trans h2.symm) h)
    (by
      intro d
      refine le_trans ?_ (hUc d)
      rw [← ncard_coe_finset]
      refine ncard_le_ncard_of_injOn Prod.fst ?_ ?_ (toFinite _)
      · intro p hp
        obtain ⟨h1, rfl⟩ : Forbidden M e r p.1 p.2 ∧ p.2 = d := by simpa [forb] using hp
        exact h1
      · intro p hp q hq h
        have h1 : p.2 = d := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        have h2 : q.2 = d := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
        exact Prod.ext h (h1.trans h2.symm))
    (by rw [Fintype.card_fin]; exact w1) (by rw [Fintype.card_fin]; linarith)
    (by
      intro σ hσ hK hf a j hne z hz _
      have hza : z ≠ a := by
        rintro rfl
        refine hf j (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.ne_of_mem_erase (hK j),
          z - σ j, hne, ?_⟩)
        rwa [sub_add_cancel]
      have h1 : Finset.univ.image σ = Finset.univ.erase 0 := by
        apply Finset.eq_of_subset_of_card_le
        · intro d hd
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hd
          exact hK i
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_image_of_injective _ hσ]
          simp [ZMod.card]
      have h2 : a - z ∈ Finset.univ.image σ := by
        rw [h1]
        exact Finset.mem_erase.2 ⟨sub_ne_zero.2 hza.symm, Finset.mem_univ _⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h2
      exact ⟨k, by rw [hk]; ring⟩)
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => Finset.ne_of_mem_erase (hσK i)
  have hσs : ∀ d : ZMod n, d ≠ 0 → ∃ k, σ k = d := by
    have h1 : Finset.univ.image σ = Finset.univ.erase 0 := by
      apply Finset.eq_of_subset_of_card_le
      · intro d hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hd
        exact hσK i
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_image_of_injective _ hσ]
        simp [ZMod.card]
    intro d hd
    have h2 : d ∈ Finset.univ.image σ := by
      rw [h1]; exact Finset.mem_erase.2 ⟨hd, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h2
    exact ⟨k, hk⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin (n - 1) → ZMod n → α, ∀ i a, T i a = r i (e (a - σ i)) :=
    ⟨_, fun _ _ => rfl⟩
  have hTE : ∀ i a, T i a ∈ M.E := fun i a => by rw [hT]; exact hrE _ _
  have hcE : ∀ a, (range fun i => T i a) ⊆ M.E := fun a =>
    range_subset_iff.2 fun i => hTE i a
  have hspan : ∀ a x, x ≠ a → e x ∈ M.closure (range fun i => T i a) := by
    intro a x hx
    obtain ⟨k, hk⟩ := hσs (a - x) (sub_ne_zero.2 hx.symm)
    have h1 := hcl a k
    rw [hk, sub_sub_cancel] at h1
    simpa only [hT] using h1
  have hrow : ∀ i, BijOn (T i) univ (Bs i) := by
    intro i
    have h1 : BijOn (fun a => e (a - σ i)) univ (range e) := by
      refine ⟨fun a _ => heB _, fun a _ b _ hab => sub_left_injective (he hab), ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ⟨x + σ i, mem_univ _, by simp⟩
    have h2 : T i = r i ∘ fun a => e (a - σ i) := funext fun a => hT i a
    rw [h2]
    exact (hrl i).bijOn.comp h1
  refine ⟨T, hrow, fun a => ?_, ?_⟩
  · -- the incomplete column together with `e a` is a base
    let ent : Option (Fin (n - 1)) → α := fun o => o.elim (e a) fun i => T i a
    have hentE : ∀ o, ent o ∈ M.E := by
      rintro (_ | i)
      · exact hBE (heB a)
      · exact hTE i a
    obtain ⟨h1, h2⟩ := injective_and_isBase_of_subset_closure (J := Option (Fin (n - 1))) hB
      (by rw [hr, Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel (by omega)]) hentE (by
        rintro _ ⟨x, rfl⟩
        by_cases hx : x = a
        · subst hx
          exact M.mem_closure_of_mem' ⟨none, rfl⟩ (hBE (heB _))
        · exact M.closure_subset_closure (by rintro _ ⟨i, rfl⟩; exact ⟨some i, rfl⟩) (hspan a x hx))
    refine ⟨fun i j hij => Option.some_injective _ (h1 hij), ?_⟩
    refine (h2.indep.subset (by rintro _ ⟨i, rfl⟩; exact ⟨some i, rfl⟩)).isBasis_of_subset_of_subset_closure
      ?_ ?_
    · rintro _ ⟨i, rfl⟩
      have hlab : a - σ i ≠ a := fun h => hσ0 i (by simpa using h)
      have hmem : e (a - σ i) ∈ M.closure (range e \ {e a}) :=
        M.mem_closure_of_mem' ⟨heB _, fun h => hlab (he h)⟩ (hBE (heB _))
      dsimp only
      rw [hT]
      by_cases hne : r i (e (a - σ i)) = e (a - σ i)
      · rwa [hne]
      · have hC := hB.fundCircuit_isCircuit (hrE i (a - σ i)) (hsp _ _ hne).1
        refine M.closure_subset_closure ?_ (hC.mem_closure_sdiff_singleton_of_mem
          (M.mem_fundCircuit _ _))
        rintro y ⟨hy, hye⟩
        refine ⟨(mem_insert_iff.1 (M.fundCircuit_subset_insert _ _ hy)).resolve_left hye, ?_⟩
        rintro rfl
        refine hσf i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ0 i, a - σ i, hne, ?_⟩)
        rwa [sub_add_cancel]
    · refine M.closure_subset_closure_of_subset_closure ?_
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      exact hspan a x fun h => hx (by rw [h]; rfl)
  · intro β N f hf hE hN hrN L hL
    have hB' : N.IsBase (f '' range e) := isBase_image_of_extension hf hN hr hrN hB
    obtain ⟨ρ, hρ⟩ := exists_isExchangeLabelling hB' hL ((finite_range e).image f)
    have hfe : ∀ a, f (e a) ∈ f '' range e := fun a => mem_image_of_mem f (heB a)
    have hfinj : Function.Injective fun a => f (e a) := fun a b h =>
      he (hf (hBE (heB a)) (hBE (heB b)) h)
    have hcol : ∀ a, Function.Injective (fun o : Option (Fin (n - 1)) =>
          o.elim (ρ (f (e a))) fun i => f (T i a)) ∧
        N.IsBase (range fun o : Option (Fin (n - 1)) =>
          o.elim (ρ (f (e a))) fun i => f (T i a)) := by
      intro a
      have hentE : ∀ o : Option (Fin (n - 1)), (o.elim (ρ (f (e a))) fun i => f (T i a)) ∈ N.E := by
        rintro (_ | i)
        · exact hL.subset_ground (hρ.bijOn.mapsTo (hfe a))
        · exact hE (mem_image_of_mem f (hTE i a))
      obtain ⟨c, hc⟩ : ∃ c : Set β, c = range fun o : Option (Fin (n - 1)) =>
        o.elim (ρ (f (e a))) fun i => f (T i a) := ⟨_, rfl⟩
      have hsub : c ⊆ N.closure c := N.subset_closure _ (by
        rw [hc]; rintro _ ⟨o, rfl⟩; exact hentE o)
      have h1 : ∀ x, x ≠ a → f (e x) ∈ N.closure c := by
        intro x hx
        refine N.closure_subset_closure ?_
          (map_mem_closure_of_extension hf hE hN (hcE a) (hspan a x hx))
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [hc]
        exact ⟨some i, rfl⟩
      have hnone : ρ (f (e a)) ∈ c := by rw [hc]; exact ⟨none, rfl⟩
      refine injective_and_isBase_of_subset_closure hB'
        (by rw [hrN, hr, Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel (by omega)])
        hentE ?_
      rw [← hc]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      by_cases hx : x = a
      · subst hx
        by_cases hne : ρ (f (e x)) = f (e x)
        · exact hsub (hne ▸ hnone)
        · have hC := hB'.fundCircuit_isCircuit (hL.subset_ground (hρ.bijOn.mapsTo (hfe x)))
            (hρ.notMem (hfe x) hne)
          refine N.closure_subset_closure_of_subset_closure ?_
            (hC.mem_closure_sdiff_singleton_of_mem (hρ.mem_fundCircuit hB' (hfe x) hne))
          rintro y ⟨hy, hyx⟩
          rcases mem_insert_iff.1 (N.fundCircuit_subset_insert _ _ hy) with rfl | ⟨_, ⟨z, rfl⟩, rfl⟩
          · exact hsub hnone
          · exact h1 z fun h => hyx (by rw [h]; rfl)
      · exact h1 x hx
    refine ⟨fun a => ρ (f (e a)), ?_, fun a => (hcol a).1, fun a => (hcol a).2⟩
    rintro (_ | i)
    · refine hρ.bijOn.comp (f := fun a => f (e a)) ⟨fun a _ => hfe a, hfinj.injOn, ?_⟩
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, mem_univ _, rfl⟩
    · exact ((hf.mono (hBs i).subset_ground).bijOn_image).comp (hrow i)

end RotaCommonReferenceDistance
