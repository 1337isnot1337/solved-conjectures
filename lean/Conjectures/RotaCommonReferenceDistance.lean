import Conjectures.RotaCommonReferenceDistance.Reference
import Conjectures.RotaCommonReferenceDistance.Online
import Conjectures.RotaCommonReferenceDistance.Example

/-!
# Rota's basis conjecture near a common reference basis

This module collects the results of `results/rota-basis-common-reference-distance`.  They hold for
every matroid of finite rank `n`, on any ground set.

* `exists_isTransversalDecomposition_of_distance_le` (`Reference`): `n` bases at total exchange
  distance at most `n` from one base decompose into `n` transversal bases.
* `exists_isExchangeLabelling` (`Exchange`): exchange labellings by a reference base exist.
* `exists_isTransversalDecomposition_of_sparse` (`Sparse`): the decomposition exists if the
  fundamental-circuit dependencies between special cells are sparse.
* `exists_online_placement` (`Online`): the first `n - 1` rows can be placed before the last base
  is chosen from a rank-preserving extension.
* `online_completion` (in this file): one placement serves the extensions in every universe.
* `sparse_family_spec`, `sparse_family_numbers` and `sparse_family_decomposes` (`Example`): a
  family of vector matroids with a number of special cells of order `n ^ (3 / 2)`.

The completion theorem for Latin squares (`exists_latin_injOn` in `Latin`) and the local lemma for
random bijections (`exists_bijection_avoiding` in `PermLLL`) are proved here, so no published
theorem is assumed.
-/

namespace RotaCommonReferenceDistance

open Set
open scoped Matroid

/-- **Completion by an arbitrary last base.**  The conclusion of `exists_online_placement` about
extensions follows from its first two properties alone.  The universe of the extension is
arbitrary, so one placement serves the extensions in every universe. -/
theorem online_completion {α β : Type*} (M : Matroid α) (n : ℕ) (hn : 1 ≤ n) (hr : M.eRank = n)
    (e : ZMod n → α) (he : Function.Injective e) (hB : M.IsBase (range e))
    (Bs : Fin (n - 1) → Set α) (hBs : ∀ i, M.IsBase (Bs i)) (T : Fin (n - 1) → ZMod n → α)
    (hrow : ∀ i, BijOn (T i) univ (Bs i))
    (hcol : ∀ a, M.IsBasis (range fun i => T i a) (M.closure (range e \ {e a})))
    (N : Matroid β) (f : α → β) (hf : InjOn f M.E) (hE : f '' M.E ⊆ N.E)
    (hN : N ↾ (f '' M.E) = M.map f hf) (hrN : N.eRank = M.eRank) (L : Set β) (hL : N.IsBase L) :
    ∃ t : ZMod n → β, IsTransversalDecomposition N
      (fun o : Option (Fin (n - 1)) => o.elim L fun i => f '' Bs i)
      (fun o a => o.elim (t a) fun i => f (T i a)) := by
  have hBE : range e ⊆ M.E := hB.subset_ground
  have hTE : ∀ i a, T i a ∈ M.E := fun i a =>
    (hBs i).subset_ground ((hrow i).mapsTo (mem_univ a))
  have hspan : ∀ a x, x ≠ a → e x ∈ M.closure (range fun i => T i a) := by
    intro a x hx
    rw [(hcol a).closure_eq_closure, M.closure_closure]
    exact M.mem_closure_of_mem' ⟨mem_range_self x, fun h => hx (he h)⟩ (hBE (mem_range_self x))
  have hB' : N.IsBase (f '' range e) := isBase_image_of_extension hf hN hr hrN hB
  obtain ⟨ρ, hρ⟩ := exists_isExchangeLabelling hB' hL
    (finite_of_encard_eq_coe (hB'.encard_eq_eRank.trans (hrN.trans hr)))
  have hfe : ∀ a, f (e a) ∈ f '' range e := fun a => mem_image_of_mem f (mem_range_self a)
  have hfinj : Function.Injective fun a => f (e a) := fun a b h =>
    he (hf (hBE (mem_range_self a)) (hBE (mem_range_self b)) h)
  have hc : ∀ a, Function.Injective (fun o : Option (Fin (n - 1)) =>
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
      refine N.closure_subset_closure ?_ (map_mem_closure_of_extension hf hE hN
        (range_subset_iff.2 fun i => hTE i a) (hspan a x hx))
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hc]
      exact ⟨some i, rfl⟩
    have hnone : ρ (f (e a)) ∈ c := by rw [hc]; exact ⟨none, rfl⟩
    refine injective_and_isBase_of_subset_closure hB'
      (by rw [hrN, hr, Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel hn]) hentE ?_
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
  refine ⟨fun a => ρ (f (e a)), ?_, fun a => (hc a).1, fun a => (hc a).2⟩
  rintro (_ | i)
  · refine hρ.bijOn.comp (f := fun a => f (e a)) ⟨fun a _ => hfe a, hfinj.injOn, ?_⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, mem_univ _, rfl⟩
  · exact ((hf.mono (hBs i).subset_ground).bijOn_image).comp (hrow i)

/-- Every nonreference vector of the sparse family has exactly one other label in its fundamental
circuit, namely the next residue. -/
theorem sparse_family_fundCircuit {K : Type*} [Field K] {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n)
    (i x z : ZMod n) (hx : (x - i).val < m) :
    unit K z ∈ (vectorMatroid K (ZMod n → K)).fundCircuit (entry K m i x) (range (unit K)) ↔
      z = x ∨ z = x + 1 := by
  rw [entry, ite_eq_left hx]
  exact unit_mem_fundCircuit_iff (succ_ne hm hx) z

end RotaCommonReferenceDistance
