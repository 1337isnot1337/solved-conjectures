import Conjectures.RotaFlagBlockTilings
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
From adapted, indexed bases to the layered inputs of the prescribed-block
transfer. Uses Farzan Ahmed Hossain's formalization (#2695) of the repository's
flag transfer. The square Rota assumptions on nonunit layers are retained.
-/
namespace RotaFlagBlockTilings
open Matroid Finset
variable {α β E : Type*} [Fintype α] [Fintype β]

/-- A row adapted to two consecutive flag sets has a base in the quotient.
Flatness and finiteness of the ambient ground set are unnecessary. -/
lemma adapted_quotient (M : Matroid E) {B X Y : Set E} (hXY : X ⊆ Y)
    (hX : M.IsBasis (B ∩ X) X) (hY : M.IsBasis (B ∩ Y) Y) :
    ((M ↾ Y) ／ X).IsBase ((B ∩ Y) \ X) := by
  have hX' : (M ↾ Y).IsBasis (B ∩ X) X :=
    (Matroid.isBasis_restrict_iff hY.subset_ground).mpr ⟨hX, hXY⟩
  have hY' : (M ↾ Y).IsBasis (B ∩ Y) Y :=
    (Matroid.isBasis_restrict_iff hY.subset_ground).mpr ⟨hY, Set.Subset.rfl⟩
  rw [← Matroid.isBasis_ground_iff, Matroid.contract_ground, Matroid.restrict_ground_eq]
  apply hY'.contract_isBasis hX'
  apply hY'.indep.subset
  exact Set.union_subset Set.sdiff_subset (fun _ hx => ⟨hx.1, hXY hx.2⟩)

/-- Enumerate the occurrences in one layer by its stated finite quotient rank. -/
lemma index_adapted_layer (M : Matroid E) {r : ℕ} (F : Fin (r + 1) → Set E)
    (hmono : Monotone F) {B : Set E} (had : ∀ i, M.IsBasis (B ∩ F i) (F i))
    (j : Fin r) (d : ℕ) (hrk : (layerQuot M F j).eRank = d) :
    ∃ x : Fin d → E, (Function.Injective x ∧ (layerQuot M F j).IsBase (Set.range x)) ∧
      Set.range x = (B ∩ F j.succ) \ F j.castSucc := by
  classical
  let S := (B ∩ F j.succ) \ F j.castSucc
  have hb : (layerQuot M F j).IsBase S :=
    adapted_quotient M (hmono (show j.castSucc ≤ j.succ from Fin.castSucc_lt_succ.le)) (had _) (had _)
  have hc : S.encard = d := hb.encard_eq_eRank.trans hrk
  let := (Set.finite_of_encard_eq_coe hc).fintype
  have hc' : Fintype.card S = d := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard, hc]
    simp
  let e := (Fintype.equivFinOfCardEq hc').symm
  let f := fun i => (e i).val
  have he : Set.range f = S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  exact ⟨f, ⟨Subtype.val_injective.comp e.injective, he.symm ▸ hb⟩, he⟩

/-- Rota transfer directly on the original row indices. Each row's slots
are permuted, so even elements shared by several rows retain their labels.
No separate injectivity hypothesis is needed for rows of the given length. -/
theorem adapted_flag_transfer (M : Matroid E) (r n : ℕ) (F : Fin (r + 1) → Set E)
    (hmono : Monotone F) (hF0 : M.IsBasis ∅ (F 0)) (hlast : F (Fin.last r) = M.E)
    (d : Fin r → ℕ) (hd : ∀ j, 0 < d j) (hsum : ∑ j, d j = n)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n)
    (hrk : ∀ j, (layerQuot M F j).eRank = d j)
    (b : α → β → E)
    (had : ∀ a i, M.IsBasis (Set.range (b a) ∩ F i) (F i))
    (ord : List (Fin r)) (hnodup : ord.Nodup) (hmem : ∀ j, j ∈ ord ↔ 2 ≤ d j)
    (hdvd : ∀ j ∈ ord, d j ∣ n)
    (hres : ∀ (l₁ : List (Fin r)) (j : Fin r) (l₂ : List (Fin r)), ord = l₁ ++ j :: l₂ →
      2 * d j * (l₁.map d).sum ≤ n)
    (hrota : ∀ j ∈ ord, SquareRota (layerQuot M F j) (d j)) :
    ∃ σ : α → Equiv.Perm β, ∀ c : β,
      Function.Injective (fun a => b a (σ a c)) ∧
      M.IsBase (Set.range fun a => b a (σ a c)) := by
  classical
  choose x hx he using fun a j =>
    index_adapted_layer M F hmono (had a) j (d j) (hrk j)
  obtain ⟨τ, hτ⟩ := flag_transfer M r n F hmono hF0 hlast d hd hsum hα hβ x hx
    ord hnodup hmem hdvd hres hrota
  have pick : ∀ a c, ∃ u, b a u = x a (τ a c).1 (τ a c).2 := by
    intro a c
    have hin := Set.mem_range_self (f := x a (τ a c).1) (τ a c).2
    rw [he] at hin
    exact hin.1.1
  choose u hu using pick
  have hperm : ∀ a, Function.Bijective (u a) := by
    intro a
    apply Finite.injective_iff_bijective.mp
    intro c c' h
    have hi := (layered_row_isBase M F hmono hF0 hlast d (x a) (hx a)).1
    apply (τ a).injective
    apply hi
    change x a (τ a c).1 (τ a c).2 = x a (τ a c').1 (τ a c').2
    rw [← hu, ← hu, h]
  refine ⟨fun a => Equiv.ofBijective (u a) (hperm a), fun c => ?_⟩
  have hcol : (fun a => b a (u a c)) = (fun a => x a (τ a c).1 (τ a c).2) :=
    funext fun a => hu a c
  exact hcol.symm ▸ hτ c

end RotaFlagBlockTilings
