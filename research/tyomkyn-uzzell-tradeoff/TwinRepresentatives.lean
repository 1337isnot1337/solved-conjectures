import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Hall.Finite

/-!
# Distinct types in blocks of single vertices

In a maximal clique-free graph an endomorphism can identify only twins.
We use this to verify the representative lemma in Section 2 of DOUBLE.md.
The finite Hall theorem is from Mathlib.
-/

namespace TwinRepresentatives
open Finset SimpleGraph
open scoped Classical

variable {V ι τ : Type*}

/-- A maximal clique-free graph agrees with its pullback along an endomorphism. -/
private theorem reflect_adj {k : ℕ} {G : SimpleGraph V}
    (hmax : Maximal (fun H : SimpleGraph V => H.CliqueFree k) G) {F : V → V}
    (hf : ∀ ⦃x y⦄, G.Adj x y → G.Adj (F x) (F y)) :
    SimpleGraph.comap F G = G := by
  have hle : G ≤ SimpleGraph.comap F G := fun _ _ h => hf h
  refine le_antisymm (hmax.2 ?_ hle) hle
  intro s hs
  have hinj : Set.InjOn F (s : Set V) := by
    intro x hx y hy he
    by_contra h
    exact (comap_adj.mp (hs.isClique hx hy h)).ne he
  apply hmax.1 (s.image F)
  refine ⟨?_, (card_image_of_injOn hinj).trans hs.card_eq⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact comap_adj.mp (hs.isClique hx hy (fun h => hab (congrArg F h)))

/-- In a minimal family violating Hall, the types can instead be matched
injectively to blocks. It suffices to check Hall for such reverse matchings. -/
private theorem hall_reverse (T : ι → Finset τ) [Finite ι]
    (h : ∀ (s : Finset ι) (m : ↥(s.biUnion T) → ↥s), Function.Injective m →
      (∀ t, t.val ∈ T (m t).val) → s.card ≤ (s.biUnion T).card) :
    ∃ f : ι → τ, Function.Injective f ∧ ∀ i, f i ∈ T i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' T).mp
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_contra fail
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_lt_of_lt (lt_of_not_ge fail))
    let R := s.erase a
    have sub : R ⊂ s := erase_ssubset ha
    have hsmall (p : Finset (↥R)) : p.card ≤ (p.biUnion fun i => T i.val).card := by
      have hp : p.image Subtype.val ⊆ R := by
        rw [image_subset_iff]
        exact fun i _ => i.property
      have := ih _ (Finset.ssubset_of_subset_of_ssubset hp sub)
      rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at this
    obtain ⟨g, hg, hm⟩ :=
      (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥R => T i.val)).mp hsmall
    have heq : univ.image g = s.biUnion T := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
      · exact fun i _ => mem_biUnion.mpr ⟨i.val, sub.1 i.property, hm i⟩
      rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe]
      have hcard : R.card + 1 = s.card := card_erase_add_one ha
      omega
    have pre (t : ↥(s.biUnion T)) : ∃ i : ↥R, g i = t.val := by
      have ht : t.val ∈ univ.image g := heq.symm ▸ t.property
      exact (mem_image.mp ht).imp fun _ hi => hi.2
    choose j hj using pre
    let m (t : ↥(s.biUnion T)) : ↥s := ⟨(j t).val, sub.1 (j t).property⟩
    refine fail (h s m ?_ ?_)
    · intro x y he
      have e : j x = j y := Subtype.ext (congrArg (fun z : ↥s => z.val) he)
      exact Subtype.ext ((hj x).symm.trans ((congrArg g e).trans (hj y)))
    · exact fun t => hj t ▸ hm (j t)

/-- Let G be maximal without a k-clique. The vertices of each chosen block
have no twins, and distinct blocks are disjoint. The type graph H permits
every adjacency of G. For a block member and any vertex outside its block,
every adjacency permitted by H is present. Then one can select a vertex
from each block, all with different types. -/
theorem exists_distinct_types [Finite ι] (G : SimpleGraph V) {k : ℕ}
    (hmax : Maximal (fun J : SimpleGraph V => J.CliqueFree k) G)
    (B : ι → Finset V) (hne : ∀ i, (B i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsingle : ∀ i, ∀ x ∈ B i, ∀ y, G.neighborSet x = G.neighborSet y → x = y)
    (H : SimpleGraph τ) (T : V → τ)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → H.Adj (T x) (T y))
    (hfull : ∀ i, ∀ x ∈ B i, ∀ y ∉ B i, H.Adj (T x) (T y) → G.Adj x y) :
    ∃ f : ι → V, (∀ i, f i ∈ B i) ∧ Function.Injective (fun i => T (f i)) := by
  let D (i : ι) := (B i).image T
  suffices ∃ g : ι → τ, Function.Injective g ∧ ∀ i, g i ∈ D i by
    obtain ⟨g, hg, hm⟩ := this
    choose f hf ht using fun i => mem_image.mp (hm i)
    exact ⟨f, hf, fun i j e => hg ((ht i).symm.trans (e.trans (ht j)))⟩
  apply hall_reverse
  intro s m hm ht
  let U := s.biUnion B
  have get (t : ↥(s.biUnion D)) : ∃ x ∈ B (m t).val, T x = t.val := mem_image.mp (ht t)
  choose v hv htype using get
  have mem {x : V} (hx : x ∈ U) : T x ∈ s.biUnion D := by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i, hi, mem_image_of_mem T hxi⟩
  let F (x : V) := if hx : x ∈ U then v ⟨T x, mem hx⟩ else x
  have preserve (x : V) : T (F x) = T x := by
    unfold F
    split
    · exact htype _
    · rfl
  have from_block {x y : V} (hx : x ∈ U) (h : G.Adj x y) : G.Adj (F x) (F y) := by
    let t : ↥(s.biUnion D) := ⟨T x, mem hx⟩
    have hfx : F x ∈ B (m t).val := by
      rw [show F x = v t from dite_eq_left hx]
      exact hv t
    apply hfull _ _ hfx
    · by_cases hy : y ∈ U
      · let u : ↥(s.biUnion D) := ⟨T y, mem hy⟩
        have htu : (m t).val ≠ (m u).val :=
          fun e => (hedge h).ne (congrArg Subtype.val (hm (Subtype.ext e)))
        rw [show F y = v u from dite_eq_left hy]
        exact disjoint_left.mp (hdis _ _ htu).symm (hv u)
      rw [show F y = y from dite_eq_right hy]
      exact fun hy' => hy (mem_biUnion.mpr ⟨_, (m t).property, hy'⟩)
    · rw [preserve, preserve]
      exact hedge h
  have forward : ∀ ⦃x y⦄, G.Adj x y → G.Adj (F x) (F y) := by
    intro x y h
    by_cases hx : x ∈ U
    · exact from_block hx h
    by_cases hy : y ∈ U
    · exact (from_block hy h.symm).symm
    simpa only [F, dite_eq_right hx, dite_eq_right hy] using h
  have reflect := reflect_adj hmax forward
  choose w hw using hne
  have hwU {i : ι} (hi : i ∈ s) : w i ∈ U := mem_biUnion.mpr ⟨i, hi, hw i⟩
  apply card_le_card_of_injOn (fun i => T (w i)) (fun _ hi => mem (hwU hi))
  intro i hi j hj he
  have eq : F (w i) = F (w j) := by
    simp only [F, dite_eq_left (hwU hi), dite_eq_left (hwU hj)]
    exact congrArg v (Subtype.ext he)
  have twin : G.neighborSet (w i) = G.neighborSet (w j) := by
    ext y
    rw [← reflect, mem_neighborSet, mem_neighborSet, comap_adj, comap_adj, eq]
  have e := hsingle i _ (hw i) _ twin
  by_contra h
  exact disjoint_left.mp (hdis i j h) (hw i) (e.symm ▸ hw j)

end TwinRepresentatives
