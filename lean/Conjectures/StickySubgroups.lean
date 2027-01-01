import Conjectures.StickySubgroups.Inner
import Conjectures.StickySubgroups.Local
import Conjectures.StickySubgroups.Sticky

/-!
# An infinite sticky subgroup that is not open

The results of `results/sticky-subgroups-not-open/PROOF.md`.  Barnea, Ershov and Weigel ask: let `U`
be a profinite group with a compactly generated topologically simple envelope.  Is every infinite
sticky subgroup of `U` open?  The answer is no (`not_question3`).

* `theorem1`: for every prime `p` there is a second countable group `G` in the class `𝒮` with a
  compact open subgroup `W` and a closed normal subgroup `W₀` of `W` such that `W₀` is infinite and
  sticky in `W`, and `W / W₀` is isomorphic to `ℤ_p` as a topological group.
* `theorem2_1` and `theorem2_2`: Theorem 2 for the same groups.
* `problem5_3` and `problem5_4`: the consequences for two problems of Caprace and Monod.

The class `𝒮` is `InS`, the definition of a sticky subgroup is `Sticky`, and the abstract
commensurator is `Comm` of the module `FreeProPPerfectAutomorphisms.Commensurator`.  The groups are
constructed in `Tree.lean` from the local data `localData p` of `Local.lean`.
-/

namespace StickySubgroups

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

variable (p : ℕ) [Fact p.Prime]

/-- The group `G` of the written proof. -/
abbrev GG : Type := (localData p).G

/-- The group `S` of the written proof, with the topology for which `W₀` is open. -/
abbrev SS : Type := (localData p).S

/-- The compact open subgroup `W` of `G`. -/
noncomputable abbrev WW : Subgroup (GG p) := (localData p).WG

/-- The subgroup `W₀` of `W`. -/
noncomputable abbrev WW0 : Subgroup (WW p) := (localData p).W0W

/-- All elements of `P₀` have finite order. -/
theorem localData_torsion : ∀ a ∈ (localData p).P0, IsOfFinOrder a :=
  fun _ h => AA.isOfFinOrder_of_mem_P0 h

/-- **Theorem 1**, for the explicit groups `G`, `W` and `W₀`. -/
theorem theorem1_explicit :
    InS (GG p) ∧ SecondCountableTopology (GG p) ∧
    IsCompact (WW p : Set (GG p)) ∧ IsOpen (WW p : Set (GG p)) ∧
    IsClosed (WW0 p : Set (WW p)) ∧ (WW0 p).Normal ∧ Infinite (WW0 p) ∧ Sticky (WW0 p) ∧
    Nonempty ((WW p ⧸ WW0 p) ≃ₜ* Multiplicative ℤ_[p]) ∧ ¬IsOpen (WW0 p : Set (WW p)) :=
  let D := localData p
  ⟨D.inS_G, inferInstance, D.isCompact_WG', D.isOpen_WG, D.isClosed_W0W, inferInstance,
    inferInstance, D.sticky_W0 (localData_torsion p), ⟨D.quotientW⟩, D.not_isOpen_W0W⟩

/-- **Theorem 1.** For every prime `p` there are a second countable group `G` in `𝒮`, a compact open
subgroup `W` of `G` and a closed normal subgroup `W₀` of `W` such that `W₀` is infinite and sticky
in `W` and `W / W₀ ≅ ℤ_p`.  Moreover `W₀` is not open in `W`, and no nontrivial element of `W`
has an open centraliser in `W`. -/
theorem theorem1 : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (W : Subgroup G) (W₀ : Subgroup W) (_ : W₀.Normal),
    InS G ∧ SecondCountableTopology G ∧ IsCompact (W : Set G) ∧ IsOpen (W : Set G) ∧
    IsClosed (W₀ : Set W) ∧ Infinite W₀ ∧ Sticky W₀ ∧
    Nonempty ((W ⧸ W₀) ≃ₜ* Multiplicative ℤ_[p]) ∧ ¬IsOpen (W₀ : Set W) ∧
    ∀ g : W, g ≠ 1 → ¬IsOpen (Subgroup.centralizer {g} : Set W) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := theorem1_explicit p
  exact ⟨GG p, inferInstance, inferInstance, inferInstance, WW p, WW0 p, h6, h1, h2, h3, h4, h5, h7,
    h8, h9, h10, fun g hg => (localData p).centralizer_not_open hg⟩

/-- Question 3 of Barnea, Ershov and Weigel: if the profinite group `U` is isomorphic to an open
subgroup of a group in `𝒮`, then every infinite sticky subgroup of `U` is open. -/
def Question3 : Prop :=
  ∀ (U : Type) [Group U] [TopologicalSpace U] [Profin U],
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (f : U →* G), InS G ∧ IsOpenEmbedding f) →
      ∀ N : Subgroup U, Infinite N → Sticky N → IsOpen (N : Set U)

instance : Profin (WW p) where

/-- The answer to Question 3 is no. -/
theorem not_question3 : ¬Question3 := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h1, -, -, h4, -, -, h7, h8, -, h10⟩ := theorem1_explicit 2
  exact h10 (h (WW 2) ⟨GG 2, inferInstance, inferInstance, (WW 2).subtype, h1,
    h4.isOpenEmbedding_subtypeVal⟩ (WW0 2) h7 h8)

/-- **Theorem 2(1).** The subgroup `S` of `G` is dense and normal, `G / S ≅ ℤ_p / ℤ`, and every
nontrivial normal subgroup of `G` contains `S`. -/
theorem theorem2_1 :
    Dense ((localData p).SG : Set (GG p)) ∧ (localData p).SG.Normal ∧
    Nonempty ((GG p ⧸ (localData p).SG) ≃* Multiplicative (Data.ZpModZ p)) ∧
    ∀ N : Subgroup (GG p), N.Normal → N ≠ ⊥ → (localData p).SG ≤ N :=
  let D := localData p
  ⟨D.dense_S, inferInstance, ⟨D.quotientG⟩, fun N _ h => D.proposition10_G N h⟩

/-- **Theorem 2(2).** With the topology of `S` for which `W₀` is a compact open subgroup, `S` is a
second countable group in `𝒮` and simple as an abstract group, and `Inn(S)` is not closed in
`Aut(S)` for the Braconnier topology.  The subgroup of `S` in the first two statements consists of
the same permutations as `W₀`, and it has the same topology as in `W`. -/
theorem theorem2_2 :
    IsCompact (((localData p).W0.subgroupOf (localData p).S : Subgroup (SS p)) : Set (SS p)) ∧
    IsOpen (((localData p).W0.subgroupOf (localData p).S : Subgroup (SS p)) : Set (SS p)) ∧
    (∃ e : (localData p).W0.subgroupOf (localData p).S ≃ₜ* WW0 p,
      ∀ s, (localData p).pm (e s) = ((s : SS p) : Equiv.Perm (localData p).Word)) ∧
    SecondCountableTopology (SS p) ∧ InS (SS p) ∧ IsSimpleGroup (SS p) ∧
    ¬IsClosed (Inn (SS p) : Set (SS p ≃ₜ* SS p)) :=
  let D := localData p
  ⟨D.isCompact_W0S', D.isOpen_W0S, ⟨D.W0SEquiv, fun _ => rfl⟩, inferInstance, D.inS_S,
    D.proposition10_S, D.not_isClosed_Inn⟩

/-- The sequence used in the written proof of Theorem 2(2): the elements
`s_m = z_∅ ^ (p ^ m)` of `S` do not converge to `1` in `S`, but the inner automorphisms `Ad(s_m)`
converge to the identity in `Aut(S)`. -/
theorem theorem2_2_sequence :
    Tendsto (fun m => innHom (SS p) ((localData p).sm m)) atTop (𝓝 1) ∧
    ¬Tendsto (localData p).sm atTop (𝓝 1) :=
  ⟨(localData p).tendsto_Ad_sm (tendsto_μ p), (localData p).not_tendsto_sm⟩

/-- Problem 5.3 of Caprace and Monod: a group in `𝒮` can have a proper dense normal subgroup.  In
this example the subgroup is simple as an abstract group. -/
theorem problem5_3 : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (N : Subgroup G),
    InS G ∧ N.Normal ∧ Dense (N : Set G) ∧ N ≠ ⊤ ∧ IsSimpleGroup N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := localData 2
  obtain ⟨t, ht⟩ := D.exists_notMem_S
  have := D.proposition10_S
  exact ⟨GG 2, inferInstance, inferInstance, D.SG, D.inS_G, inferInstance, D.dense_S,
    fun h => ht (h ▸ Subgroup.mem_top t),
    (Subgroup.subgroupOfEquivOfLe D.S_le_G).isSimpleGroup⟩

/-- Problem 5.4 of Caprace and Monod: the group of inner automorphisms of a group in `𝒮` is not
always closed in the automorphism group. -/
theorem problem5_4 : ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S),
    InS S ∧ ¬IsClosed (Inn S : Set (S ≃ₜ* S)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨SS 2, inferInstance, inferInstance, inferInstance, (localData 2).inS_S,
    (localData 2).not_isClosed_Inn⟩

/-- An element of `F` is trivial in `Comm F` if and only if its centraliser is open. -/
theorem emb_eq_one_iff {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {x : F} :
    (emb x : Comm F) = 1 ↔ IsOpen (Subgroup.centralizer {x} : Set F) := by
  constructor
  · intro h
    obtain ⟨V, hV, h⟩ := Quotient.exact h
    refine Subgroup.isOpen_mono (fun u hu => ?_) hV
    obtain ⟨v, h1, h2⟩ := h u hu
    have h3 := conjIso_rel.1 h1
    rw [← ((LocalIso.ofAut_one_rel _).1 h2).2, mul_inv_eq_iff_eq_mul] at h3
    exact Subgroup.mem_centralizer_singleton_iff.2 h3.symm
  · intro h
    refine Quotient.sound ⟨_, h, fun u hu => ⟨u, conjIso_rel.2 ?_,
      (LocalIso.ofAut_one_rel _).2 ⟨trivial, rfl⟩⟩⟩
    rw [mul_inv_eq_iff_eq_mul]
    exact (Subgroup.mem_centralizer_singleton_iff.1 hu).symm

/-- `W` is a subgroup of its abstract commensurator, as in the definition of a sticky subgroup by
Barnea, Ershov and Weigel. -/
theorem emb_injective_WW (p : ℕ) [Fact p.Prime] :
    Function.Injective (emb : WW p →* Comm (WW p)) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  by_contra h
  exact (localData p).centralizer_not_open h (emb_eq_one_iff.1 hg)

/-- The group `A` of the written proof is Hausdorff, totally disconnected and locally compact. -/
theorem AA_tdlc (p : ℕ) [Fact p.Prime] :
    T2Space (AA p) ∧ TotallyDisconnectedSpace (AA p) ∧ LocallyCompactSpace (AA p) := by
  refine ⟨AA.homeo.symm.t2Space, ?_, ?_⟩
  · have : TotallyDisconnectedSpace (ℤ_[p] × Mon × K3 p) := inferInstance
    exact AA.homeo.symm.totallyDisconnectedSpace
  · exact AA.isCompact_P.locallyCompactSpace_of_mem_nhds_of_group
      ((AA.isOpen_stabilizer AA.o).mem_nhds (one_mem _))

end StickySubgroups
