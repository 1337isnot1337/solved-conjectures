import Conjectures.CellularCoarseStructures.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Cofinite

/-!
# Large structures give rapid filters

Theorem 1(3) of the written proof.
-/

namespace CellularCoarseStructures

open Set Cardinal Filter

/-- A filter on `ℕ` containing the cofinite sets is rapid if for every `f` it contains a set
whose increasing enumeration dominates `f`. -/
def IsRapid (F : Filter ℕ) : Prop :=
  F ≤ cofinite ∧ ∀ f : ℕ → ℕ, ∃ D ∈ F, D.Infinite ∧ ∀ n, f n ≤ Nat.nth (· ∈ D) n

theorem IsRapid.anti {F G : Filter ℕ} (h : IsRapid F) (hGF : G ≤ F) : IsRapid G :=
  ⟨hGF.trans h.1, fun f => (h.2 f).imp fun _ hD => ⟨hGF hD.1, hD.2⟩⟩

/-- The maxima of the classes of an equivalence relation. -/
def maxima (s : Setoid ℕ) : Set ℕ := {m | ∀ y, s.r m y → y ≤ m}

theorem maxima_anti {s t : Setoid ℕ} (h : s ≤ t) : maxima t ⊆ maxima s :=
  fun _ hm y hy => hm y (h hy)

theorem exists_mem_maxima {s : Setoid ℕ} (hs : ∀ x, {y | s.r x y}.Finite) (x : ℕ) :
    ∃ m ∈ maxima s, s.r x m ∧ x ≤ m := by
  obtain ⟨m, hm, hmax⟩ := (hs x).exists_le_maximal (s.refl' x)
  refine ⟨m, fun y hy => ?_, hmax.1, hm⟩
  have hy' : s.r x y := s.trans' hmax.1 hy
  rcases le_total y m with h | h
  · exact h
  · exact hmax.2 hy' h

theorem infinite_maxima {s : Setoid ℕ} (hs : ∀ x, {y | s.r x y}.Finite) :
    (maxima s).Infinite := by
  refine infinite_of_forall_exists_gt fun x => ?_
  obtain ⟨m, hm, -, hxm⟩ := exists_mem_maxima hs (x + 1)
  exact ⟨m, hm, by omega⟩

/-- If every class of `s` meets the range of the strictly increasing `f`, then the maxima of
the classes grow at least as fast as `f`. -/
theorem le_nth_maxima {s : Setoid ℕ} (hs : ∀ x, {y | s.r x y}.Finite) {f : ℕ → ℕ}
    (hf : StrictMono f) (hm : ∀ x, ∃ i, s.r x (f i)) (n : ℕ) :
    f n ≤ Nat.nth (· ∈ maxima s) n := by
  have hinf : {x | x ∈ maxima s}.Infinite := infinite_maxima hs
  set m := Nat.nth (· ∈ maxima s) with hmdef
  have hmm : StrictMono m := Nat.nth_strictMono hinf
  have hmem : ∀ k, m k ∈ maxima s := fun k => Nat.nth_mem_of_infinite hinf k
  choose g hg using fun k => hm (m k)
  have hginj : Function.Injective g := by
    intro a b hab
    have h : s.r (m a) (m b) := s.trans' (hg a) (hab ▸ s.symm' (hg b))
    exact hmm.injective (le_antisymm (hmem b _ (s.symm' h)) (hmem a _ h))
  have hle : ∀ k ≤ n, f (g k) ≤ m n := fun k hk =>
    (hmem k _ (hg k)).trans (hmm.monotone hk)
  -- the `n + 1` values `g 0, …, g n` are distinct, so one of them is at least `n`
  by_contra! hlt
  have hsub : (Finset.range (n + 1)).image g ⊆ Finset.range n := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    have := (hle k (by rw [Finset.mem_range] at hk; omega)).trans_lt hlt
    exact Finset.mem_range.2 (hf.lt_iff_lt.1 this)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hginj, Finset.card_range, Finset.card_range] at this
  omega

/-- **Theorem 1(3)**, first part: a large cellular locally finite coarse structure gives a
rapid filter. -/
theorem exists_isRapid_of_large (𝓔 : CoarseStructure) (hc : Cellular 𝓔) (hl : LocallyFinite 𝓔)
    (hL : Large 𝓔) : ∃ F : Filter ℕ, F.NeBot ∧ IsRapid F := by
  -- the entourages which are equivalence relations, as setoids
  let ι := {s : Setoid ℕ // graph s ∈ 𝓔.entourages}
  have hbase : ∀ E ∈ 𝓔.entourages, ∃ s : ι, E ⊆ graph s.1 := by
    intro E hE
    obtain ⟨F, hF, hEF, heq⟩ := hc E hE
    exact ⟨⟨⟨_, heq⟩, hF⟩, hEF⟩
  have hfin : ∀ (s : ι) x, {y | s.1.r x y}.Finite := fun s x => (hl _ s.2 x).1
  have hne : Nonempty ι := by
    obtain ⟨E, hE, -⟩ := 𝓔.cover 0 0
    exact (hbase E hE).nonempty
  have hdir : ∀ s t : ι, ∃ u : ι, s.1 ≤ u.1 ∧ t.1 ≤ u.1 := by
    intro s t
    obtain ⟨G, hG, hGsub⟩ := 𝓔.comp _ s.2 _ t.2
    obtain ⟨u, hu⟩ := hbase G hG
    refine ⟨u, fun x y h => ?_, fun x y h => ?_⟩
    · exact hu (hGsub (show (x, y) ∈ compInv (graph s.1) (graph t.1) from
        ⟨y, h, t.1.refl' y⟩))
    · exact hu (hGsub (show (x, y) ∈ compInv (graph s.1) (graph t.1) from
        ⟨x, s.1.refl' x, t.1.symm' h⟩))
  let F : Filter ℕ := (⨅ s : ι, 𝓟 (maxima s.1)) ⊓ atTop
  have hdirected : Directed (· ≥ ·) fun s : ι => 𝓟 (maxima s.1) := by
    intro s t
    obtain ⟨u, hsu, htu⟩ := hdir s t
    exact ⟨u, principal_mono.2 (maxima_anti hsu), principal_mono.2 (maxima_anti htu)⟩
  have hNeBot : F.NeBot := by
    have h1 : F = ⨅ s : ι, (𝓟 (maxima s.1) ⊓ atTop) := by
      rw [show F = (⨅ s : ι, 𝓟 (maxima s.1)) ⊓ atTop from rfl, iInf_inf]
    rw [h1]
    refine iInf_neBot_of_directed' (fun s t => ?_) fun s => ?_
    · obtain ⟨u, hu, hu'⟩ := hdirected s t
      exact ⟨u, inf_le_inf_right _ hu, inf_le_inf_right _ hu'⟩
    · refine inf_neBot_iff_frequently_left.2 fun {p} hp => ?_
      exact (Nat.frequently_atTop_iff_infinite.2 (infinite_maxima (hfin s))).mono
        fun x hx => mem_principal.1 hp hx
  refine ⟨F, hNeBot, Nat.cofinite_eq_atTop ▸ inf_le_right, fun f => ?_⟩
  set f' : ℕ → ℕ := fun n => ∑ i ∈ Finset.range (n + 1), (f i + 1) with hf'
  have hf'm : StrictMono f' := strictMono_nat_of_lt_succ fun n => by
    simp only [hf', Finset.sum_range_succ _ (n + 1)]; omega
  have hff' : ∀ n, f n ≤ f' n := fun n => by
    have : f n + 1 ≤ f' n := Finset.single_le_sum (f := fun i => f i + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self n))
    omega
  obtain ⟨E, hE, hEX⟩ := hL (range f') (infinite_range_of_injective hf'm.injective)
  obtain ⟨s, hs⟩ := hbase E hE
  refine ⟨maxima s.1, ?_, infinite_maxima (hfin s), fun n => (hff' n).trans ?_⟩
  · exact mem_inf_of_left (mem_iInf_of_mem s (mem_principal_self _))
  · refine le_nth_maxima (hfin s) hf'm (fun x => ?_) n
    have hx : x ∈ img E (range f') := hEX ▸ mem_univ x
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := hx
    exact ⟨i, s.1.symm' (hs h)⟩

/-- **Theorem 1(3)** (Problem 2.9 of Banakh and Protasov): if there is a large cellular
locally finite coarse structure on `ℕ`, then there is a rapid ultrafilter. -/
theorem exists_rapid_ultrafilter_of_large (𝓔 : CoarseStructure) (hc : Cellular 𝓔)
    (hl : LocallyFinite 𝓔) (hL : Large 𝓔) : ∃ U : Ultrafilter ℕ, IsRapid U := by
  obtain ⟨F, hF, hr⟩ := exists_isRapid_of_large 𝓔 hc hl hL
  exact ⟨Ultrafilter.of F, hr.anti (Ultrafilter.of_le F)⟩

end CellularCoarseStructures
