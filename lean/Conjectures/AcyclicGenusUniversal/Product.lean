import Conjectures.AcyclicGenusUniversal.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Defs

/-!
# The product `T⟨κ⟩ ⊠ P_∞`

The colouring from the proof of Lemma 2 in the written proof. A rooted tree, or a rooted forest, is given by
the order in which `v ≤ w` means that `v` is `w` or an ancestor of `w`: the elements below a node form a
finite chain. The path in the tree from an ancestor `v` to `w` is then the interval from `v` to `w`.

`product_colouring`: if `κ` uses `m` colours, then `T⟨κ⟩ ⊠ P_∞` has an acyclic colouring with `3 m`
colours that has a closed filtration.
-/

namespace AcyclicGenusUniversal

open SimpleGraph
open scoped Classical

variable {N : Type*} [PartialOrder N] {m : ℕ}

/-- `v` is a proper ancestor of `w`, and its colour does not occur on the rest of the path from `v`
to `w`. -/
def Sees (κ : N → Fin m) (v w : N) : Prop := v < w ∧ ∀ x, v < x → x ≤ w → κ v ≠ κ x

/-- The graph `T⟨κ⟩`. -/
def treeClosure (κ : N → Fin m) : SimpleGraph N where
  Adj v w := Sees κ v w ∨ Sees κ w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1.ne rfl) fun h => h.1.ne rfl⟩

/-- The strong product of a graph with the two-way infinite path. -/
def pathProduct (T : SimpleGraph N) : SimpleGraph (N × ℤ) where
  Adj a b := a ≠ b ∧ |a.2 - b.2| ≤ 1 ∧ (a.1 = b.1 ∨ T.Adj a.1 b.1)
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1, h.2.2.imp Eq.symm Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The colour `(κ(t), p mod 3)` of the vertex `(t, p)`. -/
def productColour (κ : N → Fin m) (a : N × ℤ) : Fin m × Fin 3 :=
  (κ a.1, ⟨(a.2 % 3).toNat, by omega⟩)

omit [PartialOrder N] in
lemma mod_eq {κ : N → Fin m} {a b : N × ℤ} (h : productColour κ a = productColour κ b) :
    a.2 % 3 = b.2 % 3 := by
  have h1 : (a.2 % 3).toNat = (b.2 % 3).toNat := congrArg (fun x => x.2.val) h
  omega

variable (hchain : ∀ u v w : N, u ≤ w → v ≤ w → u ≤ v ∨ v ≤ u)

include hchain in
/-- Property (2) of the written proof. -/
lemma eq_of_colour {κ : N → Fin m} {a b d : N × ℤ} (hb : (pathProduct (treeClosure κ)).Adj a b)
    (hd : (pathProduct (treeClosure κ)).Adj a d) (hba : b.1 ≤ a.1) (hda : d.1 ≤ a.1)
    (h : productColour κ b = productColour κ d) : b = d := by
  have hκ : κ b.1 = κ d.1 := congrArg Prod.fst h
  have hsee : ∀ {b : N × ℤ}, (pathProduct (treeClosure κ)).Adj a b → b.1 ≤ a.1 →
      ∀ x, b.1 < x → x ≤ a.1 → κ b.1 ≠ κ x := by
    intro b hb hba x h1 h2
    rcases hb.2.2 with h3 | h3 | h3
    · exact absurd (h1.trans_le h2) (by rw [h3]; exact lt_irrefl _)
    · exact absurd (h3.1.trans_le hba) (lt_irrefl _)
    · exact h3.2 x h1 h2
  have h1 : b.1 = d.1 := by
    by_contra hne
    rcases hchain _ _ _ hba hda with h1 | h1
    · exact hsee hb hba _ (lt_of_le_of_ne h1 hne) hda hκ
    · exact hsee hd hda _ (lt_of_le_of_ne h1 (Ne.symm hne)) hba hκ.symm
  refine Prod.ext h1 ?_
  have h2 := mod_eq h
  have h3 := abs_le.1 hb.2.1
  have h4 := abs_le.1 hd.2.1
  omega

lemma productColour_ne {κ : N → Fin m} {a b : N × ℤ} (h : (pathProduct (treeClosure κ)).Adj a b) :
    productColour κ a ≠ productColour κ b := by
  intro hc
  have hκ : κ a.1 = κ b.1 := congrArg Prod.fst hc
  rcases h.2.2 with h1 | h1 | h1
  · refine h.1 (Prod.ext h1 ?_)
    have h2 := mod_eq hc
    have h3 := abs_le.1 h.2.1
    omega
  · exact h1.2 _ h1.1 le_rfl hκ
  · exact h1.2 _ h1.1 le_rfl hκ.symm

include hchain in
/-- If `κ` has `m` colours, then `T⟨κ⟩ ⊠ P_∞` has an acyclic colouring with `3 m` colours that has a closed
filtration. -/
theorem product_colouring [Countable N] (hfin : ∀ w : N, {v | v ≤ w}.Finite) (κ : N → Fin m) :
    ∃ c : N × ℤ → Fin (3 * m), IsAcyclicColoring (pathProduct (treeClosure κ)) c ∧
      HasClosedFiltration (pathProduct (treeClosure κ)) c := by
  -- an increasing position function
  obtain ⟨e, he⟩ := exists_injective_nat N
  let pos : N → ℕ := fun w => ∑ v ∈ (hfin w).toFinset, (e v + 1)
  have hpos : ∀ {v w}, v < w → pos v < pos w := by
    intro v w h
    refine Finset.sum_lt_sum_of_subset (i := w) (fun x hx => ?_) (by simp) ?_ (by omega)
      (fun _ _ _ => Nat.zero_le _)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
      exact hx.trans h.le
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact not_le_of_gt h
  have hepos : ∀ w, e w ≤ pos w := fun w =>
    (Nat.le_succ _).trans (Finset.single_le_sum (f := fun v => e v + 1) (fun _ _ => Nat.zero_le _)
      (by simp : w ∈ (hfin w).toFinset))
  have hle : ∀ {a b : N × ℤ}, (pathProduct (treeClosure κ)).Adj a b → ¬ pos a.1 < pos b.1 →
      b.1 ≤ a.1 := by
    intro a b h h'
    rcases h.2.2 with h1 | h1 | h1
    · exact h1.ge
    · exact absurd (hpos h1.1) h'
    · exact h1.1.le
  let f : Fin m × Fin 3 ≃ Fin (3 * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
  let c : N × ℤ → Fin (3 * m) := f ∘ productColour κ
  have hproper : ∀ a b, (pathProduct (treeClosure κ)).Adj a b → c a ≠ c b := fun a b h h' =>
    productColour_ne h (f.injective h')
  refine ⟨c, ⟨hproper, fun v p hp ⟨α, β, h⟩ => ?_⟩, ?_⟩
  · obtain ⟨a, ha, hmax⟩ := p.support.toFinset.exists_max_image (fun a => pos a.1) ⟨v, by simp⟩
    rw [List.mem_toFinset] at ha
    obtain ⟨y, hy, z, hz, hyz, h1, h2⟩ := exists_two_of_cycle hp ha
    have h3 := eq_of_two (h a ha) (h y hy) (h z hz) (hproper _ _ h1) (hproper _ _ h2)
    exact hyz (eq_of_colour hchain h1 h2 (hle h1 (not_lt.2 (hmax y (List.mem_toFinset.2 hy))))
      (hle h2 (not_lt.2 (hmax z (List.mem_toFinset.2 hz)))) (f.injective h3))
  · have hQ : ∀ n : ℕ, {a : N × ℤ | pos a.1 + a.2.natAbs ≤ n}.Finite := by
      intro n
      refine Set.Finite.subset ((Set.Finite.preimage he.injOn (Set.finite_Iic n)).prod
        (Set.finite_Icc (-(n : ℤ)) n)) fun a ha => ?_
      have ha : pos a.1 + a.2.natAbs ≤ n := ha
      have := hepos a.1
      refine ⟨show e a.1 ≤ n by omega, ?_⟩
      rw [Set.mem_Icc]
      omega
    have hmem : ∀ n a, a ∈ (hQ n).toFinset ↔ pos a.1 + a.2.natAbs ≤ n := fun n a => by simp
    refine ⟨fun n => (hQ n).toFinset, fun i j hij a ha => (hmem _ _).2 (((hmem _ _).1 ha).trans hij),
      fun n u v p hp hu hv huv hl hinner ⟨α, β, h⟩ => ?_, fun a => ⟨_, (hmem _ a).2 le_rfl⟩⟩
    have hinner' : ∀ x ∈ p.support, x ≠ u → x ≠ v → n < pos x.1 + x.2.natAbs := fun x hx h1 h2 =>
      not_le.1 fun h => hinner x hx h1 h2 (Finset.mem_coe.2 ((hmem _ _).2 h))
    have hne : (p.support.toFinset.filter fun x => x ≠ u ∧ x ≠ v).Nonempty := by
      refine ⟨p.getVert 1, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (p.getVert_mem_support 1),
        fun h => ?_, fun h => ?_⟩⟩
      · have := hp.getVert_injOn (show 1 ≤ p.length by omega) (show 0 ≤ p.length by omega)
          (h.trans p.getVert_zero.symm)
        omega
      · have := hp.getVert_injOn (show 1 ≤ p.length by omega) (show p.length ≤ p.length from le_rfl)
          (h.trans p.getVert_length.symm)
        omega
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun a => pos a.1) hne
    obtain ⟨ha, hau, hav⟩ := Finset.mem_filter.1 ha
    rw [List.mem_toFinset] at ha
    obtain ⟨y, hy, z, hz, hyz, h1, h2⟩ := exists_two_of_path hp ha hau hav
    have h3 := eq_of_two (h a ha) (h y hy) (h z hz) (hproper _ _ h1) (hproper _ _ h2)
    -- a neighbour with a larger position is an end, and it is too far away
    have key : ∀ y ∈ p.support, (pathProduct (treeClosure κ)).Adj a y → ¬ pos a.1 < pos y.1 := by
      intro y hy hay hlt
      have h4 : y = u ∨ y = v := by
        by_contra h4
        push Not at h4
        exact absurd (hmax y (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hy, h4⟩)) (not_le.2 hlt)
      have h5 : pos y.1 + y.2.natAbs ≤ n := by
        rcases h4 with rfl | rfl
        · exact (hmem _ _).1 (Finset.mem_coe.1 hu)
        · exact (hmem _ _).1 (Finset.mem_coe.1 hv)
      have h6 := hinner' a ha hau hav
      have h7 := abs_le.1 hay.2.1
      omega
    exact hyz (eq_of_colour hchain h1 h2 (hle h1 (key y hy h1)) (hle h2 (key z hz h2))
      (f.injective h3))

end AcyclicGenusUniversal
