import StarTransfer
import StarBlocks

/-!
# Finite maxima for generalized stars

The two maxima in equation (2) of reduction.md are attained. The block
construction also bounds a third maximum with an extra link condition.
-/

namespace Stars
open Finset

variable {r n i k t : ℕ}

/-- Maximum over all assignments to S, including ones absent from R. -/
def conditionalSupport (R : Finset (Fin r → Fin n)) (S : Finset (Fin r)) (y : Fin r) : ℕ :=
  (univ : Finset (↥S → Fin n)).sup fun a =>
    ((R.filter fun x => (fun j : ↥S => x j) = a).image fun x => x y).card

theorem conditionalSupport_le (R : Finset (Fin r → Fin n)) (S : Finset (Fin r))
    (y : Fin r) (b : ℕ) :
    conditionalSupport R S y ≤ b ↔ ∀ x ∈ R, ((fiber R S x).image fun z => z y).card ≤ b := by
  have eq (x : Fin r → Fin n) : (R.filter fun z => (fun j : ↥S => z j) =
      (fun j : ↥S => x j)) = fiber R S x := by
    ext z
    rw [mem_filter, mem_fiber]
    exact and_congr_right fun _ => ⟨fun h j hj => (congrFun h ⟨j,hj⟩).symm,
      fun h => funext fun j => (h j j.property).symm⟩
  rw [conditionalSupport, Finset.sup_le_iff]
  constructor
  · intro h x _
    simpa only [eq x] using h (fun j => x j) (mem_univ _)
  intro h a _
  rcases (R.filter fun x => (fun j : ↥S => x j) = a).eq_empty_or_nonempty with ha | ⟨x,hx⟩
  · simp [ha]
  obtain ⟨inR, same⟩ := mem_filter.mp hx
  rw [← same, eq]
  exact h x inR

/-- Equation (1) with one-based positions and a maximum over assignments. -/
theorem obstructing_iff (R : Finset (Fin r → Fin n)) (d : ℕ → ℕ) :
    Obstructing R d ↔ ∀ l : List (Fin r), l.Nodup → l.toFinset = univ →
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
        ∃ y, l[j-1]? = some y ∧ conditionalSupport R (l.take i).toFinset y ≤
          ∏ u ∈ Ico i j, d u := by
  simp only [Obstructing, conditionalSupport_le, blockProduct, Fintype.card_fin]

open scoped Classical

private theorem greatest_card {A : Type*} [Fintype A] [DecidableEq A] (P : Finset A → Prop)
    [DecidablePred P] (ne : ∃ X, P X) :
    IsGreatest {m : ℕ | ∃ X, P X ∧ X.card = m} ((univ.filter P).sup card) := by
  obtain ⟨X, hx⟩ := ne
  obtain ⟨Y, hy, best⟩ := exists_max_image (univ.filter P) card
    ⟨X, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  refine ⟨⟨Y, (mem_filter.mp hy).2, le_antisymm (le_sup hy) (Finset.sup_le best)⟩, ?_⟩
  rintro m ⟨Z, hz, rfl⟩
  exact Finset.le_sup (mem_filter.mpr ⟨mem_univ _, hz⟩)

/-- Extremal number for the forbidden generalized star on n host vertices. -/
noncomputable def starMaximum (r n : ℕ) (d : ℕ → ℕ) : ℕ :=
  (univ.filter fun E : Finset (Finset (Fin n)) => Uniform E r ∧ ¬ HasStar E r d).sup card

/-- Largest obstructing relation on r coordinates over n symbols. -/
noncomputable def relationMaximum (r n : ℕ) (d : ℕ → ℕ) : ℕ :=
  (univ.filter fun R : Finset (Fin r → Fin n) => Obstructing R d).sup card

theorem starMaximum_isGreatest (r n : ℕ) (d : ℕ → ℕ) (pos : ∀ k ∈ Ico 1 r, 0 < d k) :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (Fin n)),
      (Uniform E r ∧ ¬ HasStar E r d) ∧ E.card = m} (starMaximum r n d) := by
  refine greatest_card (fun E : Finset (Finset (Fin n)) => Uniform E r ∧ ¬ HasStar E r d) ?_
  refine ⟨∅, by simp [Uniform], ?_⟩
  rintro ⟨U, b⟩
  obtain ⟨P, W, _, _, last⟩ := b.at_level pos (by simp) (by simp) (le_refl r)
  rw [Nat.sub_self] at last
  cases last with | leaf edge => exact notMem_empty _ edge

/-- The n constant rows have support one at every realized nonempty prefix. -/
private theorem diagonal (r n : ℕ) (d : ℕ → ℕ) (split : ∃ i ∈ Ico 1 r, 1 < d i) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧ R.card = n := by
  obtain ⟨i, hi, many⟩ := split
  obtain ⟨lo, lt⟩ := mem_Ico.mp hi
  let c := fun a : Fin n => (fun _ : Fin r => a)
  have inj : Function.Injective c := fun _ _ h => congrFun h ⟨0, by omega⟩
  refine ⟨univ.image c, ?_, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]⟩
  intro l nd all
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  refine ⟨i, i+1, lo, Nat.lt_succ_self _, by rw [Fintype.card_fin]; omega,
    many, l[i]'(by omega), List.getElem?_eq_getElem (by omega), ?_⟩
  have nonempty : (l.take i).toFinset.Nonempty := by
    rw [← card_pos, List.toFinset_card_of_nodup (show (l.take i).Nodup from nd.take),
      List.length_take]
    omega
  obtain ⟨y, hy⟩ := nonempty
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  refine le_trans (card_le_card (t := {a}) ?_) (by simpa [blockProduct] using many.le)
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  obtain ⟨hw, agree⟩ := mem_fiber.mp hw
  obtain ⟨b, _, rfl⟩ := mem_image.mp hw
  exact mem_singleton.mpr (agree y hy).symm

theorem relationMaximum_isGreatest (r n : ℕ) (d : ℕ → ℕ) (split : ∃ i ∈ Ico 1 r, 1 < d i) :
    IsGreatest {m : ℕ | ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧ R.card = m}
      (relationMaximum r n d) := by
  obtain ⟨R, obs, _⟩ := diagonal r n d split
  exact greatest_card _ ⟨R, obs⟩

/-- Equation (2) for the two attained maxima. -/
theorem maxima_reduction (r n : ℕ) (d : ℕ → ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i) :
    starMaximum r n d ≤ upperFactor r * relationMaximum r n d ∧
    relationMaximum r n d ≤ realizationFactor r * starMaximum r n d := by
  have ex := starMaximum_isGreatest r n d pos
  have rel := relationMaximum_isGreatest r n d split
  obtain ⟨extract, construct⟩ := finite_reduction r n d room pos split
  constructor
  · obtain ⟨E, ⟨u, free⟩, cardE⟩ := ex.1
    obtain ⟨R, obs, size⟩ := extract E u free
    exact cardE.ge.trans (size.trans (Nat.mul_le_mul_left _ (rel.2 ⟨R, obs, rfl⟩)))
  obtain ⟨R, obs, cardR⟩ := rel.1
  obtain ⟨E, u, free, size⟩ := construct R obs
  exact cardR.ge.trans (size.trans (Nat.mul_le_mul_left _ (ex.2 ⟨E, ⟨u, free⟩, rfl⟩)))

theorem maxima_nonempty (r n : ℕ) (d : ℕ → ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i) :
    n ≤ relationMaximum r n d ∧ 0 < starMaximum r n d := by
  have lower := (relationMaximum_isGreatest r n d split).2 (diagonal r n d split)
  have upper := (maxima_reduction r n d room pos split).2
  obtain ⟨i, hi, _⟩ := split
  have := mem_Ico.mp hi
  exact ⟨lower, Nat.pos_of_mul_pos_left ((by omega : 0 < n).trans_le (lower.trans upper))⟩

/-- The maximum under the link support condition alone. -/
noncomputable def linkMaximum (r n i t : ℕ) : ℕ :=
  (univ.filter fun E : Finset (Finset (Fin n)) => Uniform E r ∧ ShortLinks E i t).sup card

theorem linkMaximum_isGreatest (r n i t : ℕ) :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (Fin n)),
      (Uniform E r ∧ ShortLinks E i t) ∧ E.card = m} (linkMaximum r n i t) := by
  refine greatest_card (fun E : Finset (Finset (Fin n)) => Uniform E r ∧ ShortLinks E i t) ?_
  exact ⟨∅, by simp [Uniform, ShortLinks]⟩

theorem linkMaximum_bound (r n i t : ℕ) :
    linkMaximum r n i t * r.choose i ≤ n.choose i * t.choose (r-i) := by
  obtain ⟨E, ⟨u, cap⟩, size⟩ := (linkMaximum_isGreatest r n i t).1
  rw [← size]
  exact cap.edge_bound u

theorem linkMaximum_le (d : ℕ → ℕ) (pos : ∀ j ∈ Ico 1 r, 0 < d j)
    (lo : 1 ≤ i) (hi : i < r) (small : t < continuationSize d i r) :
    linkMaximum r n i t ≤ starMaximum r n d := by
  obtain ⟨E, ⟨u, cap⟩, size⟩ := (linkMaximum_isGreatest r n i t).1
  exact (starMaximum_isGreatest r n d pos).2 ⟨E, ⟨u, cap.avoids d pos lo hi small⟩, size⟩

/-- Polynomial blocks give a lower bound on the unrestricted extremal number. -/
theorem polynomial_maximum_lower (K : Type*) [Field K] [Fintype K] (d : ℕ → ℕ)
    (pos : ∀ j ∈ Ico 1 r, 0 < d j) (lo : 1 ≤ i) (hi : i < r) (rk : r ≤ k)
    (enough : k ≤ Fintype.card K) (fit : k * Fintype.card K ≤ n)
    (small : k-i < continuationSize d i r) :
    ((Fintype.card K)^i + (if i = 1 then 0 else k)) * k.choose r ≤ starMaximum r n d := by
  obtain ⟨E, u, free, _, size⟩ := polynomial_block_lower K d pos lo hi rk enough fit small
  exact (starMaximum_isGreatest r n d pos).2 ⟨E, ⟨u, free⟩, size⟩

/-- Exact maximum under the pair link restriction alone, independent of d. -/
theorem plane_maximum {q : ℕ} (K : Type*) [Field K] [Fintype K]
    (order : Fintype.card K = q) (hi : 2 < r) (rk : r ≤ q) :
    linkMaximum r (q^2) 2 (q-2) = (q^2+q) * q.choose r := by
  -- The plane comparison in StarBlocks also gives avoidance. For this
  -- application choose degrees large enough to make its size test automatic.
  let d := fun _ : ℕ => q+1
  have first : q+1 ≤ continuationSize d 2 r := by
    have h := single_le_sum (f := fun j => blockProduct d 2 (j+1))
      (fun _ _ => Nat.zero_le _) (show 2 ∈ Ico 2 r from mem_Ico.mpr ⟨le_rfl, hi⟩)
    simpa only [blockProduct, Nat.Ico_succ_singleton, prod_singleton, continuationSize, d] using h
  obtain ⟨E, u, _, cap, size, best⟩ := plane_link_optimal K order d
    (fun _ _ => Nat.succ_pos _) hi rk (by omega)
  have top := linkMaximum_isGreatest r (q^2) 2 (q-2)
  obtain ⟨F, ⟨uf, cf⟩, cardF⟩ := top.1
  exact le_antisymm (cardF.ge.trans ((best F uf cf).trans_eq size)) (top.2 ⟨E, ⟨u, cap⟩, size⟩)

end Stars
