import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-!
# The fan-gain criterion with at most five colors per list

Let `H` be a triangle-free graph with a finite list `L x` of colors at each vertex. A packing is a
partial proper edge coloring of `H` in which the color of an edge lies in both lists. In
Jandhyala's notation `D` consists of the edges whose ends miss a common color, `d x` is the degree
of `x` in `D`, and `B` is the conflict graph of the fans.

`five_lists_or_four_shared_edges` proves that if every vertex has at most five colors, or at most
four colored edges whose end lists share two colors, then any maximum packing can be recolored on
the same edges so that some set `T` has gain `∑ x ∈ T, d x - |E(B[T])|` at least `|D|`.

The argument averages over all colorings of the fixed edge set and over vertex orders. The
definitions follow the mission statement for the six-color version.
-/

namespace FanGainFiveLists

open Finset

/-- Six times the local term `F d b`, for `d + b ≤ 4`. -/
def weight (d b : ℕ) : ℤ :=
  if b ≤ d then 6 * ((d : ℤ) - b) else if b = 2 then -2 else -3

lemma weight_antitone {d b b' : ℕ} (hd : 1 ≤ d) (h : b ≤ b') (hb : d + b' ≤ 4) :
    weight d b' ≤ weight d b := by
  have h1 : d ≤ 4 := by lia
  have h2 : b' ≤ 4 := by lia
  have h3 : b ≤ 4 := by lia
  interval_cases d <;> interval_cases b' <;> interval_cases b <;> simp_all [weight]

lemma weight_le_order {d b : ℕ} (h : d + b ≤ 4) (h0 : d = 0 → b = 0) :
    ((b : ℤ) + 1) * (weight d b + 6 * d) ≤ 12 * ∑ s ∈ range (b + 1), ((d - s : ℕ) : ℤ) := by
  have h1 : d ≤ 4 := by lia
  have h2 : b ≤ 4 := by lia
  interval_cases d <;> interval_cases b <;> simp_all [weight, sum_range_succ]

/-! ## The estimate at one vertex -/

section Local

variable {α β C : Type*} [Fintype α] [DecidableEq α] [DecidableEq C]

/-- Assignments of distinct representatives. -/
def reps (R : Finset C) (T : α → Finset C) : Finset (α → C) :=
  (Fintype.piFinset fun _ => R).filter fun f => Function.Injective f ∧ ∀ y, f y ∈ T y

/-- The active edges which share a missing color. -/
def seen (T : α → Finset C) (f : α → C) : Finset α :=
  univ.filter fun y => ¬ T y ⊆ univ.image f

lemma mem_reps {R : Finset C} {T : α → Finset C} (hT : ∀ y, T y ⊆ R) {f : α → C} :
    f ∈ reps R T ↔ Function.Injective f ∧ ∀ y, f y ∈ T y := by
  simp only [reps, mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  exact fun h y => hT y (h.2 y)

omit [DecidableEq α] in
lemma mem_seen {T : α → Finset C} {f : α → C} {y : α} :
    y ∈ seen T f ↔ ∃ c ∈ T y, ∀ z, f z ≠ c := by
  simp [seen, not_subset]

/-- Assignments with a single seen edge are outnumbered by the seen edges of the others. -/
lemma single_count (R : Finset C) (T : α → Finset C) (hT : ∀ y, T y ⊆ R)
    (hnext : ∀ f ∈ reps R T, ∀ e, (∀ y, y ≠ e → T y ⊆ univ.image f) → ∃ y, y ≠ e ∧ f e ∈ T y) :
    ((reps R T).filter fun f => (seen T f).card = 1).card ≤
      ∑ g ∈ (reps R T).filter (fun g => (seen T g).card ≠ 1), (seen T g).card := by
  classical
  rw [← card_sigma]
  set S := (reps R T).filter fun f => (seen T f).card = 1
  set W := (((reps R T).filter fun g => (seen T g).card ≠ 1).sigma fun g => seen T g)
  have key : ∀ f ∈ S, ∃ p ∈ W, (∀ y, y ≠ p.2 → p.1 y = f y) ∧
      (∀ y, y ≠ p.2 → T y ⊆ univ.image f) ∧ (∀ y, f y ∈ univ.image f) ∧
      (∃ y, y ≠ p.2 ∧ f p.2 ∈ T y) := by
    intro f hf
    obtain ⟨hf, hone⟩ := mem_filter.mp hf
    obtain ⟨hinj, hmem⟩ := (mem_reps hT).mp hf
    obtain ⟨e, he⟩ := card_eq_one.mp hone
    have hsub : ∀ y, y ≠ e → T y ⊆ univ.image f := by
      intro y hy
      by_contra h
      have : y ∈ seen T f := by simp [seen, h]
      rw [he, mem_singleton] at this
      exact hy this
    have heS : e ∈ seen T f := by rw [he]; exact mem_singleton_self e
    obtain ⟨c, hcT, hc⟩ := mem_seen.mp heS
    obtain ⟨y', hy', hfe⟩ := hnext f hf e hsub
    set g := Function.update f e c with hg
    have hge : g e = c := by simp [hg]
    have hgo : ∀ y, y ≠ e → g y = f y := fun y hy => by simp [hg, hy]
    have hginj : Function.Injective g := by
      intro u v huv
      rcases eq_or_ne u e with rfl | hu <;> rcases eq_or_ne v u with h | h
      · exact h.symm
      · rw [hge, hgo v h] at huv
        exact absurd huv.symm (hc v)
      · exact h.symm
      · rcases eq_or_ne v e with rfl | hv
        · rw [hge, hgo u hu] at huv
          exact absurd huv (hc u)
        · rw [hgo u hu, hgo v hv] at huv
          exact hinj huv
    have hgmem : g ∈ reps R T := by
      refine (mem_reps hT).mpr ⟨hginj, fun y => ?_⟩
      rcases eq_or_ne y e with rfl | hy
      · rwa [hge]
      · rw [hgo y hy]; exact hmem y
    have hfree : ∀ z, g z ≠ f e := by
      intro z
      rcases eq_or_ne z e with rfl | hz
      · rw [hge]; exact fun h => hc z h.symm
      · rw [hgo z hz]; exact fun h => hz (hinj h)
    have h1 : e ∈ seen T g := mem_seen.mpr ⟨f e, hmem e, hfree⟩
    have h2 : y' ∈ seen T g := mem_seen.mpr ⟨f e, hfe, hfree⟩
    have htwo : (seen T g).card ≠ 1 := by
      intro h
      obtain ⟨z, hz⟩ := card_eq_one.mp h
      rw [hz, mem_singleton] at h1 h2
      exact hy' (h2.trans h1.symm)
    exact ⟨⟨g, e⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hgmem, htwo⟩, h1⟩, hgo, hsub,
      fun y => mem_image_of_mem f (mem_univ y), y', hy', hfe⟩
  choose! p hpW hpo hpsub hpim hpnext using key
  refine card_le_card_of_injective (f := fun f : S => (⟨p f.1 f.2, hpW f.1 f.2⟩ : W)) ?_
  rintro ⟨f, hf⟩ ⟨f', hf'⟩ h
  have h : p f hf = p f' hf' := congrArg Subtype.val h
  refine Subtype.ext ?_
  change f = f'
  have hrest : ∀ y, y ≠ (p f hf).2 → f y = f' y := by
    intro y hy
    rw [← hpo f hf y hy, h, hpo f' hf' y (h ▸ hy)]
  -- both images are the union of the choice sets of the other edges
  have himg : ∀ k (hk : k ∈ S), univ.image k = (univ.filter fun y => y ≠ (p k hk).2).biUnion T := by
    intro k hk
    have hk' := (mem_reps hT).mp (mem_filter.mp hk).1
    refine Subset.antisymm (fun c hc => ?_) fun c hc => ?_
    · obtain ⟨y, -, rfl⟩ := mem_image.mp hc
      rcases eq_or_ne y (p k hk).2 with rfl | hy
      · obtain ⟨z, hz, hzT⟩ := hpnext k hk
        exact mem_biUnion.mpr ⟨z, by simp [hz], hzT⟩
      · exact mem_biUnion.mpr ⟨y, by simp [hy], hk'.2 y⟩
    · obtain ⟨y, hy, hcy⟩ := mem_biUnion.mp hc
      exact hpsub k hk y (mem_filter.mp hy).2 hcy
  have himg' : univ.image f = univ.image f' := by
    rw [himg f hf, himg f' hf', h]
  have hinj := ((mem_reps hT).mp (mem_filter.mp hf).1).1
  have hinj' := ((mem_reps hT).mp (mem_filter.mp hf').1).1
  funext y
  rcases eq_or_ne y (p f hf).2 with rfl | hy
  swap
  · exact hrest y hy
  have : f (p f hf).2 ∈ univ.image f' := himg' ▸ mem_image_of_mem f (mem_univ _)
  obtain ⟨z, -, hz⟩ := mem_image.mp this
  rcases eq_or_ne z (p f hf).2 with rfl | hz'
  · exact hz.symm
  · rw [← hrest z hz'] at hz
    exact absurd (hinj hz) hz'

/-- With two active edges at most two assignments have a single seen edge. -/
lemma single_le_two (R : Finset C) (T : α → Finset C) (hT : ∀ y, T y ⊆ R)
    (ha : Fintype.card α = 2) (h2 : ∀ y, 2 ≤ (T y).card) :
    ((reps R T).filter fun f => (seen T f).card = 1).card ≤ 2 := by
  classical
  obtain ⟨u, v, huv, huniv⟩ := card_eq_two.mp (show (univ : Finset α).card = 2 from ha)
  have hcase : ∀ y : α, y = u ∨ y = v := fun y => by
    have := mem_univ y
    rw [huniv] at this
    simpa using this
  have himg : ∀ f : α → C, univ.image f = {f u, f v} := fun f => by
    rw [huniv, image_insert, image_singleton]
  -- singles whose unseen edge is `o`
  set Q : α → Finset (α → C) := fun o => (reps R T).filter fun f => T o = univ.image f ∧
    ¬ ∀ y, T y ⊆ univ.image f
  have hcover : ((reps R T).filter fun f => (seen T f).card = 1) ⊆ Q u ∪ Q v := by
    intro f hf
    obtain ⟨hf, hone⟩ := mem_filter.mp hf
    obtain ⟨hinj, -⟩ := (mem_reps hT).mp hf
    obtain ⟨e, he⟩ := card_eq_one.mp hone
    have heS : e ∈ seen T f := by rw [he]; exact mem_singleton_self e
    have hnot : ¬ ∀ y, T y ⊆ univ.image f := fun h => (mem_filter.mp heS).2 (h e)
    have hsub : ∀ y, y ≠ e → T y = univ.image f := by
      intro y hy
      refine eq_of_subset_of_card_le ?_ ?_
      · by_contra h
        have : y ∈ seen T f := by simp [seen, h]
        rw [he, mem_singleton] at this
        exact hy this
      · rw [card_image_of_injective _ hinj, card_univ, ha]; exact h2 y
    rcases hcase e with rfl | rfl
    · exact mem_union_right _ (mem_filter.mpr ⟨hf, hsub v huv.symm, hnot⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, hsub u huv, hnot⟩)
  refine (card_le_card hcover).trans ?_
  -- an assignment in `Q o` is fixed by the color of the other edge
  have hfix : ∀ o e : α, o ≠ e → ∀ f ∈ Q o, ∀ g ∈ Q o, f e = g e → f = g := by
    intro o e hoe f hf g hg h
    have key : ∀ k ∈ Q o, T o = {k e, k o} ∧ k e ≠ k o := by
      intro k hk
      obtain ⟨hk, hTo, -⟩ := mem_filter.mp hk
      have hinj := ((mem_reps hT).mp hk).1
      refine ⟨?_, fun h => hoe (hinj h).symm⟩
      rw [hTo, himg]
      rcases hcase o with rfl | rfl <;> rcases hcase e with rfl | rfl <;>
        first | exact absurd rfl hoe | exact pair_comm _ _ | rfl
    obtain ⟨k1, n1⟩ := key f hf
    obtain ⟨k2, n2⟩ := key g hg
    have ho : f o = g o := by
      have : f o ∈ ({g e, g o} : Finset C) := by rw [← k2, k1]; simp
      rcases mem_insert.mp this with h' | h'
      · exact absurd (h.trans h'.symm) n1
      · exact mem_singleton.mp h'
    funext y
    have : y = o ∨ y = e := by
      rcases hcase y with rfl | rfl <;> rcases hcase o with rfl | rfl <;>
        rcases hcase e with rfl | rfl <;> simp_all
    rcases this with rfl | rfl
    exacts [ho, h]
  -- the other edge always takes a color of `T o`
  have hmem : ∀ o e : α, o ≠ e → ∀ f ∈ Q o, f e ∈ T o := by
    intro o e _ f hf
    rw [(mem_filter.mp hf).2.1]
    exact mem_image_of_mem f (mem_univ e)
  have hQ : ∀ o e : α, o ≠ e → (T o).card = 2 → (Q o).card ≤ 2 := by
    intro o e hoe hc
    rw [← hc]
    exact card_le_card_of_injOn (fun f => f e) (fun f hf => hmem o e hoe f hf)
      fun f hf g hg h => hfix o e hoe f hf g hg h
  have hsize : ∀ o, (Q o).Nonempty → (T o).card = 2 := by
    rintro o ⟨f, hf⟩
    obtain ⟨hf, hTo, -⟩ := mem_filter.mp hf
    rw [hTo, card_image_of_injective _ ((mem_reps hT).mp hf).1, card_univ, ha]
  rcases (Q u).eq_empty_or_nonempty with hu | hu
  · rw [hu, empty_union]
    rcases (Q v).eq_empty_or_nonempty with hv | hv
    · simp [hv]
    · exact hQ v u huv.symm (hsize v hv)
  rcases (Q v).eq_empty_or_nonempty with hv | hv
  · rw [hv, union_empty]
    exact hQ u v huv (hsize u hu)
  -- both types occur: the two choice sets differ and each type is unique
  have hne : T u ≠ T v := by
    intro h
    obtain ⟨f, hf⟩ := hu
    obtain ⟨-, hTo, hnot⟩ := mem_filter.mp hf
    refine hnot fun y => ?_
    rcases hcase y with rfl | rfl
    · rw [hTo]
    · rw [← h, hTo]
  have hone : ∀ o e : α, o ≠ e → (T o).card = 2 → (T e).card = 2 → T o ≠ T e →
      (Q o).card ≤ 1 := by
    intro o e hoe hco hce hne'
    refine card_le_one.mpr fun f hf g hg => hfix o e hoe f hf g hg ?_
    have hint : (T o ∩ T e).card ≤ 1 := by
      by_contra h
      have h1 : T o ∩ T e = T o := eq_of_subset_of_card_le inter_subset_left (by lia)
      have h3 : T o ⊆ T e := h1 ▸ inter_subset_right
      exact hne' (eq_of_subset_of_card_le h3 (by lia))
    have hin : ∀ k ∈ Q o, k e ∈ T o ∩ T e := fun k hk =>
      mem_inter.mpr ⟨hmem o e hoe k hk, ((mem_reps hT).mp (mem_filter.mp hk).1).2 e⟩
    exact card_le_one.mp hint _ (hin f hf) _ (hin g hg)
  have h1 := hone u v huv (hsize u hu) (hsize v hv) hne
  have h3 := hone v u huv.symm (hsize v hv) (hsize u hu) hne.symm
  exact (card_union_le _ _).trans (by lia)

/-- The local estimate. -/
theorem local_estimate (R : Finset C) (T : α → Finset C) (hT : ∀ y, T y ⊆ R)
    (h2 : ∀ y, 2 ≤ (T y).card)
    (hfirst : ∀ f ∈ reps R T, 1 ≤ Fintype.card α → 1 ≤ (seen T f).card)
    (hnext : ∀ f ∈ reps R T, ∀ e, 2 ≤ Fintype.card α → (∀ y, y ≠ e → T y ⊆ univ.image f) →
      ∃ y, y ≠ e ∧ f e ∈ T y)
    (hfree : ∀ c ∈ R, ∃ f ∈ reps R T, ∀ y, f y ≠ c)
    (M : Finset β) (I : β → Finset C) (hI : ∀ y ∈ M, I y ⊆ R) (hIne : ∀ y ∈ M, (I y).Nonempty)
    (hsize : Fintype.card α + M.card ≤ 4) (b : (α → C) → ℕ)
    (hb : ∀ f ∈ reps R T, b f + (M.filter fun y => ¬ I y ⊆ univ.image f).card ≤ M.card)
    (hb0 : ∀ f ∈ reps R T, (seen T f).card = 0 → b f = 0) :
    0 ≤ ∑ f ∈ reps R T, (weight (seen T f).card (b f) +
      (M.filter fun y => ¬ I y ⊆ univ.image f).card -
      ((Fintype.card α : ℤ) - (seen T f).card)) := by
  classical
  set F := reps R T with hF
  set c : (α → C) → ℕ := fun f => (M.filter fun y => ¬ I y ⊆ univ.image f).card with hc
  set d : (α → C) → ℕ := fun f => (seen T f).card with hd
  set a := Fintype.card α with ha
  change 0 ≤ ∑ f ∈ F, (weight (d f) (b f) + (c f : ℤ) - ((a : ℤ) - d f))
  have hb' : ∀ f ∈ F, b f + c f ≤ M.card := hb
  have hda : ∀ f, d f ≤ a := fun f => card_le_univ _
  have hdM : ∀ f ∈ F, d f + (M.card - c f) ≤ 4 := fun f _ => by have := hda f; lia
  -- lower the weight to the largest possible conflict degree
  have hmono : ∀ f ∈ F, 1 ≤ d f → weight (d f) (M.card - c f) ≤ weight (d f) (b f) :=
    fun f hf h1 => weight_antitone h1 (by have := hb' f hf; lia) (hdM f hf)
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · refine sum_nonneg fun f hf => ?_
    have h0 : d f = 0 := by have := hda f; lia
    rw [h0, hb0 f hf h0, ha0]
    simp [weight]
  have hd1 : ∀ f ∈ F, 1 ≤ d f := fun f hf => hfirst f hf ha0
  have hcM : ∀ f, c f ≤ M.card := fun f => card_filter_le _ _
  rcases eq_or_ne a 1 with ha1 | ha1
  · -- a single active edge: each mark is hit at least half the time
    have hd' : ∀ f ∈ F, d f = 1 := fun f hf => le_antisymm (ha1 ▸ hda f) (hd1 f hf)
    have hpt : ∀ f ∈ F, 2 * (c f : ℤ) - M.card ≤ weight (d f) (b f) + (c f : ℤ) - ((a : ℤ) - d f) := by
      intro f hf
      have hbf := hb' f hf
      have h3 : b f ≤ 3 := by lia
      have hw : -(b f : ℤ) ≤ weight 1 (b f) := by
        interval_cases h : b f <;> simp [weight]
      rw [hd' f hf, ha1]
      push_cast
      lia
    refine le_trans ?_ (sum_le_sum hpt)
    have hcount : ∀ y ∈ M, F.card ≤ 2 * (F.filter fun f => ¬ I y ⊆ univ.image f).card := by
      intro y hy
      obtain ⟨x, hx⟩ := hIne y hy
      have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by lia)
      have hbad : (F.filter fun f => I y ⊆ univ.image f).card ≤ 1 := by
        refine card_le_one.mpr fun f hf g hg => ?_
        funext z
        have key : ∀ k : α → C, I y ⊆ univ.image k → k z = x := by
          intro k hk
          obtain ⟨w, -, hw⟩ := mem_image.mp (hk hx)
          rwa [Subsingleton.elim z w]
        rw [key f (mem_filter.mp hf).2, key g (mem_filter.mp hg).2]
      have htot : 2 ≤ F.card := by
        obtain ⟨z⟩ := Fintype.card_pos_iff.mp ha0
        obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (h2 z)
        have hconst : ∀ w ∈ T z, (fun _ : α => w) ∈ F := by
          intro w hw
          refine (mem_reps hT).mpr ⟨fun p q _ => Subsingleton.elim p q, fun p => ?_⟩
          rwa [Subsingleton.elim p z]
        exact one_lt_card.mpr ⟨_, hconst u hu, _, hconst v hv, fun h => huv (congrFun h z)⟩
      have := card_filter_add_card_filter_not (s := F) (fun f => I y ⊆ univ.image f)
      lia
    have hswap : ∑ f ∈ F, c f = ∑ y ∈ M, (F.filter fun f => ¬ I y ⊆ univ.image f).card := by
      simp only [hc, card_filter]
      exact sum_comm
    have hsum : M.card * F.card ≤ 2 * ∑ f ∈ F, c f := by
      rw [hswap, mul_sum]
      simpa using sum_le_sum hcount
    have : (∑ f ∈ F, (2 * (c f : ℤ) - M.card)) =
        2 * ((∑ f ∈ F, c f : ℕ) : ℤ) - (M.card * F.card : ℕ) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      push_cast
      ring
    rw [this]
    lia
  have ha2 : 2 ≤ a := by lia
  have hnext' : ∀ f ∈ reps R T, ∀ e, (∀ y, y ≠ e → T y ⊆ univ.image f) →
      ∃ y, y ≠ e ∧ f e ∈ T y := fun f hf e h => hnext f hf e ha2 h
  by_cases hsmall : a = 4 ∨ M.card ≤ 1
  · have hone := single_count R T hT hnext'
    have hpt : ∀ f ∈ F, (if d f = 1 then (-2 : ℤ) else 2 * d f) ≤
        weight (d f) (b f) + (c f : ℤ) - ((a : ℤ) - d f) := by
      intro f hf
      have h1 := hd1 f hf
      have h3 := hda f
      have hcf := hcM f
      have ha4 : a ≤ 4 := by lia
      have hM : M.card ≤ 1 := by rcases hsmall with h | h <;> lia
      refine le_trans ?_ (by have := hmono f hf h1; lia :
        weight (d f) (M.card - c f) + (c f : ℤ) - ((a : ℤ) - d f) ≤ _)
      have hw : weight (d f) (M.card - c f) = 6 * ((d f : ℤ) - (M.card - c f : ℕ)) :=
        ite_eq_left (by lia)
      rw [hw]
      split_ifs <;> lia
    refine le_trans ?_ (sum_le_sum hpt)
    rw [sum_ite, sum_const, nsmul_eq_mul]
    have : (∑ f ∈ F.filter (fun f => ¬ d f = 1), 2 * (d f : ℤ)) =
        2 * ((∑ f ∈ F.filter (fun f => d f ≠ 1), d f : ℕ) : ℤ) := by
      push_cast
      rw [mul_sum]
    rw [this]
    have : (F.filter fun f => d f = 1).card ≤ ∑ f ∈ F.filter (fun f => d f ≠ 1), d f := hone
    lia
  · have haa : a = 2 := by lia
    have hMM : M.card = 2 := by lia
    have htwo : (F.filter fun f => d f = 1).card ≤ 2 :=
      single_le_two R T hT (ha ▸ haa) h2
    set t : (α → C) → ℤ := fun f => weight (d f) (b f) + (c f : ℤ) - ((a : ℤ) - d f) with ht
    have hlow : ∀ f ∈ F, (d f = 1 ∧ c f = 0 ∧ -3 ≤ t f) ∨ (d f = 1 ∧ c f = 1 ∧ 0 ≤ t f) ∨
        (c f = 0 ∧ d f = 2 ∧ 0 ≤ t f) ∨ 7 ≤ t f := by
      intro f hf
      have h1 := hd1 f hf
      have h3 := hda f
      have hcf := hcM f
      have hm := hmono f hf h1
      have hd2 : d f = 1 ∨ d f = 2 := by lia
      have hc2 : c f = 0 ∨ c f = 1 ∨ c f = 2 := by lia
      simp only [ht, haa]
      rw [hMM] at hm
      rcases hd2 with hdf | hdf <;> rcases hc2 with hcf' | hcf' | hcf' <;>
        rw [hdf, hcf'] at hm ⊢ <;> simp [weight] at hm ⊢ <;> lia
    have hhit : ∀ y ∈ M, ∃ f ∈ F, ¬ I y ⊆ univ.image f := by
      intro y hy
      obtain ⟨x, hx⟩ := hIne y hy
      obtain ⟨f, hf, hfx⟩ := hfree x (hI y hy hx)
      refine ⟨f, hf, fun h => ?_⟩
      obtain ⟨z, -, hz⟩ := mem_image.mp (h hx)
      exact hfx z hz
    have hsplit : ∀ g ∈ F, 7 ≤ t g → 0 ≤ ∑ f ∈ F, t f := by
      intro g hg hg7
      have hpt : ∀ f ∈ F, (if f = g then (7 : ℤ) else 0) + (if d f = 1 then -3 else 0) ≤ t f := by
        intro f hf
        rcases eq_or_ne f g with rfl | hfg
        · rw [ite_eq_left rfl]; split_ifs <;> lia
        · rw [ite_eq_right hfg]
          rcases hlow f hf with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ | ⟨-, h, h'⟩ | h' <;> split_ifs <;> lia
      refine le_trans ?_ (sum_le_sum hpt)
      rw [sum_add_distrib, sum_ite_eq' F g, ite_eq_left hg, sum_ite, sum_const, sum_const_zero,
        nsmul_eq_mul]
      have : ((F.filter fun f => d f = 1).card : ℤ) ≤ 2 := by exact_mod_cast htwo
      lia
    by_cases hbig : ∃ g ∈ F, 7 ≤ t g
    · obtain ⟨g, hg, hg7⟩ := hbig
      exact hsplit g hg hg7
    push Not at hbig
    refine sum_nonneg fun f hf => ?_
    change 0 ≤ t f
    have hsingle : ∀ g ∈ F, c g ≠ 0 → d g = 1 ∧ c g = 1 := by
      intro g hg h0
      rcases hlow g hg with ⟨-, h, -⟩ | ⟨h, h', -⟩ | ⟨h, -, -⟩ | h
      · exact absurd h h0
      · exact ⟨h, h'⟩
      · exact absurd h h0
      · exact absurd h (not_le.mpr (hbig g hg))
    rcases hlow f hf with ⟨hdf, hcf, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
    rotate_left
    · exact h
    · exact h
    · lia
    exfalso
    -- two marks must be hit at two further single assignments
    obtain ⟨y, z, hyz, hM⟩ := card_eq_two.mp hMM
    obtain ⟨g, hg, hgy⟩ := hhit y (by simp [hM])
    obtain ⟨k, hk, hkz⟩ := hhit z (by simp [hM])
    have hgc : c g ≠ 0 := card_ne_zero.mpr ⟨y, mem_filter.mpr ⟨by simp [hM], hgy⟩⟩
    have hkc : c k ≠ 0 := card_ne_zero.mpr ⟨z, mem_filter.mpr ⟨by simp [hM], hkz⟩⟩
    have hgk : g ≠ k := by
      rintro rfl
      have : ({y, z} : Finset β) ⊆ M.filter fun w => ¬ I w ⊆ univ.image g := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨by simp [hM], hgy⟩
        · rw [mem_singleton] at hw
          subst hw
          exact mem_filter.mpr ⟨by simp [hM], hkz⟩
      have h := card_le_card this
      rw [card_pair hyz] at h
      have h' : 2 ≤ c g := h
      have := (hsingle g hg hgc).2
      lia
    have hfg : f ≠ g := fun h => hgc (h ▸ hcf)
    have hfk : f ≠ k := fun h => hkc (h ▸ hcf)
    have : ({f, g, k} : Finset (α → C)) ⊆ F.filter fun f => d f = 1 := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hf, hdf⟩
      · exact mem_filter.mpr ⟨hg, (hsingle _ hg hgc).1⟩
      · exact mem_filter.mpr ⟨hk, (hsingle _ hk hkc).1⟩
    have h := card_le_card this
    rw [card_insert_of_notMem (by simp [hfg, hfk]), card_pair hgk] at h
    lia

end Local

/-! ## Packings, fans and the conflict graph -/

section Graph

variable {V C : Type*}

/-- A packing of triangles, recorded as a partial proper list coloring of the edges of `H`. -/
def IsPacking (H : SimpleGraph V) (L : V → Finset C) (j : V → V → Option C) : Prop :=
  (∀ x y, j x y = j y x) ∧
  (∀ x y c, j x y = some c → H.Adj x y ∧ c ∈ L x ∧ c ∈ L y) ∧
  (∀ x y z c, j x y = some c → j x z = some c → y = z)

/-- The color `c` is listed at `x` and unused there. -/
def missing (L : V → Finset C) (j : V → V → Option C) (x : V) (c : C) : Prop :=
  c ∈ L x ∧ ∀ y, j x y ≠ some c

/-- One insertion into the fan at `x`. -/
def fanStep (L : V → Finset C) (j : V → V → Option C) (x : V) (b d : C) : Prop :=
  ∃ y, missing L j y b ∧ j x y = some d

/-- The fan closure of the colors missing at `x`. -/
def inFan (L : V → Finset C) (j : V → V → Option C) (x : V) (c : C) : Prop :=
  ∃ a, missing L j x a ∧ Relation.ReflTransGen (fanStep L j x) a c

/-- The edge `xy` is active at `x`. -/
def active (L : V → Finset C) (j : V → V → Option C) (x y : V) : Prop :=
  ∃ i, j x y = some i ∧ inFan L j x i

/-- The edges of `D`: the ends miss a common color. -/
def sharedMissing (H : SimpleGraph V) (L : V → Finset C) (j : V → V → Option C) (x y : V) : Prop :=
  H.Adj x y ∧ ∃ c, missing L j x c ∧ missing L j y c

lemma sharedMissing_symm {H : SimpleGraph V} {L : V → Finset C} {j : V → V → Option C} {x y : V}
    (h : sharedMissing H L j x y) : sharedMissing H L j y x :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.2, h.1⟩⟩

variable [Fintype V]

open scoped Classical in
/-- The degree in `D`. -/
noncomputable def d (H : SimpleGraph V) (L : V → Finset C) (j : V → V → Option C) (x : V) : ℕ :=
  (univ.filter (sharedMissing H L j x)).card

/-- The conflict graph `B`. -/
def conflict (H : SimpleGraph V) (L : V → Finset C) (j : V → V → Option C) (x y : V) : Prop :=
  H.Adj x y ∧ 0 < d H L j x ∧ 0 < d H L j y ∧
  (∃ c, inFan L j x c ∧ inFan L j y c) ∧
  (∃ i, j x y = some i ∧ ¬ inFan L j x i ∧ ¬ inFan L j y i)

lemma conflict_symm {H : SimpleGraph V} {L : V → Finset C} {j : V → V → Option C} {x y : V}
    (hj : IsPacking H L j) (h : conflict H L j x y) : conflict H L j y x := by
  obtain ⟨hA, hx, hy, ⟨c, h1, h2⟩, i, hi, h3, h4⟩ := h
  exact ⟨hA.symm, hy, hx, ⟨c, h2, h1⟩, i, (hj.1 y x).trans hi, h4, h3⟩

open scoped Classical in
/-- The number of edges of a graph on an ordered vertex set. -/
noncomputable def edgeCount [LinearOrder V] (P : V → V → Prop) : ℕ :=
  (univ.filter fun e : V × V => e.1 < e.2 ∧ P e.1 e.2).card

/-- A packing with the largest number of edges. -/
def IsMaximumPacking [LinearOrder V] (H : SimpleGraph V) (L : V → Finset C)
    (j : V → V → Option C) : Prop :=
  IsPacking H L j ∧ ∀ j' : V → V → Option C, IsPacking H L j' →
    edgeCount (fun x y => j' x y ≠ none) ≤ edgeCount (fun x y => j x y ≠ none)

/-! ## Recoloring -/

variable [DecidableEq V] [DecidableEq C]

/-- Color the edge `xy` with `b`. -/
def recolor (j : V → V → Option C) (x y : V) (b : C) : V → V → Option C :=
  fun u v => if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then some b else j u v

omit [Fintype V] [DecidableEq C] in
lemma recolor_same_support {H : SimpleGraph V} {L : V → Finset C} {j : V → V → Option C}
    (hj : IsPacking H L j) {x y : V} {b e : C} (h : j x y = some e) (u v : V) :
    recolor j x y b u v = none ↔ j u v = none := by
  unfold recolor
  split_ifs with hc
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h]
    · simp [hj.1 u v, h]
  · rfl

omit [Fintype V] [DecidableEq C] in
lemma recolor_packing {H : SimpleGraph V} {L : V → Finset C} {j : V → V → Option C}
    (hj : IsPacking H L j) {x y : V} {b e : C} (h : j x y = some e) (hbx : missing L j x b)
    (hby : missing L j y b) : IsPacking H L (recolor j x y b) := by
  obtain ⟨hsym, hcol, hprop⟩ := hj
  have hxy : x ≠ y := (hcol x y e h).1.ne
  refine ⟨fun u v => ?_, fun u v c hc => ?_, fun u v w c hv hw => ?_⟩
  · unfold recolor
    have : ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by tauto
    simp only [this, hsym u v]
  · unfold recolor at hc
    split_ifs at hc with huv
    · obtain rfl : b = c := Option.some.inj hc
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(hcol _ _ e h).1, hbx.1, hby.1⟩
      · exact ⟨(hcol _ _ e h).1.symm, hby.1, hbx.1⟩
    · exact hcol u v c hc
  · -- the new color was unused at both ends
    have free : ∀ u w, (u = x ∨ u = y) → j u w ≠ some b := by
      rintro u w (rfl | rfl)
      exacts [hbx.2 w, hby.2 w]
    unfold recolor at hv hw
    split_ifs at hv hw with h1 h2 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
      all_goals first | rfl | exact absurd h3 hxy | exact absurd h3.symm hxy
    · obtain rfl : b = c := Option.some.inj hv
      exact absurd hw (free u w (h1.imp And.left And.left))
    · obtain rfl : b = c := Option.some.inj hw
      exact absurd hv (free u v (h2.imp And.left And.left))
    · exact hprop u v w c hv hw

/-- Fan steps of a fixed length. -/
def reach (L : V → Finset C) (j : V → V → Option C) (x : V) : ℕ → C → C → Prop
  | 0, a, c => a = c
  | n + 1, a, c => ∃ b, fanStep L j x a b ∧ reach L j x n b c

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma reach_of_reflTransGen {L : V → Finset C} {j : V → V → Option C} {x : V} {a c : C}
    (h : Relation.ReflTransGen (fanStep L j x) a c) : ∃ n, reach L j x n a c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head h _ ih => exact ih.elim fun n hn => ⟨n + 1, _, h, hn⟩

omit [Fintype V] [DecidableEq C] in
/-- Every fan color can be made missing at the center, changing colors only on active edges. -/
lemma exists_missing (Q : (V → V → Option C) → Prop) {H : SimpleGraph V} {L : V → Finset C}
    {x : V}
    (hstep : ∀ j, Q j → ∀ y a e, missing L j x a → missing L j y a → j x y = some e →
      Q (recolor j x y a))
    (hQ : ∀ j, Q j → IsPacking H L j)
    (htri : ∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) :
    ∀ n j a c, Q j → missing L j x a → reach L j x n a c → ∃ j', Q j' ∧ missing L j' x c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j a c hj ha hreach
    rcases n with - | n
    · exact ⟨j, hj, (show a = c from hreach) ▸ ha⟩
    obtain ⟨e, ⟨y, hya, hxy⟩, hrest⟩ := hreach
    have hP := hQ j hj
    set j1 := recolor j x y a with hj1
    have hxyA : H.Adj x y := (hP.2.1 x y e hxy).1
    have he : missing L j1 x e := by
      refine ⟨(hP.2.1 x y e hxy).2.1, fun w => ?_⟩
      have hae : a ≠ e := fun h => ha.2 y (h ▸ hxy)
      rw [hj1]
      unfold recolor
      split_ifs with h
      · exact fun h' => hae (Option.some.inj h')
      intro hw
      have : w = y := hP.2.2 x w y e hw hxy
      exact h (Or.inl ⟨rfl, this⟩)
    -- the remaining path survives, unless it returns to `e` sooner
    have keep : ∀ m b, reach L j x m b c →
        reach L j1 x m b c ∨ ∃ m', m' < m ∧ reach L j x m' e c := by
      intro m
      induction m with
      | zero => exact fun b h => Or.inl h
      | succ m ihm =>
        rintro b ⟨b', ⟨z, hzb, hxz⟩, hr⟩
        rcases eq_or_ne z y with rfl | hzy
        · obtain rfl : b' = e := Option.some.inj (hxz.symm.trans hxy)
          exact Or.inr ⟨m, Nat.lt_succ_self m, hr⟩
        rcases ihm b' hr with h | ⟨m', hm', h⟩
        swap
        · exact Or.inr ⟨m', hm'.trans (Nat.lt_succ_self m), h⟩
        refine Or.inl ⟨b', ⟨z, ?_, ?_⟩, h⟩
        · have hxz' : H.Adj x z := (hP.2.1 x z b' hxz).1
          have hzx : z ≠ x := hxz'.ne'
          have hzy' : ¬ H.Adj y z := fun h => htri x y z hxyA h hxz'.symm
          refine ⟨hzb.1, fun w => ?_⟩
          rw [hj1]
          unfold recolor
          have : ¬ ((z = x ∧ w = y) ∨ (z = y ∧ w = x)) := by
            rintro (⟨h, -⟩ | ⟨h, -⟩)
            exacts [hzx h, hzy h]
          rw [ite_eq_right this]
          exact hzb.2 w
        · rw [hj1]
          unfold recolor
          have : ¬ ((x = x ∧ z = y) ∨ (x = y ∧ z = x)) := by
            rintro (⟨-, h⟩ | ⟨h, -⟩)
            exacts [hzy h, hxyA.ne h]
          rw [ite_eq_right this]
          exact hxz
    have hQ1 : Q j1 := hstep j hj y a e ha hya hxy
    rcases keep n e hrest with h | ⟨m', hm', h⟩
    · exact ih n (Nat.lt_succ_self n) j1 e c hQ1 he h
    · exact ih (m' + 1) (by lia) j a c hj ha ⟨e, ⟨y, hya, hxy⟩, h⟩

end Graph

/-! ## A random order of the vertices -/

section Order

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma edgeCount_eq (P : V → V → Prop) [DecidableRel P] :
    edgeCount P = (univ.filter fun e : V × V => e.1 < e.2 ∧ P e.1 e.2).card := by
  unfold edgeCount
  congr 1
  exact filter_congr_decidable _ _ _

lemma sum_degrees (D : V → V → Prop) [DecidableRel D] (hs : ∀ x y, D x y → D y x)
    (hi : ∀ x, ¬ D x x) :
    ∑ x, (univ.filter (D x)).card = 2 * edgeCount D := by
  classical
  have h1 : ∑ x, (univ.filter (D x)).card = (univ.filter fun e : V × V => D e.1 e.2).card := by
    simp only [card_filter]
    rw [← univ_product_univ, sum_product]
  have h2 : (univ.filter fun e : V × V => D e.1 e.2) =
      (univ.filter fun e : V × V => e.1 < e.2 ∧ D e.1 e.2) ∪
      (univ.filter fun e : V × V => e.2 < e.1 ∧ D e.1 e.2) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      rcases lt_trichotomy u v with h' | rfl | h'
      exacts [Or.inl ⟨h', h⟩, absurd h (hi u), Or.inr ⟨h', h⟩]
    · rintro (h | h) <;> exact h.2
  have h3 : (univ.filter fun e : V × V => e.2 < e.1 ∧ D e.1 e.2).card =
      (univ.filter fun e : V × V => e.1 < e.2 ∧ D e.1 e.2).card := by
    refine card_nbij' Prod.swap Prod.swap (fun e he => ?_) (fun e he => ?_)
      (fun e _ => rfl) (fun e _ => rfl) <;>
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.fst_swap,
        Prod.snd_swap] at he ⊢
      exact ⟨he.1, hs _ _ he.2⟩
  rw [h1, h2, card_union_of_disjoint, h3, edgeCount_eq]
  · ring
  · rw [disjoint_filter]
    exact fun e _ h h' => lt_asymm h.1 h'.1

/-- Over all orders, the rank of a vertex within a set is uniformly distributed. -/
lemma sum_rank (M : Finset V) (x : V) (hx : x ∈ M) (h : ℕ → ℕ) :
    M.card * ∑ σ : Equiv.Perm V, h (M.filter fun y => σ y < σ x).card =
      Fintype.card (Equiv.Perm V) * ∑ s ∈ range M.card, h s := by
  set rk : Equiv.Perm V → V → ℕ := fun σ z => (M.filter fun y => σ y < σ z).card with hrk
  have hperm : ∀ σ, ∑ z ∈ M, h (rk σ z) = ∑ s ∈ range M.card, h s := by
    intro σ
    have hmono : ∀ z ∈ M, ∀ w, σ z < σ w → rk σ z < rk σ w := by
      intro z hz w hzw
      refine card_lt_card ?_
      rw [ssubset_iff_of_subset]
      · exact ⟨z, mem_filter.mpr ⟨hz, hzw⟩, by simp⟩
      · intro y hy
        rw [mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.trans hzw⟩
    have hinj : Set.InjOn (rk σ) M := by
      intro z hz w hw hzw
      rcases lt_trichotomy (σ z) (σ w) with h' | h' | h'
      · exact absurd hzw (hmono z hz w h').ne
      · exact σ.injective h'
      · exact absurd hzw (hmono w hw z h').ne'
    have himg : M.image (rk σ) = range M.card := by
      refine eq_of_subset_of_card_le (fun s hs => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp hs
        refine mem_range.mpr (card_lt_card ?_)
        rw [ssubset_iff_of_subset (filter_subset _ _)]
        exact ⟨z, hz, by simp⟩
      · rw [card_range, card_image_of_injOn hinj]
    rw [← himg, sum_image hinj]
  have hswap : ∀ z ∈ M, ∑ σ : Equiv.Perm V, h (rk σ z) = ∑ σ : Equiv.Perm V, h (rk σ x) := by
    intro z hz
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x z)) _ _ fun σ => ?_
    have hmem : ∀ y ∈ M, Equiv.swap x z y ∈ M := by
      intro y hy
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    have : rk σ z = rk (σ * Equiv.swap x z) x := by
      refine card_nbij' (Equiv.swap x z) (Equiv.swap x z) (fun y hy => ?_) (fun y hy => ?_)
        (fun y _ => Equiv.swap_apply_self _ _ _) (fun y _ => Equiv.swap_apply_self _ _ _)
      · rw [mem_coe, mem_filter] at hy ⊢
        refine ⟨hmem y hy.1, ?_⟩
        simpa [Equiv.Perm.mul_apply] using hy.2
      · rw [mem_coe, mem_filter] at hy ⊢
        refine ⟨hmem y hy.1, ?_⟩
        simpa [Equiv.Perm.mul_apply] using hy.2
    exact congrArg h this
  change M.card * ∑ σ : Equiv.Perm V, h (rk σ x) = _
  have h1 : M.card * ∑ σ : Equiv.Perm V, h (rk σ x) =
      ∑ z ∈ M, ∑ σ : Equiv.Perm V, h (rk σ z) := by
    rw [sum_congr rfl hswap, sum_const, smul_eq_mul]
  rw [h1, sum_comm, sum_congr rfl (fun σ _ => hperm σ), sum_const, smul_eq_mul, card_univ]

/-- A set of large gain, from the vertex weights. -/
lemma exists_gain (D B : V → V → Prop) [DecidableRel D] [DecidableRel B]
    (hDs : ∀ x y, D x y → D y x) (hDi : ∀ x, ¬ D x x) (hBs : ∀ x y, B x y → B y x)
    (hBi : ∀ x, ¬ B x x) (deg : V → ℕ) (hdeg : ∀ x, deg x = (univ.filter (D x)).card)
    (hle : ∀ x, deg x + (univ.filter (B x)).card ≤ 4)
    (h0 : ∀ x, deg x = 0 → (univ.filter (B x)).card = 0)
    (hw : 0 ≤ ∑ x, weight (deg x) (univ.filter (B x)).card) :
    ∃ T : Finset V, (∀ x ∈ T, 0 < deg x) ∧
      edgeCount D + edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ B x y) ≤ ∑ x ∈ T, deg x := by
  classical
  set N : V → Finset V := fun x => univ.filter (B x) with hN
  set early : Equiv.Perm V → V → Finset V := fun σ x => (N x).filter fun y => σ y < σ x
  have hbound : ∀ x, (Fintype.card (Equiv.Perm V) : ℤ) * (weight (deg x) (N x).card + 6 * deg x) ≤
      12 * ∑ σ : Equiv.Perm V, ((deg x - (early σ x).card : ℕ) : ℤ) := by
    intro x
    have hxN : x ∉ N x := by simp [hN, hBi x]
    have h := sum_rank (insert x (N x)) x (mem_insert_self _ _) (fun s => deg x - s)
    have hearly : ∀ σ : Equiv.Perm V,
        ((insert x (N x)).filter fun y => σ y < σ x) = early σ x := by
      intro σ
      rw [filter_insert, ite_eq_right (lt_irrefl _)]
    simp only [hearly, card_insert_of_notMem hxN] at h
    have h' : (((N x).card : ℤ) + 1) * ∑ σ : Equiv.Perm V, ((deg x - (early σ x).card : ℕ) : ℤ) =
        (Fintype.card (Equiv.Perm V) : ℤ) *
          ∑ s ∈ range ((N x).card + 1), ((deg x - s : ℕ) : ℤ) := by
      exact_mod_cast h
    have hw' := weight_le_order (hle x) (h0 x)
    have hn : (0 : ℤ) ≤ Fintype.card (Equiv.Perm V) := by positivity
    have := mul_le_mul_of_nonneg_left hw' hn
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℤ) < (N x).card + 1)
    calc (((N x).card : ℤ) + 1) *
          ((Fintype.card (Equiv.Perm V) : ℤ) * (weight (deg x) (N x).card + 6 * deg x))
        = (Fintype.card (Equiv.Perm V) : ℤ) *
            ((((N x).card : ℤ) + 1) * (weight (deg x) (N x).card + 6 * deg x)) := by ring
      _ ≤ (Fintype.card (Equiv.Perm V) : ℤ) *
            (12 * ∑ s ∈ range ((N x).card + 1), ((deg x - s : ℕ) : ℤ)) := this
      _ = (((N x).card : ℤ) + 1) *
            (12 * ∑ σ : Equiv.Perm V, ((deg x - (early σ x).card : ℕ) : ℤ)) := by
          rw [mul_left_comm, ← h', mul_left_comm]
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => hbound x
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have htot : ∑ x, (deg x : ℤ) = 2 * (edgeCount D : ℤ) := by
    have := sum_degrees D hDs hDi
    simp only [← hdeg] at this
    exact_mod_cast this
  have havg : ∃ σ : Equiv.Perm V, (edgeCount D : ℤ) ≤
      ∑ x, ((deg x - (early σ x).card : ℕ) : ℤ) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ σ : Equiv.Perm V, ∑ x, ((deg x - (early σ x).card : ℕ) : ℤ) <
        ∑ _σ : Equiv.Perm V, (edgeCount D : ℤ) :=
      sum_lt_sum_of_nonempty univ_nonempty fun σ _ => hcon σ
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at hlt
    have hn : (0 : ℤ) ≤ Fintype.card (Equiv.Perm V) := by positivity
    have h1 : (Fintype.card (Equiv.Perm V) : ℤ) * (6 * ∑ x, (deg x : ℤ)) ≤
        (Fintype.card (Equiv.Perm V) : ℤ) *
          (∑ x, weight (deg x) (N x).card + 6 * ∑ x, (deg x : ℤ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) hn
    have h2 := h1.trans hsum
    rw [htot] at h2
    nlinarith [h2, hlt]
  obtain ⟨σ, hσ⟩ := havg
  set T : Finset V := univ.filter fun x => (early σ x).card < deg x with hT
  refine ⟨T, fun x hx => (Nat.zero_le _).trans_lt (mem_filter.mp hx).2, ?_⟩
  have hD : edgeCount D ≤ ∑ x ∈ T, (deg x - (early σ x).card) := by
    have : ∑ x ∈ T, (deg x - (early σ x).card) = ∑ x, (deg x - (early σ x).card) := by
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      have : ¬ (early σ x).card < deg x := fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      lia
    rw [this]
    exact_mod_cast hσ
  have hB : edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ B x y) ≤ ∑ x ∈ T, (early σ x).card := by
    rw [← card_sigma, edgeCount_eq]
    refine card_le_card_of_injOn
      (fun e => if σ e.1 < σ e.2 then ⟨e.2, e.1⟩ else ⟨e.1, e.2⟩) (fun e he => ?_) ?_
    · rw [mem_coe, mem_filter] at he
      obtain ⟨-, hlt, h1, h2, hB⟩ := he
      rw [mem_coe]
      dsimp only
      split_ifs with h
      · exact mem_sigma.mpr ⟨h2, mem_filter.mpr ⟨by simp [hN, hBs _ _ hB], h⟩⟩
      · have : σ e.2 < σ e.1 :=
          lt_of_le_of_ne (not_lt.mp h) fun h' => hlt.ne (σ.injective h').symm
        exact mem_sigma.mpr ⟨h1, mem_filter.mpr ⟨by simp [hN, hB], this⟩⟩
    · intro e he e' he' h
      rw [mem_coe, mem_filter] at he he'
      have h1 := he.2.1
      have h2 := he'.2.1
      obtain ⟨u, v⟩ := e
      obtain ⟨u', v'⟩ := e'
      dsimp only at h h1 h2
      split_ifs at h <;> simp only [Sigma.mk.injEq, heq_eq_eq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · rfl
      · exact absurd h2 (lt_asymm h1)
      · exact absurd h2 (lt_asymm h1)
      · rfl
  have hfin : ∑ x ∈ T, (deg x - (early σ x).card) + ∑ x ∈ T, (early σ x).card =
      ∑ x ∈ T, deg x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
  lia

end Order

/-! ## The theorem -/

section Main

variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
  {H : SimpleGraph V} {L : V → Finset C}

omit [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] in
lemma inFan_mem {j : V → V → Option C} (hj : IsPacking H L j) {x : V} {c : C}
    (h : inFan L j x c) : c ∈ L x := by
  obtain ⟨a, ha, h⟩ := h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, -, y, -, hy⟩
  exacts [ha.1, (hj.2.1 x y c hy).2.1]

omit [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] in
lemma inFan_of_missing {j : V → V → Option C} {x : V} {c : C} (h : missing L j x c) :
    inFan L j x c :=
  ⟨c, h, .refl⟩

omit [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] in
lemma inFan_step {j : V → V → Option C} {x y : V} {b e : C} (hb : inFan L j x b)
    (hy : missing L j y b) (hxy : j x y = some e) : inFan L j x e :=
  hb.imp fun _ h => ⟨h.1, h.2.tail ⟨y, hy, hxy⟩⟩

omit [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] in
/-- A color outside the fan is used at the center, on an inactive edge. -/
lemma used_of_not_inFan {j : V → V → Option C} {x : V} {c : C} (hc : c ∈ L x)
    (h : ¬ inFan L j x c) : ∃ y, j x y = some c ∧ ¬ active L j x y := by
  have : ¬ missing L j x c := fun hm => h (inFan_of_missing hm)
  simp only [missing, hc, true_and, not_forall, not_not] at this
  obtain ⟨y, hy⟩ := this
  refine ⟨y, hy, ?_⟩
  rintro ⟨i, hi, hfan⟩
  rw [hy] at hi
  exact h (Option.some.inj hi ▸ hfan)

omit [LinearOrder V] [Fintype C] in
/-- Changing colors at the center alone cannot enlarge the fan. -/
lemma fan_mono {j j' : V → V → Option C} (hj : IsPacking H L j) (hj' : IsPacking H L j') (x : V)
    (hsupp : ∀ u v, j' u v = none ↔ j u v = none)
    (hoff : ∀ u v, u ≠ x → v ≠ x → j' u v = j u v) (c : C) (h : inFan L j' x c) :
    inFan L j x c := by
  classical
  set I : Finset V := univ.filter fun y => j x y ≠ none ∧ ¬ active L j x y with hI
  set Z : Finset C := (L x).filter fun c => ¬ inFan L j x c with hZ
  -- an inactive edge keeps a color outside the fan
  have hin : ∀ y ∈ I, ∀ c', j' x y = some c' → c' ∈ Z := by
    intro y hy c' hc'
    obtain ⟨hne, hina⟩ := (mem_filter.mp hy).2
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hne
    have hgfan : ¬ inFan L j x g := fun h => hina ⟨g, hg, h⟩
    have hcol := hj'.2.1 x y c' hc'
    refine mem_filter.mpr ⟨hcol.2.1, fun hfan => ?_⟩
    have hyx : y ≠ x := hcol.1.ne'
    have hmiss : missing L j y c' := by
      refine ⟨hcol.2.2, fun w hw => ?_⟩
      rcases eq_or_ne w x with rfl | hwx
      · rw [hj.1 y w, hg] at hw
        exact hgfan (Option.some.inj hw ▸ hfan)
      · rw [← hoff y w hyx hwx] at hw
        exact hwx (hj'.2.2 y w x c' hw ((hj'.1 y x).trans hc'))
    exact hgfan (inFan_step hfan hmiss hg)
  -- so these edges use up every color outside the fan
  have hfull : ∀ e ∈ Z, ∃ y ∈ I, j' x y = some e := by
    have hcard : Z.card ≤ I.card := by
      have hchoose : ∀ e ∈ Z, ∃ y, y ∈ I ∧ j x y = some e := by
        intro e he
        obtain ⟨he, hfan⟩ := mem_filter.mp he
        obtain ⟨y, hy, hina⟩ := used_of_not_inFan he hfan
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, by simp [hy], hina⟩, hy⟩
      rcases Z.eq_empty_or_nonempty with h | ⟨e, he⟩
      · simp [h]
      have : Nonempty V := ⟨(hchoose e he).choose⟩
      choose! w hw using hchoose
      refine card_le_card_of_injOn w (fun e he => (hw e he).1) fun e he e' he' h => ?_
      have h1 := (hw e he).2
      rw [h, (hw e' he').2] at h1
      exact (Option.some.inj h1).symm
    have hcol : ∀ y ∈ I, ∃ e, j' x y = some e := by
      intro y hy
      refine Option.ne_none_iff_exists'.mp fun h => (mem_filter.mp hy).2.1 ?_
      exact (hsupp x y).mp h
    have himg : I.image (j' x) = Z.image some := by
      refine eq_of_subset_of_card_le (fun o ho => ?_) ?_
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp ho
        obtain ⟨e, he⟩ := hcol y hy
        rw [he]
        exact mem_image_of_mem _ (hin y hy e he)
      · rw [card_image_of_injective _ (Option.some_injective C), card_image_of_injOn]
        · exact hcard
        · intro y hy y' _ h
          obtain ⟨e, he⟩ := hcol y hy
          exact hj'.2.2 x y y' e he (h.symm.trans he)
    intro e he
    have : some e ∈ I.image (j' x) := himg ▸ mem_image_of_mem _ he
    exact mem_image.mp this
  obtain ⟨a, ha, hchain⟩ := h
  have hbase : inFan L j x a := by
    by_contra hna
    obtain ⟨y, -, hy⟩ := hfull a (mem_filter.mpr ⟨ha.1, hna⟩)
    exact ha.2 y hy
  induction hchain with
  | refl => exact hbase
  | @tail b e _ hstep ih =>
    obtain ⟨y, hyb, hxy⟩ := hstep
    by_contra hne
    obtain ⟨y', hy', hxy'⟩ := hfull e (mem_filter.mpr ⟨(hj'.2.1 x y e hxy).2.1, hne⟩)
    obtain rfl : y = y' := hj'.2.2 x y y' e hxy hxy'
    obtain ⟨hnn, hina⟩ := (mem_filter.mp hy').2
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hnn
    have hgfan : ¬ inFan L j x g := fun h => hina ⟨g, hg, h⟩
    have hyx : y ≠ x := (hj'.2.1 x y e hxy).1.ne'
    have hmiss : missing L j y b := by
      refine ⟨hyb.1, fun w hw => ?_⟩
      rcases eq_or_ne w x with rfl | hwx
      · rw [hj.1 y w, hg] at hw
        exact hgfan (Option.some.inj hw ▸ ih)
      · rw [← hoff y w hyx hwx] at hw
        exact hyb.2 w hw
    exact hgfan (inFan_step ih hmiss hg)

omit [LinearOrder V] [Fintype C] in
lemma fan_eq {j j' : V → V → Option C} (hj : IsPacking H L j) (hj' : IsPacking H L j') (x : V)
    (hsupp : ∀ u v, j' u v = none ↔ j u v = none)
    (hoff : ∀ u v, u ≠ x → v ≠ x → j' u v = j u v) (c : C) :
    inFan L j' x c ↔ inFan L j x c :=
  ⟨fan_mono hj hj' x hsupp hoff c,
    fan_mono hj' hj x (fun u v => (hsupp u v).symm) (fun u v hu hv => (hoff u v hu hv).symm) c⟩

omit [Fintype C] [DecidableEq C] in
omit [Fintype C] in
/-- An edge of `D` is colored in a maximum packing. -/
lemma colored_of_shared {j : V → V → Option C} (hj : IsMaximumPacking H L j) {x y : V}
    (h : sharedMissing H L j x y) : j x y ≠ none := by
  intro hnone
  obtain ⟨hA, c, hx, hy⟩ := h
  have hP := hj.1
  set j' := recolor j x y c with hj'
  have hxy : x ≠ y := hA.ne
  have hpack : IsPacking H L j' := by
    obtain ⟨hsym, hcol, hprop⟩ := hP
    refine ⟨fun u v => ?_, fun u v e he => ?_, fun u v w e hv hw => ?_⟩
    · have : ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by
        tauto
      simp only [hj', recolor, this, hsym u v]
    · simp only [hj', recolor] at he
      split_ifs at he with huv
      · obtain rfl : c = e := Option.some.inj he
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hA, hx.1, hy.1⟩, ⟨hA.symm, hy.1, hx.1⟩]
      · exact hcol u v e he
    · have free : ∀ u w, (u = x ∨ u = y) → j u w ≠ some c := by
        rintro u w (rfl | rfl)
        exacts [hx.2 w, hy.2 w]
      simp only [hj', recolor] at hv hw
      split_ifs at hv hw with h1 h2 h2
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
        all_goals first | rfl | exact absurd h3 hxy | exact absurd h3.symm hxy
      · obtain rfl : c = e := Option.some.inj hv
        exact absurd hw (free u w (h1.imp And.left And.left))
      · obtain rfl : c = e := Option.some.inj hw
        exact absurd hv (free u v (h2.imp And.left And.left))
      · exact hprop u v w e hv hw
  have hmax := hj.2 j' hpack
  refine absurd hmax (not_le.mpr ?_)
  unfold edgeCount
  refine card_lt_card ?_
  rw [ssubset_iff_of_subset]
  · rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨(x, y), by simp [hj', recolor, hlt], by simp [hnone]⟩
    · exact ⟨(y, x), by simp [hj', recolor, hlt], by simp [hP.1 y x, hnone]⟩
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    refine ⟨he.1, ?_⟩
    simp only [hj', recolor]
    split_ifs
    exacts [Option.some_ne_none c, he.2]

omit [Fintype C] [DecidableEq C] in
lemma active_of_shared {j : V → V → Option C} (hj : IsMaximumPacking H L j) {x y : V}
    (h : sharedMissing H L j x y) : active L j x y := by
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp (colored_of_shared hj h)
  obtain ⟨-, c, hx, hy⟩ := h
  exact ⟨g, hg, inFan_step (inFan_of_missing hx) hy hg⟩

open scoped Classical in
/-- The number of active edges at `x`. -/
noncomputable def activeDeg (L : V → Finset C) (j : V → V → Option C) (x : V) : ℕ :=
  (univ.filter fun y => active L j x y).card

open scoped Classical in
/-- The number of edges inactive at `x` and active at the other end. -/
noncomputable def farDeg (L : V → Finset C) (j : V → V → Option C) (x : V) : ℕ :=
  (univ.filter fun y => j x y ≠ none ∧ ¬ active L j x y ∧ active L j y x).card

open scoped Classical in
/-- The degree in the conflict graph. -/
noncomputable def conflictDeg (H : SimpleGraph V) (L : V → Finset C) (j : V → V → Option C)
    (x : V) : ℕ :=
  (univ.filter fun y => conflict H L j x y).card

omit [Fintype C] [DecidableEq C] in
open scoped Classical in
/-- Edges inactive at `x` are counted against the active edges of the other end outside `D`. -/
lemma sum_farDeg {j : V → V → Option C} (hj : IsMaximumPacking H L j) :
    ∑ x, (farDeg L j x : ℤ) ≤ ∑ x, ((activeDeg L j x : ℤ) - d H L j x) := by
  have h1 : ∑ x, farDeg L j x ≤
      ∑ y, (univ.filter fun x => active L j y x ∧ ¬ sharedMissing H L j y x).card := by
    have : ∑ x, farDeg L j x ≤
        ∑ x, ∑ y, if active L j y x ∧ ¬ sharedMissing H L j y x then 1 else 0 := by
      refine sum_le_sum fun x _ => ?_
      unfold farDeg
      rw [card_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases h : j x y ≠ none ∧ ¬ active L j x y ∧ active L j y x
      · have : ¬ sharedMissing H L j y x := fun hs =>
          h.2.1 (active_of_shared hj (sharedMissing_symm hs))
        rw [ite_eq_left h, ite_eq_left ⟨h.2.2, this⟩]
      · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [sum_comm] at this
    simpa only [card_filter] using this
  have h2 : ∀ y, (univ.filter fun x => active L j y x ∧ ¬ sharedMissing H L j y x).card +
      d H L j y = activeDeg L j y := by
    intro y
    have h := card_filter_add_card_filter_not (s := univ.filter fun x => active L j y x)
      (fun x => sharedMissing H L j y x)
    rw [filter_filter, filter_filter] at h
    have e : (univ.filter fun x => active L j y x ∧ sharedMissing H L j y x) =
        univ.filter (sharedMissing H L j y) :=
      filter_congr fun x _ => ⟨And.right, fun h => ⟨active_of_shared hj h, h⟩⟩
    rw [e] at h
    unfold activeDeg d
    lia
  calc ∑ x, (farDeg L j x : ℤ)
      ≤ ∑ y, ((univ.filter fun x => active L j y x ∧ ¬ sharedMissing H L j y x).card : ℤ) := by
        exact_mod_cast h1
    _ = ∑ x, ((activeDeg L j x : ℤ) - d H L j x) := by
        refine sum_congr rfl fun y _ => ?_
        have := h2 y
        lia

/-- The colorings obtained from `j₀` by changing the colors of its active edges at `x`. -/
def Same (L : V → Finset C) (x : V) (j₀ j : V → V → Option C) : Prop :=
  (∀ u v, u ≠ x → v ≠ x → j u v = j₀ u v) ∧ (∀ y, ¬ active L j₀ x y → j x y = j₀ x y)

omit [LinearOrder V] [Fintype C] in
lemma Same.active_iff {x : V} {j₀ j : V → V → Option C} (h₀ : IsPacking H L j₀)
    (hj : IsPacking H L j) (hsupp : ∀ u v, j u v = none ↔ j₀ u v = none) (h : Same L x j₀ j)
    (y : V) : active L j x y ↔ active L j₀ x y := by
  have hfan := fan_eq h₀ hj x hsupp h.1
  by_cases ha : active L j₀ x y
  swap
  · refine iff_of_false (fun ⟨i, hi, hf⟩ => ha ⟨i, ?_, (hfan i).mp hf⟩) ha
    rw [← h.2 y ha, hi]
  refine iff_of_true ?_ ha
  have ha' := ha
  obtain ⟨i, hi, -⟩ := ha'
  have : j x y ≠ none := fun hn => by
    rw [(hsupp x y).mp hn] at hi
    exact Option.some_ne_none i hi.symm
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp this
  refine ⟨c, hc, (hfan c).mpr ?_⟩
  by_contra hnf
  obtain ⟨y', hy', hina⟩ := used_of_not_inFan (hj.2.1 x y c hc).2.1 hnf
  have : j x y' = some c := (h.2 y' hina).trans hy'
  obtain rfl : y = y' := hj.2.2 x y y' c hc this
  exact hina ha

/-- The estimate at `x`, summed over the colorings of one class. -/
lemma class_estimate (htri : ∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x)
    (j₀ : V → V → Option C) (h₀ : IsMaximumPacking H L j₀) (x : V)
    (hL : (L x).card ≤ 5 ∨
      (univ.filter fun y => j₀ x y ≠ none ∧ 2 ≤ (L x ∩ L y).card).card ≤ 4)
    (K : Finset (V → V → Option C))
    (hK : ∀ j, j ∈ K ↔ IsMaximumPacking H L j ∧ (∀ u v, j u v = none ↔ j₀ u v = none) ∧
      Same L x j₀ j) :
    (∀ j ∈ K, d H L j x + conflictDeg H L j x ≤ 4) ∧
    0 ≤ ∑ j ∈ K, (weight (d H L j x) (conflictDeg H L j x) + (farDeg L j x : ℤ) -
      ((activeDeg L j x : ℤ) - d H L j x)) := by
  classical
  have hP := h₀.1
  set R : Finset C := univ.filter fun c => inFan L j₀ x c with hR
  set A : Finset V := univ.filter fun y => active L j₀ x y with hA
  have memR : ∀ c, c ∈ R ↔ inFan L j₀ x c := fun c => by simp [hR]
  have memA : ∀ y, y ∈ A ↔ active L j₀ x y := fun y => by simp [hA]
  set T : A → Finset C := fun y =>
    R.filter fun b => b ∈ L y.1 ∧ ∀ w, w ≠ x → j₀ y.1 w ≠ some b with hTdef
  have hT : ∀ y, T y ⊆ R := fun y => filter_subset _ _
  have memT : ∀ (y : A) b, b ∈ T y ↔
      inFan L j₀ x b ∧ b ∈ L y.1 ∧ ∀ w, w ≠ x → j₀ y.1 w ≠ some b := fun y b => by
    simp [hTdef, memR]
  have hcol : ∀ y : A, ∃ g, j₀ x y.1 = some g ∧ inFan L j₀ x g := fun y => (memA _).mp y.2
  have hadj : ∀ y : A, H.Adj x y.1 := fun y => by
    obtain ⟨g, hg, -⟩ := hcol y
    exact (hP.2.1 _ _ _ hg).1
  -- facts about a coloring of the class
  have fan : ∀ j ∈ K, ∀ c, inFan L j x c ↔ inFan L j₀ x c := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := (hK j).mp hj
    exact fan_eq hP h1.1 x h2 h3.1
  have act : ∀ j ∈ K, ∀ y, active L j x y ↔ active L j₀ x y := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := (hK j).mp hj
    exact h3.active_iff hP h1.1 h2
  -- the coloring given by representatives
  set build : (A → C) → V → V → Option C := fun f u v =>
    if h : u = x ∧ v ∈ A then some (f ⟨v, h.2⟩)
    else if h : v = x ∧ u ∈ A then some (f ⟨u, h.2⟩) else j₀ u v with hbuild
  set rep : (V → V → Option C) → A → C := fun j y =>
    (j x y.1).getD (hcol y).choose with hrep
  have hrepj : ∀ j ∈ K, ∀ y : A, j x y.1 = some (rep j y) := by
    intro j hj y
    obtain ⟨g, hg, -⟩ := (act j hj y.1).mpr ((memA _).mp y.2)
    simp [hrep, hg]
  have hxA : x ∉ A := fun h => (hadj ⟨x, h⟩).ne rfl
  have bx : ∀ f (y : A), build f x y.1 = some (f y) := by
    intro f y
    simp [hbuild, y.2]
  have bother : ∀ f u v, ¬ (u = x ∧ v ∈ A) → ¬ (v = x ∧ u ∈ A) → build f u v = j₀ u v := by
    intro f u v h1 h2
    simp only [hbuild, dite_eq_right h1, dite_eq_right h2]
  have boff : ∀ f u v, u ≠ x → v ≠ x → build f u v = j₀ u v := fun f u v hu hv =>
    bother f u v (fun h => hu h.1) (fun h => hv h.1)
  have bina : ∀ f y, y ∉ A → build f x y = j₀ x y := fun f y hy =>
    bother f x y (fun h => hy h.2) (fun h => hxA h.2)
  have bsym : ∀ f u v, build f u v = build f v u := by
    intro f u v
    by_cases h1 : u = x ∧ v ∈ A
    · obtain ⟨rfl, hv⟩ := h1
      have hvx : ¬ (v = u ∧ u ∈ A) := fun h => hxA h.2
      simp only [hbuild, hv, and_self, dite_true, dite_eq_right hvx]
    by_cases h2 : v = x ∧ u ∈ A
    · obtain ⟨rfl, hu⟩ := h2
      have hux : ¬ (u = v ∧ v ∈ A) := fun h => hxA h.2
      simp only [hbuild, hu, and_self, dite_true, dite_eq_right hux]
    rw [bother f u v h1 h2, bother f v u h2 h1, hP.1]
  have bsupp : ∀ f u v, build f u v = none ↔ j₀ u v = none := by
    intro f u v
    have key : ∀ y : A, j₀ x y.1 ≠ none := fun y => by
      obtain ⟨g, hg, -⟩ := hcol y
      simp [hg]
    by_cases h1 : u = x ∧ v ∈ A
    · obtain ⟨rfl, hv⟩ := h1
      rw [bx f ⟨v, hv⟩]
      exact iff_of_false (Option.some_ne_none _) (key ⟨v, hv⟩)
    by_cases h2 : v = x ∧ u ∈ A
    · obtain ⟨rfl, hu⟩ := h2
      rw [bsym, bx f ⟨u, hu⟩, hP.1]
      exact iff_of_false (Option.some_ne_none _) (key ⟨u, hu⟩)
    rw [bother f u v h1 h2]
  have bK : ∀ f ∈ reps R T, build f ∈ K := by
    intro f hf
    obtain ⟨hinj, hmem⟩ := (mem_reps hT).mp hf
    have hfR : ∀ y, inFan L j₀ x (f y) := fun y => ((memT y _).mp (hmem y)).1
    have hpack : IsPacking H L (build f) := by
      refine ⟨bsym f, fun u v c hc => ?_, fun u v w c hv hw => ?_⟩
      · have key : ∀ y : A, H.Adj x y.1 ∧ f y ∈ L x ∧ f y ∈ L y.1 := fun y =>
          ⟨hadj y, inFan_mem hP (hfR y), ((memT y _).mp (hmem y)).2.1⟩
        by_cases h1 : u = x ∧ v ∈ A
        · obtain ⟨rfl, hv⟩ := h1
          rw [bx f ⟨v, hv⟩] at hc
          exact Option.some.inj hc ▸ key ⟨v, hv⟩
        by_cases h2 : v = x ∧ u ∈ A
        · obtain ⟨rfl, hu⟩ := h2
          rw [bsym, bx f ⟨u, hu⟩] at hc
          have := Option.some.inj hc ▸ key ⟨u, hu⟩
          exact ⟨this.1.symm, this.2.2, this.2.1⟩
        rw [bother f u v h1 h2] at hc
        exact hP.2.1 u v c hc
      · rcases eq_or_ne u x with rfl | hux
        · -- two edges at the center
          have old : ∀ z, z ∉ A → build f u z = some c → j₀ u z = some c ∧ ¬ inFan L j₀ u c := by
            intro z hz h
            rw [bina f z hz] at h
            exact ⟨h, fun hfan => hz ((memA z).mpr ⟨c, h, hfan⟩)⟩
          have new : ∀ z (hz : z ∈ A), build f u z = some c → f ⟨z, hz⟩ = c := fun z hz h =>
            Option.some.inj ((bx f ⟨z, hz⟩).symm.trans h)
          by_cases hv' : v ∈ A <;> by_cases hw' : w ∈ A
          · exact congrArg Subtype.val (hinj ((new v hv' hv).trans (new w hw' hw).symm))
          · exact absurd (new v hv' hv ▸ hfR ⟨v, hv'⟩) (old w hw' hw).2
          · exact absurd (new w hw' hw ▸ hfR ⟨w, hw'⟩) (old v hv' hv).2
          · exact hP.2.2 u v w c (old v hv' hv).1 (old w hw' hw).1
        by_cases hu : u ∈ A
        · -- an active neighbor
          have hux' : build f u x = some (f ⟨u, hu⟩) := (bsym f u x).trans (bx f ⟨u, hu⟩)
          have hne : ∀ z, z ≠ x → build f u z = some c → f ⟨u, hu⟩ ≠ c := by
            intro z hz h hfc
            rw [boff f u z hux hz] at h
            exact ((memT ⟨u, hu⟩ _).mp (hmem _)).2.2 z hz (hfc ▸ h)
          have old : ∀ z, z ≠ x → build f u z = some c → j₀ u z = some c := fun z hz h =>
            (boff f u z hux hz).symm.trans h
          rcases eq_or_ne v x with rfl | hvx <;> rcases eq_or_ne w v with h | hwx
          · exact h.symm
          · exact absurd (Option.some.inj (hux'.symm.trans hv)) (hne w hwx hw)
          · exact h.symm
          · rcases eq_or_ne w x with rfl | hwx'
            · exact absurd (Option.some.inj (hux'.symm.trans hw)) (hne v hvx hv)
            · exact hP.2.2 u v w c (old v hvx hv) (old w hwx' hw)
        have old : ∀ z, build f u z = some c → j₀ u z = some c := fun z h =>
          (bother f u z (fun h => hux h.1) (fun h => hu h.2)).symm.trans h
        exact hP.2.2 u v w c (old v hv) (old w hw)
    refine (hK _).mpr ⟨⟨hpack, fun j' hj' => ?_⟩, bsupp f, boff f, fun y hy => ?_⟩
    · refine (h₀.2 j' hj').trans_eq ?_
      congr 1
      funext u v
      exact propext (not_congr (bsupp f u v)).symm
    · exact bina f y fun h => hy ((memA y).mp h)
  have hbr : ∀ j ∈ K, build (rep j) = j := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := (hK j).mp hj
    have hx : ∀ y, build (rep j) x y = j x y := by
      intro y
      by_cases hy : y ∈ A
      · rw [bx _ ⟨y, hy⟩, hrepj j hj ⟨y, hy⟩]
      · rw [bina _ y hy, h3.2 y fun h => hy ((memA y).mpr h)]
    funext u v
    rcases eq_or_ne u x with rfl | hu
    · exact hx v
    rcases eq_or_ne v x with rfl | hv
    · rw [bsym, hx, h1.1.1]
    rw [boff _ u v hu hv, h3.1 u v hu hv]
  have hrb : ∀ f ∈ reps R T, rep (build f) = f := by
    intro f _
    funext y
    simp [hrep, bx]
  have hrK : ∀ j ∈ K, rep j ∈ reps R T := by
    intro j hj
    obtain ⟨h1, -, h3⟩ := (hK j).mp hj
    refine (mem_reps hT).mpr ⟨fun y z h => ?_, fun y => (memT y _).mpr ?_⟩
    · exact Subtype.ext (h1.1.2.2 x y.1 z.1 _ (hrepj j hj y) (h ▸ hrepj j hj z))
    have hxy := hrepj j hj y
    have hfanj : inFan L j x (rep j y) := by
      obtain ⟨g, hg, hfan⟩ := (act j hj y.1).mpr ((memA _).mp y.2)
      rw [hxy] at hg
      exact Option.some.inj hg ▸ hfan
    refine ⟨(fan j hj _).mp hfanj, (h1.1.2.1 _ _ _ hxy).2.2, fun w hw h => ?_⟩
    rw [← h3.1 y.1 w (hadj y).ne' hw] at h
    exact hw (h1.1.2.2 y.1 w x _ h ((h1.1.1 _ _).trans hxy))
  -- a color of the fan which is not a representative is missing at the center
  have miss : ∀ f ∈ reps R T, ∀ b, inFan L j₀ x b → (∀ y, f y ≠ b) → missing L (build f) x b := by
    intro f _ b hb hfree
    refine ⟨inFan_mem hP hb, fun y h => ?_⟩
    by_cases hy : y ∈ A
    · rw [bx f ⟨y, hy⟩] at h
      exact hfree _ (Option.some.inj h)
    · rw [bina f y hy] at h
      exact hy ((memA y).mpr ⟨b, h, hb⟩)
  have notmiss : ∀ f (y : A), ¬ missing L (build f) x (f y) := fun f y h => h.2 y.1 (bx f y)
  have otherT : ∀ f ∈ reps R T, ∀ (y : A) b, inFan L j₀ x b → missing L (build f) y.1 b →
      b ∈ T y := by
    intro f _ y b hb h
    refine (memT y b).mpr ⟨hb, h.1, fun w hw hj => h.2 w ?_⟩
    rw [boff f _ _ (hadj y).ne' hw, hj]
  have active_step : ∀ f ∈ reps R T, ∀ z b e, inFan L j₀ x b → missing L (build f) z b →
      build f x z = some e → z ∈ A := by
    intro f hf z b e hb hz he
    have h1 : inFan L (build f) x b := (fan _ (bK f hf) b).mpr hb
    have h2 : active L (build f) x z := ⟨e, he, inFan_step h1 hz he⟩
    exact (memA z).mpr ((act _ (bK f hf) z).mp h2)
  -- the hypotheses of the local estimate
  have two : ∀ y : A, 2 ≤ (T y).card := by
    intro y
    obtain ⟨g, hg, hfan⟩ := hcol y
    obtain ⟨a, ha, hchain⟩ := hfan
    rcases Relation.ReflTransGen.cases_tail hchain with h | ⟨b, hb, z, hzb, hzg⟩
    · exact absurd hg (h ▸ ha.2 y.1)
    obtain rfl : y.1 = z := hP.2.2 x y.1 z g hg hzg
    have hbfan : inFan L j₀ x b := ⟨a, ha, hb⟩
    refine one_lt_card.mpr ⟨b, (memT y b).mpr ⟨hbfan, hzb.1, fun w _ => hzb.2 w⟩, g, ?_, ?_⟩
    · refine (memT y g).mpr ⟨⟨a, ha, hchain⟩, (hP.2.1 _ _ _ hg).2.2, fun w hw h => ?_⟩
      exact hw (hP.2.2 y.1 w x g h ((hP.1 _ _).trans hg))
    · rintro rfl
      exact hzb.2 x ((hP.1 _ _).trans hg)
  -- a closed set of fan colors
  have closed : ∀ f ∈ reps R T, ∀ (Z : C → Prop), (∀ a, missing L (build f) x a → Z a) →
      (∀ b e, inFan L j₀ x b → Z b → fanStep L (build f) x b e → Z e) →
      ∀ c, inFan L j₀ x c → Z c := by
    intro f hf Z hbase hstep c hc
    obtain ⟨a, ha, hchain⟩ := (fan _ (bK f hf) c).mpr hc
    have : inFan L (build f) x c ∧ Z c := by
      clear hc
      induction hchain with
      | refl => exact ⟨inFan_of_missing ha, hbase a ha⟩
      | tail _ h ih =>
        obtain ⟨y, hy, hxy⟩ := h
        exact ⟨inFan_step ih.1 hy hxy,
          hstep _ _ ((fan _ (bK f hf) _).mp ih.1) ih.2 ⟨y, hy, hxy⟩⟩
    exact this.2
  have hfirst : ∀ f ∈ reps R T, 1 ≤ Fintype.card A → 1 ≤ (seen T f).card := by
    intro f hf hA1
    obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp hA1
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    intro hnone
    have hsub : ∀ y, T y ⊆ univ.image f := fun y => by
      by_contra h
      have : y ∈ seen T f := mem_filter.mpr ⟨mem_univ _, h⟩
      simp [hnone] at this
    have hfR : inFan L j₀ x (f y₀) := ((memT y₀ _).mp (((mem_reps hT).mp hf).2 y₀)).1
    refine notmiss f y₀ (closed f hf (missing L (build f) x) (fun _ h => h) ?_ _ hfR)
    rintro b e hb hbm ⟨z, hz, hxz⟩
    have hzA := active_step f hf z b e hb hz hxz
    obtain ⟨w, -, hw⟩ := mem_image.mp (hsub _ (otherT f hf ⟨z, hzA⟩ b hb hz))
    exact absurd (hw ▸ hbm) (notmiss f w)
  have hnext : ∀ f ∈ reps R T, ∀ e, 2 ≤ Fintype.card A → (∀ y, y ≠ e → T y ⊆ univ.image f) →
      ∃ y, y ≠ e ∧ f e ∈ T y := by
    intro f hf e hA2 hsub
    by_contra hcon
    push Not at hcon
    obtain ⟨y₁, hy₁⟩ := Fintype.exists_ne_of_one_lt_card hA2 e
    have hfR : ∀ y, inFan L j₀ x (f y) := fun y =>
      ((memT y _).mp (((mem_reps hT).mp hf).2 y)).1
    have := closed f hf (fun c => missing L (build f) x c ∨ c = f e) (fun _ h => Or.inl h) ?_ _
      (hfR y₁)
    · rcases this with h | h
      · exact notmiss f y₁ h
      · exact hy₁ (((mem_reps hT).mp hf).1 h)
    rintro b g hb hbZ ⟨z, hz, hxz⟩
    have hzA := active_step f hf z b g hb hz hxz
    have hbT := otherT f hf ⟨z, hzA⟩ b hb hz
    have hg : g = f ⟨z, hzA⟩ := Option.some.inj (hxz.symm.trans (bx f ⟨z, hzA⟩))
    rcases hbZ with hbm | rfl
    · rcases eq_or_ne (⟨z, hzA⟩ : A) e with h | h
      · exact Or.inr (hg.trans (congrArg f h))
      · obtain ⟨w, -, hw⟩ := mem_image.mp (hsub _ h hbT)
        exact absurd (hw ▸ hbm) (notmiss f w)
    · rcases eq_or_ne (⟨z, hzA⟩ : A) e with h | h
      · refine absurd ?_ (hz.2 x)
        rw [bsym, ← h]
        exact bx f ⟨z, hzA⟩
      · exact absurd hbT (hcon _ h)
  have hfree : ∀ c ∈ R, ∃ f ∈ reps R T, ∀ y, f y ≠ c := by
    intro c hc
    obtain ⟨a, ha, hchain⟩ := (memR c).mp hc
    obtain ⟨n, hn⟩ := reach_of_reflTransGen hchain
    have h0K : j₀ ∈ K := (hK _).mpr ⟨h₀, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
    have hstep : ∀ j, j ∈ K → ∀ y a e, missing L j x a → missing L j y a → j x y = some e →
        recolor j x y a ∈ K := by
      intro j hj y a e ha hy hxy
      obtain ⟨h1, h2, h3⟩ := (hK j).mp hj
      have hyA : active L j₀ x y :=
        (act j hj y).mp ⟨e, hxy, inFan_step (inFan_of_missing ha) hy hxy⟩
      have hsupp : ∀ u v, recolor j x y a u v = none ↔ j₀ u v = none := fun u v =>
        (recolor_same_support h1.1 hxy u v).trans (h2 u v)
      refine (hK _).mpr ⟨⟨recolor_packing h1.1 hxy ha hy, fun j' hj' => ?_⟩, hsupp, ?_, ?_⟩
      · refine (h₀.2 j' hj').trans_eq ?_
        congr 1
        funext u v
        exact propext (not_congr (hsupp u v)).symm
      · intro u v hu hv
        unfold recolor
        rw [ite_eq_right (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [hu h, hv h])]
        exact h3.1 u v hu hv
      · intro z hz
        unfold recolor
        have hzy : z ≠ y := fun h => hz (h ▸ hyA)
        have hxy' : x ≠ y := (h1.1.2.1 x y e hxy).1.ne
        rw [ite_eq_right (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hzy h, hxy' h])]
        exact h3.2 z hz
    obtain ⟨j, hj, hm⟩ := exists_missing (fun j => j ∈ K) hstep
      (fun j hj => ((hK j).mp hj).1.1) htri n j₀ a c h0K ha hn
    exact ⟨rep j, hrK j hj, fun y h => hm.2 y.1 (h ▸ hrepj j hj y)⟩
  -- the marks
  set near : V → C → C → Prop := fun y b e => ∃ z, z ≠ x ∧ missing L j₀ z b ∧ j₀ y z = some e
    with hnear
  set Rm : V → C → Prop := fun y c => ∃ a, missing L j₀ y a ∧ Relation.ReflTransGen (near y) a c
    with hRm
  set I : V → Finset C := fun y => R.filter fun c => Rm y c with hIdef
  set M : Finset V := univ.filter fun y => j₀ x y ≠ none ∧ ¬ active L j₀ x y ∧ (I y).Nonempty
    with hM
  -- the closure at an inactive neighbor, in a coloring of the class
  have inactive : ∀ j ∈ K, ∀ y, j₀ x y ≠ none → ¬ active L j₀ x y →
      (∀ c, Rm y c → inFan L j y c) ∧
      (∀ c, inFan L j y c → Rm y c ∨ ∃ b, Rm y b ∧ missing L j x b) := by
    intro j hj y hy hina
    obtain ⟨h1, -, h3⟩ := (hK j).mp hj
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hy
    have hxyA : H.Adj x y := (hP.2.1 x y g hg).1
    have hyx : y ≠ x := hxyA.ne'
    have hat : ∀ w, j y w = j₀ y w := by
      intro w
      rcases eq_or_ne w x with rfl | hw
      · rw [h1.1.1, hP.1, h3.2 y hina]
      · exact h3.1 y w hyx hw
    have hmy : ∀ b, missing L j y b ↔ missing L j₀ y b := fun b => by
      simp only [missing, hat]
    have hmz : ∀ z b e, z ≠ x → j₀ y z = some e → (missing L j z b ↔ missing L j₀ z b) := by
      intro z b e hz hyz
      have hzx : ¬ H.Adj z x := htri x y z hxyA (hP.2.1 y z e hyz).1
      have : ∀ w, j z w = j₀ z w := by
        intro w
        rcases eq_or_ne w x with rfl | hw
        · have none1 : ∀ k : V → V → Option C, IsPacking H L k → k z w = none := by
            intro k hk
            by_contra h
            obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
            exact hzx (hk.2.1 _ _ _ hc).1
          rw [none1 j h1.1, none1 j₀ hP]
        · exact h3.1 z w hz hw
      simp only [missing, this]
    have up : ∀ c, Rm y c → inFan L j y c := by
      rintro c ⟨a, ha, hchain⟩
      refine ⟨a, (hmy a).mpr ha, ?_⟩
      refine Relation.ReflTransGen.mono (fun b e => ?_) _ _ hchain
      rintro ⟨z, hz, hzb, hyz⟩
      exact ⟨z, (hmz z b e hz hyz).mpr hzb, (hat z).trans hyz⟩
    refine ⟨up, ?_⟩
    rintro c ⟨a, ha, hchain⟩
    induction hchain with
    | refl => exact Or.inl ⟨a, (hmy a).mp ha, .refl⟩
    | @tail b e _ hstep ih =>
      obtain ⟨z, hzb, hyz⟩ := hstep
      rcases ih with hb | h
      swap
      · exact Or.inr h
      rcases eq_or_ne z x with rfl | hz
      · exact Or.inr ⟨b, hb, hzb⟩
      rw [hat] at hyz
      obtain ⟨a', ha', hc'⟩ := hb
      exact Or.inl ⟨a', ha', hc'.tail ⟨z, hz, (hmz z b e hz hyz).mp hzb, hyz⟩⟩
  -- an inactive edge is active at its other end exactly when its mark is hit
  have far : ∀ j ∈ K, ∀ y, j₀ x y ≠ none → ¬ active L j₀ x y →
      (active L j y x ↔ ¬ I y ⊆ univ.image (rep j)) := by
    intro j hj y hy hina
    obtain ⟨h1, -, h3⟩ := (hK j).mp hj
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hy
    have hjg : j x y = some g := (h3.2 y hina).trans hg
    have hgfan : ¬ inFan L j₀ x g := fun h => hina ⟨g, hg, h⟩
    have hyx : j y x = some g := (h1.1.1 _ _).trans hjg
    have hgRm : ¬ Rm y g := by
      rintro ⟨a, ha, hchain⟩
      rcases Relation.ReflTransGen.cases_tail hchain with h | ⟨b, -, z, hz, -, hyz⟩
      · exact ha.2 x (h ▸ (hP.1 _ _).trans hg)
      · exact hz (hP.2.2 y z x g hyz ((hP.1 _ _).trans hg))
    constructor
    · rintro ⟨i, hi, hfan⟩ hsub
      obtain rfl : g = i := Option.some.inj (hyx.symm.trans hi)
      rcases (inactive j hj y hy hina).2 g hfan with h | ⟨b, hb, hbm⟩
      · exact hgRm h
      have hbR : inFan L j₀ x b := (fan j hj b).mp (inFan_of_missing hbm)
      obtain ⟨w, -, hw⟩ := mem_image.mp (hsub (mem_filter.mpr ⟨(memR b).mpr hbR, hb⟩))
      exact hbm.2 w.1 (hw ▸ hrepj j hj w)
    · intro h
      obtain ⟨b, hbI, hb⟩ := not_subset.mp h
      obtain ⟨hbR, hbm⟩ := mem_filter.mp hbI
      have hbx : missing L j x b := by
        have := miss (rep j) (hrK j hj) b ((memR b).mp hbR)
          fun w h => hb (mem_image.mpr ⟨w, mem_univ _, h⟩)
        rwa [hbr j hj] at this
      exact ⟨g, hyx, inFan_step ((inactive j hj y hy hina).1 b hbm) hbx hyx⟩
  have hfar : ∀ j ∈ K, farDeg L j x = (M.filter fun y => ¬ I y ⊆ univ.image (rep j)).card := by
    intro j hj
    obtain ⟨-, h2, -⟩ := (hK j).mp hj
    unfold farDeg
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, hM, act j hj, ne_eq, h2]
    constructor
    · rintro ⟨hy, hina, h⟩
      have h' := (far j hj y hy hina).mp h
      obtain ⟨b, hb, -⟩ := not_subset.mp h'
      exact ⟨⟨hy, hina, b, hb⟩, h'⟩
    · rintro ⟨⟨hy, hina, -⟩, h⟩
      exact ⟨hy, hina, (far j hj y hy hina).mpr h⟩
  have hdeg : ∀ j ∈ K, d H L j x = (seen T (rep j)).card := by
    intro j hj
    obtain ⟨h1, -, h3⟩ := (hK j).mp hj
    have : (univ.filter (sharedMissing H L j x)) = (seen T (rep j)).map (.subtype _) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.subtype_apply]
      constructor
      · intro h
        have hyA : y ∈ A := (memA y).mpr ((act j hj y).mp (active_of_shared h1 h))
        obtain ⟨hAdj, c, hcx, hcy⟩ := h
        have hcR : inFan L j₀ x c := (fan j hj c).mp (inFan_of_missing hcx)
        refine ⟨⟨y, hyA⟩, mem_seen.mpr ⟨c, (memT _ c).mpr ⟨hcR, hcy.1, fun w hw h => ?_⟩, ?_⟩, rfl⟩
        · rw [← h3.1 y w hAdj.ne' hw] at h
          exact hcy.2 w h
        · exact fun z h => hcx.2 z.1 (h ▸ hrepj j hj z)
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨c, hcT, hfr⟩ := mem_seen.mp hz
        obtain ⟨hcR, hcL, hcw⟩ := (memT z c).mp hcT
        refine ⟨hadj z, c, ?_, hcL, fun w hw => ?_⟩
        · have := miss (rep j) (hrK j hj) c hcR hfr
          rwa [hbr j hj] at this
        rcases eq_or_ne w x with rfl | hwx
        · rw [h1.1.1, hrepj j hj z] at hw
          exact hfr z (Option.some.inj hw)
        · rw [h3.1 z.1 w (hadj z).ne' hwx] at hw
          exact hcw w hwx hw
    unfold d
    rw [← card_map (.subtype _), ← this]
  have hact : ∀ j ∈ K, activeDeg L j x = Fintype.card A := by
    intro j hj
    rw [Fintype.card_coe]
    unfold activeDeg
    congr 1
    ext y
    simp [memA, act j hj]
  have hconf : ∀ j ∈ K, conflictDeg H L j x +
      (M.filter fun y => ¬ I y ⊆ univ.image (rep j)).card ≤ M.card := by
    intro j hj
    obtain ⟨-, h2, -⟩ := (hK j).mp hj
    have : (univ.filter fun y => conflict H L j x y) ⊆
        M.filter fun y => ¬ ¬ I y ⊆ univ.image (rep j) := by
      intro y hy
      obtain ⟨-, -, -, ⟨c, hcx, hcy⟩, i, hi, hix, hiy⟩ := (mem_filter.mp hy).2
      have hy0 : j₀ x y ≠ none := fun h => by
        rw [(h2 x y).mpr h] at hi
        exact Option.some_ne_none i hi.symm
      have hina : ¬ active L j₀ x y := fun h => by
        obtain ⟨g, hg, hfan⟩ := (act j hj y).mpr h
        rw [hi] at hg
        exact hix (Option.some.inj hg ▸ hfan)
      have hnfar : ¬ active L j y x := by
        rintro ⟨g, hg, hfan⟩
        have h1 := ((hK j).mp hj).1.1
        rw [h1.1, hi] at hg
        exact hiy (Option.some.inj hg ▸ hfan)
      have hRmc : Rm y c := by
        rcases (inactive j hj y hy0 hina).2 c hcy with h | ⟨b, hb, hbm⟩
        · exact h
        have h1 := ((hK j).mp hj).1.1
        have hyx : j y x = some i := (h1.1 _ _).trans hi
        exact absurd ⟨i, hyx, inFan_step ((inactive j hj y hy0 hina).1 b hb) hbm hyx⟩ hnfar
      have hcI : c ∈ I y := mem_filter.mpr ⟨(memR c).mpr ((fan j hj c).mp hcx), hRmc⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy0, hina, c, hcI⟩, ?_⟩
      exact fun h => h ((far j hj y hy0 hina).not.mp hnfar |> not_not.mp)
    have h := card_le_card this
    have h' := card_filter_add_card_filter_not (s := M) (fun y => ¬ I y ⊆ univ.image (rep j))
    unfold conflictDeg
    lia
  -- the size bound
  have hsize : Fintype.card A + M.card ≤ 4 := by
    rw [Fintype.card_coe]
    have hdisj : Disjoint A M := by
      rw [disjoint_left]
      intro y hy hyM
      exact (mem_filter.mp hyM).2.2.1 ((memA y).mp hy)
    rw [← card_union_of_disjoint hdisj]
    have hsub : A ∪ M ⊆ univ.filter fun y => j₀ x y ≠ none ∧ 2 ≤ (L x ∩ L y).card := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨g, hg, -⟩ := (memA y).mp hy
        refine ⟨by simp [hg], (two ⟨y, hy⟩).trans (card_le_card fun b hb => ?_)⟩
        obtain ⟨h1, h2, -⟩ := (memT _ b).mp hb
        exact mem_inter.mpr ⟨inFan_mem hP h1, h2⟩
      · obtain ⟨hy0, hina, c, hc⟩ := (mem_filter.mp hy).2
        obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hy0
        obtain ⟨hcR, hcm⟩ := mem_filter.mp hc
        have hcol := hP.2.1 x y g hg
        have h0K : j₀ ∈ K :=
          (hK _).mpr ⟨h₀, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
        have hcy : c ∈ L y := inFan_mem hP ((inactive j₀ h0K y hy0 hina).1 c hcm)
        have hcg : c ≠ g := fun h => hina ⟨g, hg, h ▸ (memR c).mp hcR⟩
        exact ⟨hy0, one_lt_card.mpr ⟨c, mem_inter.mpr ⟨inFan_mem hP ((memR c).mp hcR), hcy⟩,
          g, mem_inter.mpr ⟨hcol.2.1, hcol.2.2⟩, hcg⟩⟩
    rcases hL with h5 | h4
    swap
    · exact (card_le_card hsub).trans h4
    rcases (A ∪ M).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [h]
    -- some color is missing at `x`
    have hfanne : ∃ c, inFan L j₀ x c := by
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨g, -, hfan⟩ := (memA y).mp hy
        exact ⟨g, hfan⟩
      · obtain ⟨-, -, c, hc⟩ := (mem_filter.mp hy).2
        exact ⟨c, (memR c).mp (mem_filter.mp hc).1⟩
    obtain ⟨-, a, ha, -⟩ := hfanne
    have hcolored : ∀ z ∈ A ∪ M, j₀ x z ≠ none := fun z hz => (mem_filter.mp (hsub hz)).2.1
    have himg : (A ∪ M).image (j₀ x) ⊆ ((L x).erase a).image some := by
      intro o ho
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ho
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp (hcolored z hz)
      rw [hg]
      refine mem_image_of_mem _ (mem_erase.mpr ⟨fun h => ha.2 z (h ▸ hg), (hP.2.1 _ _ _ hg).2.1⟩)
    have h := card_le_card himg
    rw [card_image_of_injective _ (Option.some_injective C), card_image_of_injOn,
      card_erase_of_mem ha.1] at h
    · lia
    · intro z hz z' _ h
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp (hcolored z hz)
      exact hP.2.2 x z z' g hg (h.symm.trans hg)
  have hb0 : ∀ j : V → V → Option C, d H L j x = 0 → conflictDeg H L j x = 0 := by
    intro j h
    unfold conflictDeg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hc
    have := hc.2.1
    lia
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hdeg j hj]
    have h1 := hconf j hj
    have h2 : (seen T (rep j)).card ≤ Fintype.card A := card_le_univ _
    lia
  have key := local_estimate R T hT two hfirst hnext hfree M I (fun y _ => filter_subset _ _)
    (fun y hy => (mem_filter.mp hy).2.2.2) hsize (fun f => conflictDeg H L (build f) x)
    (fun f hf => by
      have h := hconf _ (bK f hf)
      rwa [hrb f hf] at h)
    (fun f hf h => hb0 _ (by rw [hdeg _ (bK f hf), hrb f hf]; exact h))
  refine key.trans_eq (sum_nbij' build rep bK hrK hrb hbr fun f hf => ?_)
  rw [hdeg _ (bK f hf), hfar _ (bK f hf), hact _ (bK f hf), hrb f hf]

/-- **Fan gain with five colors per list.** Let `H` be triangle-free, and suppose every vertex has
at most five colors, or at most four colored edges whose end lists share two colors. Then a maximum
packing can be recolored on the same edges so that some set `T` of vertices of `D` has
`|D| + |E(B[T])| ≤ ∑ x ∈ T, d x`. -/
theorem five_lists_or_four_shared_edges (H : SimpleGraph V) (L : V → Finset C)
    (hH : ∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x)
    (j : V → V → Option C) (hj : IsMaximumPacking H L j)
    (hL : ∀ x, (L x).card ≤ 5 ∨
      (univ.filter fun y => j x y ≠ none ∧ 2 ≤ (L x ∩ L y).card).card ≤ 4) :
    ∃ j' : V → V → Option C, IsMaximumPacking H L j' ∧
      (∀ x y, j x y = none ↔ j' x y = none) ∧
      ∃ T : Finset V, (∀ x ∈ T, 0 < d H L j' x) ∧
        edgeCount (sharedMissing H L j') +
          edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j' x y) ≤
            ∑ x ∈ T, d H L j' x := by
  classical
  set Ω : Finset (V → V → Option C) := univ.filter fun k =>
    IsMaximumPacking H L k ∧ ∀ u v, k u v = none ↔ j u v = none with hΩ
  have memΩ : ∀ k, k ∈ Ω ↔ IsMaximumPacking H L k ∧ ∀ u v, k u v = none ↔ j u v = none :=
    fun k => by simp [hΩ]
  have hjΩ : j ∈ Ω := (memΩ j).mpr ⟨hj, fun _ _ => Iff.rfl⟩
  set term : V → (V → V → Option C) → ℤ := fun x k =>
    weight (d H L k x) (conflictDeg H L k x) + (farDeg L k x : ℤ) -
      ((activeDeg L k x : ℤ) - d H L k x) with hterm
  -- split the colorings into classes at each vertex
  have hx : ∀ x, 0 ≤ ∑ k ∈ Ω, term x k ∧
      ∀ k ∈ Ω, d H L k x + conflictDeg H L k x ≤ 4 := by
    intro x
    set K : (V → V → Option C) → Finset (V → V → Option C) := fun k₀ =>
      Ω.filter fun k => Same L x k₀ k with hKdef
    have hself : ∀ k, Same L x k k := fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
    have hmain : ∀ k₀ ∈ Ω, (∀ k ∈ K k₀, d H L k x + conflictDeg H L k x ≤ 4) ∧
        0 ≤ ∑ k ∈ K k₀, term x k := by
      intro k₀ hk₀
      obtain ⟨h1, h2⟩ := (memΩ k₀).mp hk₀
      refine class_estimate hH k₀ h1 x ?_ (K k₀) fun k => ?_
      · have : (univ.filter fun y => k₀ x y ≠ none ∧ 2 ≤ (L x ∩ L y).card) =
            univ.filter fun y => j x y ≠ none ∧ 2 ≤ (L x ∩ L y).card :=
          filter_congr fun y _ => by rw [ne_eq, ne_eq, h2]
        rw [this]
        exact hL x
      rw [hKdef, mem_filter, memΩ, and_assoc]
      refine and_congr_right fun _ => and_congr_left fun _ => ?_
      exact forall₂_congr fun u v => by rw [h2]
    have hclass : ∀ k₀ ∈ Ω, ∀ k ∈ K k₀, K k = K k₀ := by
      intro k₀ hk₀ k hk
      obtain ⟨hkΩ, hs⟩ := mem_filter.mp hk
      obtain ⟨h1, h2⟩ := (memΩ k₀).mp hk₀
      obtain ⟨h3, h4⟩ := (memΩ k).mp hkΩ
      have hsupp : ∀ u v, k u v = none ↔ k₀ u v = none := fun u v => (h4 u v).trans (h2 u v).symm
      have hact := hs.active_iff h1.1 h3.1 hsupp
      refine filter_congr fun m _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
      · exact fun u v hu hv => (h.1 u v hu hv).trans (hs.1 u v hu hv)
      · exact fun y hy => (h.2 y ((hact y).not.mpr hy)).trans (hs.2 y hy)
      · exact fun u v hu hv => (h.1 u v hu hv).trans (hs.1 u v hu hv).symm
      · intro y hy
        have hy' := (hact y).not.mp hy
        exact (h.2 y hy').trans (hs.2 y hy').symm
    refine ⟨?_, fun k hk => (hmain k hk).1 k (mem_filter.mpr ⟨hk, hself k⟩)⟩
    rw [← sum_fiberwise_of_maps_to (g := K) (t := Ω.image K)
      (fun k hk => mem_image_of_mem K hk) (term x)]
    refine sum_nonneg fun S hS => ?_
    obtain ⟨k₀, hk₀, rfl⟩ := mem_image.mp hS
    have : (Ω.filter fun k => K k = K k₀) = K k₀ := by
      ext k
      constructor
      · intro h
        obtain ⟨hk, he⟩ := mem_filter.mp h
        rw [← he]
        exact mem_filter.mpr ⟨hk, hself k⟩
      · intro h
        exact mem_filter.mpr ⟨(mem_filter.mp h).1, hclass k₀ hk₀ k h⟩
    rw [this]
    exact (hmain k₀ hk₀).2
  -- one coloring has nonnegative total weight
  have hgood : ∃ k ∈ Ω, 0 ≤ ∑ x, weight (d H L k x) (conflictDeg H L k x) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ k ∈ Ω, ∑ x, term x k < ∑ _k ∈ Ω, (0 : ℤ) := by
      refine sum_lt_sum_of_nonempty ⟨j, hjΩ⟩ fun k hk => ?_
      have h1 := sum_farDeg ((memΩ k).mp hk).1
      have h2 := hcon k hk
      simp only [hterm, sum_sub_distrib, sum_add_distrib] at h1 ⊢
      lia
    rw [sum_comm, sum_const_zero] at hlt
    exact absurd hlt (not_lt.mpr (sum_nonneg fun x _ => (hx x).1))
  obtain ⟨k, hk, hw⟩ := hgood
  obtain ⟨hkmax, hsupp⟩ := (memΩ k).mp hk
  obtain ⟨T, hT, hgain⟩ := exists_gain (sharedMissing H L k) (conflict H L k)
    (fun _ _ => sharedMissing_symm) (fun x h => h.1.ne rfl)
    (fun _ _ => conflict_symm hkmax.1) (fun x h => h.1.ne rfl) (d H L k)
    (fun x => by
      unfold d
      congr 1)
    (fun x => (hx x).2 k hk)
    (fun x h => by
      change conflictDeg H L k x = 0
      unfold conflictDeg
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ hc
      have := hc.2.1
      lia)
    hw
  exact ⟨k, hkmax, fun x y => (hsupp x y).symm, T, hT, hgain⟩

end Main

end FanGainFiveLists
