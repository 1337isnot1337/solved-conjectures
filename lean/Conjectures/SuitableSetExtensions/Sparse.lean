import Conjectures.OrderedGroupSuitableSets.Remarks
import Mathlib.Algebra.Ring.Parity

/-!
# A family of sparse sets: Lemma 1

The bounding number `𝔟` is `OrderedGroupSuitableSets.boundingNumber`, and the ordinals below `𝔟`
are the points of the well-ordered type `Idx`. `oddSet y d` is the symmetric difference `Y_d` of
the sets `y α`, `α ∈ d`: the set of all `k` that lie in an odd number of them. The sets `y α` are
constructed as ranges of strictly increasing functions `e α`.
-/

open Cardinal Set Filter OrderedGroupSuitableSets

namespace SuitableSetExtensions

/-- The well-ordered set of all ordinals below `𝔟`. -/
abbrev Idx : Type := boundingNumber.ord.ToType

open Classical in
/-- The symmetric difference of the sets `y α` with `α ∈ d`. -/
def oddSet {I : Type*} (y : I → Set ℕ) (d : Finset I) : Set ℕ :=
  {k | Odd (d.filter fun α => k ∈ y α).card}

/-- The recursion for the enumerations of the sets `y α`. Condition (2) of the written proof takes
the form that `e β (2 * e α n) < e α (n + 1)` for almost all `n`, if `β < α`. -/
theorem exists_enumerations (g : Idx → ℕ → ℕ) : ∃ e : Idx → ℕ → ℕ, (∀ α, StrictMono (e α)) ∧
    (∀ α n, g α (e α n) < e α (n + 1)) ∧
      ∀ α, ∀ β < α, ∀ᶠ n in atTop, e β (2 * e α n) < e α (n + 1) := by
  have key (α : Idx) (e : ∀ β, β < α → ℕ → ℕ) : ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ n, g α (f n) < f (n + 1)) ∧
        ∀ β (h : β < α), ∀ᶠ n in atTop, e β h (2 * f n) < f (n + 1) := by
    have hc : #(range fun β : Iio α => fun p => e β.1 β.2 (2 * p)) < boundingNumber :=
      mk_range_le.trans_lt ((mk_le_mk_of_subset Iio_subset_Iic_self).trans_lt
        (card_Iic_lt_boundingNumber α))
    obtain ⟨u, hu⟩ := eventuallyBounded_of_lt hc
    let f : ℕ → ℕ := fun n => Nat.rec 0 (fun _ p => p + g α p + u p + 1) n
    have hf n : f (n + 1) = f n + g α (f n) + u (f n) + 1 := rfl
    have hm : StrictMono f := strictMono_nat_of_lt_succ fun n => by rw [hf]; omega
    refine ⟨f, hm, fun n => by rw [hf]; omega, fun β h => ?_⟩
    filter_upwards [hm.tendsto_atTop.eventually (hu _ ⟨⟨β, h⟩, rfl⟩)] with n hn
    have hn : e β h (2 * f n) ≤ u (f n) := hn
    rw [hf]
    omega
  choose F h1 h2 h3 using key
  let e : Idx → ℕ → ℕ := (wellFounded_lt (α := Idx)).fix F
  have he α : e α = F α fun β _ => e β := (wellFounded_lt (α := Idx)).fix_eq F α
  refine ⟨e, fun α => ?_, fun α => ?_, fun α β h => ?_⟩
  · rw [he]; exact h1 _ _
  · rw [he]; exact h2 _ _
  · have := h3 α (fun β _ => e β) β h
    rwa [← he] at this

/-- Condition (3) of the written proof: a later set has at most one element in two consecutive
intervals of an earlier set. -/
theorem eventually_unique {e f : ℕ → ℕ} (he : StrictMono e) (hf : StrictMono f)
    (h : ∀ᶠ n in atTop, e (2 * f n) < f (n + 1)) :
    ∀ᶠ n in atTop, ∀ i j, e n ≤ f i → f i < e (n + 2) → e n ≤ f j → f j < e (n + 2) → i = j := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  have key : ∀ n, f (m + 2) ≤ n → ∀ i j, e n ≤ f i → f j < e (n + 2) → ¬ i < j := by
    intro n hn i j hi hj hij
    have h1 : m + 2 ≤ i := hf.le_iff_le.1 (hn.trans ((he.id_le n).trans hi))
    have h2 := (hm i (by omega)).trans_le (hf.monotone hij : f (i + 1) ≤ f j)
    have h3 := he.lt_iff_lt.1 (h2.trans hj)
    have h4 : n ≤ f i := (he.id_le n).trans hi
    have h5 : i ≤ f i := hf.id_le i
    omega
  filter_upwards [eventually_ge_atTop (f (m + 2))] with n hn i j h1 h2 h3 h4
  exact le_antisymm (not_lt.1 (key n hn j i h3 h2)) (not_lt.1 (key n hn i j h1 h4))

/-- Two consecutive intervals of `y γ` contain together at most `2 * |d|` elements of the sets
`y α` with `α ∈ d`, if `γ` is not greater than any element of `d`. -/
theorem eventually_card_le {e : Idx → ℕ → ℕ} (he : ∀ α, StrictMono (e α))
    (h : ∀ α, ∀ β < α, ∀ᶠ n in atTop, e β (2 * e α n) < e α (n + 1)) (γ : Idx) (d : Finset Idx)
    (hd : ∀ α ∈ d, γ ≤ α) : ∀ᶠ n in atTop, ∀ T : Finset ℕ,
      (∀ x ∈ T, e γ n ≤ x ∧ x < e γ (n + 2) ∧ ∃ α ∈ d, x ∈ range (e α)) → T.card ≤ 2 * d.card := by
  have h1 : ∀ᶠ n in atTop, ∀ α ∈ d, γ < α → ∀ i j, e γ n ≤ e α i → e α i < e γ (n + 2) →
      e γ n ≤ e α j → e α j < e γ (n + 2) → i = j := by
    rw [Filter.eventually_all_finset]
    intro α _
    by_cases hα : γ < α
    · filter_upwards [eventually_unique (he γ) (he α) (h α γ hα)] with n hn _ using hn
    · exact Eventually.of_forall fun n h => (hα h).elim
  filter_upwards [h1] with n hn T hT
  classical
  have h2 : T ⊆ d.biUnion fun α => T.filter (· ∈ range (e α)) := by
    intro x hx
    obtain ⟨α, hα, hxα⟩ := (hT x hx).2.2
    exact Finset.mem_biUnion.2 ⟨α, hα, Finset.mem_filter.2 ⟨hx, hxα⟩⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun α hα => ?_
  rcases (hd α hα).eq_or_lt with rfl | hlt
  · refine (Finset.card_le_card (t := {e γ n, e γ (n + 1)}) fun x hx => ?_).trans
      Finset.card_le_two
    obtain ⟨hx, i, rfl⟩ := Finset.mem_filter.1 hx
    have h3 := (he γ).le_iff_le.1 (hT _ hx).1
    have h4 := (he γ).lt_iff_lt.1 (hT _ hx).2.1
    rcases (by omega : i = n ∨ i = n + 1) with rfl | rfl <;> simp
  · refine (Finset.card_le_one.2 fun x hx x' hx' => ?_).trans one_le_two
    obtain ⟨hx, i, rfl⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx', j, rfl⟩ := Finset.mem_filter.1 hx'
    rw [hn α hα hlt i j (hT _ hx).1 (hT _ hx).2.1 (hT _ hx').1 (hT _ hx').2.1]

/-- **Lemma 1.** There are infinite sets `y α`, `α < 𝔟`, such that for every `g : ω → ω` there is
`γ < 𝔟` such that for each nonempty finite set `d` of ordinals in `[γ, 𝔟)` the symmetric difference
`Y_d` is infinite and is disjoint from `[k, g k)` for infinitely many `k`. -/
theorem lemma_1 : ∃ y : Idx → Set ℕ, (∀ α, (y α).Infinite) ∧ ∀ g : ℕ → ℕ, ∃ γ : Idx,
    ∀ d : Finset Idx, d.Nonempty → (∀ α ∈ d, γ ≤ α) →
      (oddSet y d).Infinite ∧ ∃ᶠ k in atTop, Disjoint (oddSet y d) (Ico k (g k)) := by
  classical
  obtain ⟨b, hb⟩ := exists_unbounded_family
  -- a family of increasing functions without an upper bound
  let b' : Idx → ℕ → ℕ := fun α k => (Finset.range (k + 1)).sup (b α)
  have hb'm α : Monotone (b' α) := fun i j hij =>
    Finset.sup_mono (Finset.range_subset_range.2 (by omega))
  have hb'b α k : b α k ≤ b' α k := Finset.le_sup (f := b α) (Finset.self_mem_range_succ k)
  obtain ⟨e, he, hg, hlt⟩ := exists_enumerations b'
  refine ⟨fun α => range (e α), fun α => infinite_range_of_injective (he α).injective,
    fun g => ?_⟩
  have hmem (d : Finset Idx) (x : ℕ) (hx : x ∈ oddSet (fun α => range (e α)) d) :
      ∃ α ∈ d, x ∈ range (e α) := by
    obtain ⟨α, hα⟩ := Finset.card_pos.1 (Odd.pos hx)
    exact ⟨α, (Finset.mem_filter.1 hα).1, (Finset.mem_filter.1 hα).2⟩
  -- an increasing function above `g`, and its iterates
  let G : ℕ → ℕ := fun k => k + 1 + (Finset.range (k + 1)).sup g
  have hGk k : k < G k := by simp only [G]; omega
  have hGg k : g k ≤ G k :=
    (Finset.le_sup (f := g) (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)
  obtain ⟨γ, hγ⟩ : ∃ γ, ∃ᶠ k in atTop, G^[k] k < b' γ k := by
    by_contra hcon
    push Not at hcon
    refine hb ⟨fun k => G^[k] k, ?_⟩
    rintro _ ⟨α, rfl⟩
    have := hcon α
    filter_upwards [this] with k hk
    exact (hb'b α k).trans hk
  refine ⟨γ, fun d hdne hd => ⟨?_, ?_⟩⟩
  · -- `Y_d` is infinite
    set β := d.min' hdne with hβ
    have hβd : β ∈ d := d.min'_mem hdne
    rw [infinite_iff_exists_gt]
    intro N
    -- a point of `y β` that is in no other `y α` with `α ∈ d`
    suffices h : ∃ x > N, x ∈ range (e β) ∧ ∀ α ∈ d.erase β, x ∉ range (e α) by
      obtain ⟨x, hxN, hx, hx'⟩ := h
      refine ⟨x, ?_, hxN⟩
      have : d.filter (fun α => x ∈ range (e α)) = {β} := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h => ?_, by rintro rfl; exact ⟨hβd, hx⟩⟩
        by_contra hne
        exact hx' α (Finset.mem_erase.2 ⟨hne, h.1⟩) h.2
      change Odd (d.filter (fun α => x ∈ range (e α))).card
      rw [this]
      simp
    rcases (d.erase β).eq_empty_or_nonempty with h0 | hne
    · refine ⟨e β (N + 1), ?_, ⟨_, rfl⟩, by simp [h0]⟩
      exact (he β).id_le (N + 1)
    · set α := (d.erase β).min' hne
      have hα : α ∈ d.erase β := Finset.min'_mem _ _
      have hβα : β < α := lt_of_le_of_ne (d.min'_le _ (Finset.mem_of_mem_erase hα))
        (Finset.ne_of_mem_erase hα).symm
      have h1 := eventually_card_le he hlt α (d.erase β) fun α' h => Finset.min'_le _ _ h
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and ((hlt α β hβα).and
        (eventually_gt_atTop (N + 2 * (d.erase β).card)))).exists
      have hnp : n ≤ e α n := (he α).id_le n
      set p := e α n
      by_contra hcon
      push Not at hcon
      have := hn1 ((Finset.Ico p (2 * p)).image (e β)) (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_Ico] at hj
        have h2 : j ≤ e β j := (he β).id_le j
        refine ⟨hj.1.trans h2, ?_, hcon _ (by omega) ⟨j, rfl⟩⟩
        exact ((he β) hj.2).trans (hn2.trans (he α (by omega))))
      rw [Finset.card_image_of_injective _ (he β).injective, Nat.card_Ico] at this
      omega
  · -- `Y_d` has gaps
    rw [frequently_atTop]
    intro K
    have h1 := eventually_card_le he hlt γ d hd
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h1
    obtain ⟨k, hk, hkγ⟩ := frequently_atTop.1 hγ (K + e γ n₀ + 2 * d.card + 1)
    -- the interval of `y γ` that contains `k`
    obtain ⟨n, hn, hnk, hkn⟩ : ∃ n ≥ n₀, e γ n ≤ k ∧ k < e γ (n + 1) := by
      have hex : ∃ n, k < e γ n := ⟨k + 1, (he γ).id_le (k + 1)⟩
      have h2 := Nat.find_spec hex
      have h3 := fun m => Nat.find_min hex (m := m)
      set n := Nat.find hex
      have h4 : n₀ < n := (he γ).lt_iff_lt.1 (by omega)
      refine ⟨n - 1, by omega, not_lt.1 (h3 _ (by omega)), ?_⟩
      rwa [show n - 1 + 1 = n by omega]
    have h2 : G^[k] k < e γ (n + 2) :=
      hkγ.trans ((hb'm γ hkn.le).trans_lt (hg γ (n + 1)))
    have hmono : StrictMono fun i => G^[i] k := strictMono_nat_of_lt_succ fun i => by
      rw [Function.iterate_succ_apply']; exact hGk _
    by_contra hcon
    push Not at hcon
    have h3 (i : ℕ) : ∃ x, G^[i] k ≤ x ∧ x < G^[i + 1] k ∧ ∃ α ∈ d, x ∈ range (e α) := by
      have h4 : k ≤ G^[i] k := hmono.monotone i.zero_le
      have h5 := hcon (G^[i] k) (by omega)
      rw [Set.not_disjoint_iff] at h5
      obtain ⟨x, hx, hx1, hx2⟩ := h5
      refine ⟨x, hx1, ?_, hmem d x hx⟩
      rw [Function.iterate_succ_apply']
      exact hx2.trans_le (hGg _)
    choose x hx1 hx2 hx3 using h3
    have hxm : StrictMono x := strictMono_nat_of_lt_succ fun i => (hx2 i).trans_le (hx1 _)
    have h4 := hn₀ n hn ((Finset.range k).image x) (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_range] at hi
      refine ⟨hnk.trans ((hmono.monotone i.zero_le).trans (hx1 i)), ?_, hx3 i⟩
      exact ((hx2 i).trans_le (hmono.monotone (by omega : i + 1 ≤ k))).trans h2)
    rw [Finset.card_image_of_injective _ hxm.injective, Finset.card_range] at h4
    omega

end SuitableSetExtensions
