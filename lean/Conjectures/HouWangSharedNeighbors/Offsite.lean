import Conjectures.HouWangSharedNeighbors.PairCount
import Conjectures.HouWangSharedNeighbors.Sizes
import Conjectures.HouWangSharedNeighbors.Balance

/-!
# The exact bound off `W`

If the rich pairs off `W` form the core graph `H` on `S`, the members off `W` have no trace on `S`
with an isolated vertex. A member missing `S` would cost more sets than the boundedly many such
members can contribute.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

/-- **Exact bound off `W`.** -/
theorem offsite (r l q L B : ℕ) (hr : 4 ≤ r) (hL : (2 * l + 1) * (r + 3) ≤ L) : ∃ n₀, ∀ n ≥ n₀,
    ∀ (𝒜 : Family n) (W S X : Finset (Fin n)) (H : SimpleGraph (Fin n)),
      (∀ E ∈ 𝒜, E.card = r) → (∀ E ∈ 𝒜, Disjoint E W) → W.card = q → Disjoint W S →
      S.card ≤ 4 * l + 2 → ¬ HasLinStar 𝒜 (2 * l + 1) →
      (∀ x y, H.Adj x y → (richG 𝒜 L).Adj x y) → (∀ x y, H.Adj x y → x ∈ S) →
      (∀ v ∈ S, (nb H v).card = 2 * l) → HasMatching H (2 * l) → X.card ≤ B →
      (∀ v ∉ X, linkG 𝒜 L v = H) →
      𝒜.card ≤ (offFam r W S H).card ∧ (𝒜.card = (offFam r W S H).card → 𝒜 = offFam r W S H) := by
  obtain ⟨n₀, hn₀⟩ := pow_lt_choose (L + 2 ^ B) (r - 4) (q + (4 * l + 2) + 1)
  refine ⟨n₀ + 1, fun n hn 𝒜 W S X H hrA hAW hW hWS hS hstar hHR hHS hdeg hmat hX hXH => ?_⟩
  have hsm := hn₀ n (by omega)
  rw [show r - 4 + 1 = r - 3 by omega] at hsm
  have hrA' : ∀ E ∈ 𝒜, E.card ≤ r := fun E hE => (hrA E hE).le
  -- traces have no isolated vertex
  have htr : ∀ E ∈ 𝒜, (E ∩ S).Nonempty → E ∈ offFam r W S H := by
    intro E hE hne
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hrA E hE⟩, hAW E hE, hne,
      fun x hx => ?_⟩
    by_contra hcon; push Not at hcon
    obtain ⟨hxE, hxS⟩ := mem_inter.mp hx
    let e := equivFinOfCardEq (hdeg x hxS)
    have hy : ∀ i, H.Adj x (e.symm i) := fun i => mem_nb.mp (e.symm i).2
    have hyE : ∀ i, (e.symm i : Fin n) ∉ E := fun i h =>
      hcon _ (mem_inter.mpr ⟨h, hHS _ _ (hy i).symm⟩) (hy i)
    refine hstar (star_of_rich_cons hrA' x (fun i => {x, (e.symm i : Fin n)})
      (fun i => (hHR _ _ (hy i)).2) (fun i => by simp) (fun i i' hne => ?_)
      (fun i => card_le_two.trans (by omega)) hE hxE (fun i => ?_) hL)
    · ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h, h' | h'⟩
        · exact h
        · exact h
        · exact h'
        · exact absurd (e.symm.injective (Subtype.ext (h.symm.trans h'))) hne
      · rintro rfl; simp
    · ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (h ▸ h') (hyE i)
      · rintro rfl; exact ⟨Or.inl rfl, hxE⟩
  obtain ⟨f, g, hfg, hfgd⟩ := hmat
  have hfS : ∀ i, f i ∈ S ∧ g i ∈ S := fun i => ⟨hHS _ _ (hfg i), hHS _ _ (hfg i).symm⟩
  -- a point of a member missing `S` has a matching edge without a rich triple
  have hpoor : ∀ E ∈ 𝒜, ¬ (E ∩ S).Nonempty → ∀ v ∈ E, ∃ i, ¬ Rich 𝒜 L {v, f i, g i} := by
    intro E hE hno v hv
    by_contra hcon; push Not at hcon
    have hES : ∀ z ∈ E, z ∉ S := fun z hz hz' => hno ⟨z, mem_inter.mpr ⟨hz, hz'⟩⟩
    refine hstar (star_of_rich_cons hrA' v (fun i => {v, f i, g i}) hcon (fun i => by simp)
      (fun i i' hne => ?_) (fun i => card_le_three) hE hv (fun i => ?_) hL)
    · ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h, h' | h'⟩
        · exact h
        · exact h
        · exact h'
        · refine absurd (show z ∈ ({f i', g i'} : Finset (Fin n)) by simpa using h')
            (disjoint_left.mp (hfgd i i' hne) (by simpa using h))
      · rintro rfl; simp
    · ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h | h, h'⟩
        · exact h
        · exact absurd (hfS i).1 (h ▸ hES z h')
        · exact absurd (hfS i).2 (h ▸ hES z h')
      · rintro rfl; exact ⟨Or.inl rfl, hv⟩
  have hinX : ∀ E ∈ 𝒜, ¬ (E ∩ S).Nonempty → E ⊆ X := by
    intro E hE hno v hv
    by_contra hvX
    obtain ⟨i, hi⟩ := hpoor E hE hno v hv
    have := hfg i
    rw [← hXH v hvX] at this
    exact hi this.2.2.2.2.2
  by_cases hall : ∀ E ∈ 𝒜, (E ∩ S).Nonempty
  · have hsub : 𝒜 ⊆ offFam r W S H := fun E hE => htr E hE (hall E hE)
    exact ⟨card_le_card hsub, fun h => eq_of_subset_of_card_le hsub h.ge⟩
  push Not at hall
  obtain ⟨E₀, hE₀, hno⟩ := hall
  have hno' : ¬ (E₀ ∩ S).Nonempty := by rw [hno]; simp
  obtain ⟨v, hv⟩ := card_pos.mp (by rw [hrA E₀ hE₀]; omega : 0 < E₀.card)
  obtain ⟨i, hi⟩ := hpoor E₀ hE₀ hno' v hv
  have hvS : v ∉ S := fun h => hno' ⟨v, mem_inter.mpr ⟨hv, h⟩⟩
  have hvW : v ∉ W := disjoint_left.mp (hAW E₀ hE₀) hv
  set P : Finset (Fin n) := {v, f i, g i} with hP
  have hPc : P.card = 3 := card_eq_three.mpr ⟨_, _, _, fun e => hvS (by rw [e]; exact (hfS i).1),
    fun e => hvS (by rw [e]; exact (hfS i).2), (hfg i).ne, rfl⟩
  set K := insert v (W ∪ S) with hK
  have hPK : P ⊆ K := by
    intro z hz; simp only [hP, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ (hfS i).1)
    · exact mem_insert_of_mem (mem_union_right _ (hfS i).2)
  have hKc : K.card ≤ q + (4 * l + 2) + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) _)
    omega
  have h1 := card_trace K P hPK (r := r) (by omega)
  rw [Fintype.card_fin, hPc] at h1
  have h2 := card_filter_poor hrA hi
  rw [hPc, Fintype.card_fin, Nat.sub_sub] at h2
  set 𝒳 := (univ.powersetCard r).filter fun Y => Y ∩ K = P with h𝒳
  have h𝒳sub : 𝒳 ⊆ offFam r W S H := by
    intro Y hY
    obtain ⟨hY, hYK⟩ := mem_filter.mp hY
    have hYW : Disjoint Y W := disjoint_left.mpr fun z hz hz' => by
      have : z ∈ Y ∩ K := mem_inter.mpr ⟨hz, mem_insert_of_mem (mem_union_left _ hz')⟩
      rw [hYK] at this; simp only [hP, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [hvW hz', disjoint_left.mp hWS hz' (hfS i).1, disjoint_left.mp hWS hz' (hfS i).2]
    have hYS : Y ∩ S = {f i, g i} := by
      ext z; rw [mem_inter]
      constructor
      · rintro ⟨a, b⟩
        have : z ∈ Y ∩ K := mem_inter.mpr ⟨a, mem_insert_of_mem (mem_union_right _ b)⟩
        rw [hYK, hP, mem_insert] at this
        exact this.resolve_left fun e => hvS (e ▸ b)
      · intro hz
        have : z ∈ Y ∩ K := by rw [hYK, hP]; exact mem_insert_of_mem hz
        refine ⟨(mem_inter.mp this).1, ?_⟩
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [(hfS i).1, (hfS i).2]
    refine mem_filter.mpr ⟨hY, hYW, ?_⟩
    rw [hYS]; exact (tr_card_two.mpr (pair_mem_prs.mpr (hfg i))).2
  have h3 : 𝒜 ⊆ (offFam r W S H \ 𝒳) ∪ (𝒜.filter (P ⊆ ·) ∪ X.powerset) := by
    intro E hE
    by_cases hne : (E ∩ S).Nonempty
    · by_cases hEX : E ∈ 𝒳
      · refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hE, ?_⟩))
        rw [← (mem_filter.mp hEX).2]; exact inter_subset_left
      · exact mem_union_left _ (mem_sdiff.mpr ⟨htr E hE hne, hEX⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_powerset.mpr (hinX E hE hne)))
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_sdiff_of_subset h𝒳sub, h1, card_powerset] at h4
  have h5 := card_le_card h𝒳sub
  rw [h1] at h5
  have h6 : 2 ^ X.card ≤ 2 ^ B * n ^ (r - 4) :=
    (Nat.pow_le_pow_right (by omega) hX).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have h7 : (n - (q + (4 * l + 2) + 1)).choose (r - 3) ≤ (n - K.card).choose (r - 3) :=
    Nat.choose_le_choose _ (by omega)
  rw [add_mul] at hsm
  rw [show r - (3 + 1) = r - 4 by omega] at h2
  have : 𝒜.card < (offFam r W S H).card := by omega
  exact ⟨this.le, fun h => absurd h this.ne⟩

end

end HouWangSharedNeighbors
