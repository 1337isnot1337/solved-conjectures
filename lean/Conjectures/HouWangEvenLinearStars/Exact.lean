import Conjectures.HouWangEvenLinearStars.Endgame

/-!
# The exact bound off `W`

With the core configuration at hand, every member that meets the core has a permitted trace. A
member missing the core would cost more sets than the boundedly many such members contribute.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

namespace Near

variable {r l q L B n : ℕ} {𝒜 : Family n} {W X : Finset (Fin n)} {C : Cfg n l}
  (N : Near r l q L B n 𝒜 W X C.G) (hT : ∀ u ∈ C.P₀, Rich 𝒜 L {C.z, C.c, u})
include N hT

/-- The star at `z` with one petal through `c` and a vertex of `P₀`. -/
lemma z_star {E : Finset (Fin n)} (hE : E ∈ 𝒜) (hz : C.z ∈ E) (hiso : ∀ y ∈ E, ¬ C.G.Adj C.z y)
    (hc : C.c ∉ E) : C.P₀ ⊆ E := by
  intro u hu
  by_contra huE
  refine N.star (star_split_cons N.unif (v := C.z) (nb C.G C.z) (fun x hx => ?_) (j := 1)
    (f := fun _ => C.c) (g := fun _ => u) (fun _ => ⟨fun h => ?_, fun h => ?_, hT u hu⟩)
    (fun i i' h => absurd (Subsingleton.elim i i') h) (by rw [C.deg_z]) N.hL' hE hz
    (fun x hx h => hiso x h (mem_nb.mp hx)) fun _ => ⟨hc, huE⟩)
  · have := N.rich _ _ (mem_nb.mp hx)
    exact ⟨this.1.symm, this.2⟩
  · exact C.z_iso (mem_union_right _ C.hc) (mem_nb.mp h)
  · exact C.z_iso (mem_union_left _ hu) (mem_nb.mp h)

/-- **Traces are permitted.** -/
lemma ok {E : Finset (Fin n)} (hE : E ∈ 𝒜) (hne : (E ∩ C.S).Nonempty) : C.Ok (E ∩ C.S) := by
  have hnb : ∀ c ∈ E ∩ C.S, c ≠ C.z → ∃ y ∈ E ∩ C.S, C.G.Adj c y := by
    intro c hc hcz
    obtain ⟨hcE, hcS⟩ := mem_inter.mp hc
    obtain ⟨y, hy, h⟩ := N.nbr hE hcE (C.deg hcS hcz)
    exact ⟨y, mem_inter.mpr ⟨hy, C.parts.sup _ _ h.symm⟩, h⟩
  by_cases hz : C.z ∈ E ∩ C.S ∧ ∀ y ∈ E ∩ C.S, ¬ C.G.Adj C.z y
  swap
  · refine Or.inl ⟨hne, fun c hc => ?_⟩
    by_cases hcz : c = C.z
    · subst hcz; by_contra h; push Not at h; exact hz ⟨hc, h⟩
    · exact hnb c hc hcz
  right
  obtain ⟨hzE, hiso⟩ := hz
  have hsub : (E ∩ C.S).erase C.z ⊆ C.P₀ ∪ C.Q₀ := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_erase.mp hx
    have h3 := hiso x h2
    rw [C.parts.zadj, not_or] at h3
    rcases (C.parts.cover x).mp (mem_inter.mp h2).2 with h | (h | h) | (h | h)
    exacts [absurd h h1, absurd h h3.1, mem_union_left _ h, absurd h h3.2, mem_union_right _ h]
  have hlast : C.c ∈ E ∩ C.S ∨ C.P₀ ⊆ E ∩ C.S := by
    by_cases hc : C.c ∈ E
    · exact Or.inl (mem_inter.mpr ⟨hc, C.Q₀_sub C.hc⟩)
    · exact Or.inr (subset_inter (N.z_star hT hE (mem_inter.mp hzE).1 (fun y hy h =>
        hiso y (mem_inter.mpr ⟨hy, C.parts.sup _ _ h.symm⟩) h) hc) C.P₀_sub)
  -- each side forces the other
  have hPQ : ∀ x ∈ E ∩ C.S, x ∈ C.P₀ → ∃ y ∈ E ∩ C.S, y ∈ C.Q₀ := by
    intro x hx hxP
    obtain ⟨y, hy, h⟩ := hnb x hx (C.P₀_ne hxP)
    have hyz : y ≠ C.z := fun e => hiso x hx (e ▸ h.symm)
    refine ⟨y, hy, (mem_union.mp (hsub (mem_erase.mpr ⟨hyz, hy⟩))).resolve_left fun h' => ?_⟩
    exact C.parts.indP x (mem_union_right _ hxP) y (mem_union_right _ h') h
  have hQP : ∀ x ∈ E ∩ C.S, x ∈ C.Q₀ → ∃ y ∈ E ∩ C.S, y ∈ C.P₀ := by
    intro x hx hxP
    obtain ⟨y, hy, h⟩ := hnb x hx (C.Q₀_ne hxP)
    have hyz : y ≠ C.z := fun e => hiso x hx (e ▸ h.symm)
    refine ⟨y, hy, (mem_union.mp (hsub (mem_erase.mpr ⟨hyz, hy⟩))).resolve_right fun h' => ?_⟩
    exact C.parts.indQ x (mem_union_right _ hxP) y (mem_union_right _ h') h
  refine ⟨hzE, hsub, ?_, ?_, hlast⟩ <;> rcases hlast with h | h
  · exact hQP _ h C.hc
  · obtain ⟨u, hu⟩ := card_pos.mp (by rw [C.parts.cP₀]; omega : 0 < C.P₀.card)
    exact ⟨u, h hu, hu⟩
  · exact ⟨_, h, C.hc⟩
  · obtain ⟨u, hu⟩ := card_pos.mp (by rw [C.parts.cP₀]; omega : 0 < C.P₀.card)
    exact hPQ u (h hu) hu

end Near

/-- **Exact bound off `W`.** -/
theorem exact_off (r l q L B : ℕ) (hr : 4 ≤ r) : ∃ n₀, ∀ n ≥ n₀,
    ∀ (𝒜 : Family n) (W X : Finset (Fin n)) (C : Cfg n l), Near r l q L B n 𝒜 W X C.G →
      Disjoint W C.S → (∀ u ∈ C.P₀, Rich 𝒜 L {C.z, C.c, u}) →
      𝒜.card ≤ (C.off r W).card ∧ (𝒜.card = (C.off r W).card → 𝒜 = C.off r W) := by
  obtain ⟨n₀, hn₀⟩ := pow_lt_choose (L + 2 ^ B) (r - 4) (q + (4 * l + 3) + 1)
  refine ⟨n₀ + 4 * l + 2, fun n hn 𝒜 W X C N hWS hT => ?_⟩
  have hsm := hn₀ n (by omega)
  rw [show r - 4 + 1 = r - 3 by omega] at hsm
  have hrA := N.unif
  have hin : ∀ E ∈ 𝒜, (E ∩ C.S).Nonempty → E ∈ C.off r W := fun E hE hne =>
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hrA E hE⟩, N.off E hE, N.ok hT hE hne⟩
  obtain ⟨f, g, hfg, hfgd⟩ := C.matching (by omega)
  have hfS : ∀ i, f i ∈ C.S ∧ g i ∈ C.S := fun i =>
    ⟨C.parts.sup _ _ (hfg i), C.parts.sup _ _ (hfg i).symm⟩
  -- a point of a member missing `S` has a matching edge without a rich triple
  have hpoor : ∀ E ∈ 𝒜, ¬ (E ∩ C.S).Nonempty → ∀ v ∈ E, ∃ i, ¬ Rich 𝒜 L {v, f i, g i} := by
    intro E hE hno v hv
    by_contra hcon; push Not at hcon
    have hES : ∀ z ∈ C.S, z ∉ E := fun z hz hz' => hno ⟨z, mem_inter.mpr ⟨hz', hz⟩⟩
    exact N.no_matching hE hv le_rfl hcon hfgd fun i => ⟨hES _ (hfS i).1, hES _ (hfS i).2⟩
  have hinX : ∀ E ∈ 𝒜, ¬ (E ∩ C.S).Nonempty → E ⊆ X := by
    intro E hE hno v hv
    by_contra hvX
    obtain ⟨i, hi⟩ := hpoor E hE hno v hv
    have := hfg i
    rw [← N.link v hvX] at this
    exact hi this.2.2.2.2.2
  by_cases hall : ∀ E ∈ 𝒜, (E ∩ C.S).Nonempty
  · have hsub : 𝒜 ⊆ C.off r W := fun E hE => hin E hE (hall E hE)
    exact ⟨card_le_card hsub, fun h => eq_of_subset_of_card_le hsub h.ge⟩
  push Not at hall
  obtain ⟨E₀, hE₀, hno⟩ := hall
  have hno' : ¬ (E₀ ∩ C.S).Nonempty := by rw [hno]; simp
  obtain ⟨v, hv⟩ := card_pos.mp (by rw [hrA E₀ hE₀]; omega : 0 < E₀.card)
  obtain ⟨i, hi⟩ := hpoor E₀ hE₀ hno' v hv
  have hvS : v ∉ C.S := fun h => hno' ⟨v, mem_inter.mpr ⟨hv, h⟩⟩
  have hvW : v ∉ W := disjoint_left.mp (N.off E₀ hE₀) hv
  set P : Finset (Fin n) := {v, f i, g i} with hP
  have hPc : P.card = 3 := card_eq_three.mpr ⟨_, _, _, fun e => hvS (by rw [e]; exact (hfS i).1),
    fun e => hvS (by rw [e]; exact (hfS i).2), (hfg i).ne, rfl⟩
  set K := insert v (W ∪ C.S) with hK
  have hPK : P ⊆ K := by
    intro z hz; simp only [hP, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ (hfS i).1)
    · exact mem_insert_of_mem (mem_union_right _ (hfS i).2)
  have hKc : K.card ≤ q + (4 * l + 3) + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) _)
    rw [N.cardW, C.card_S]
  have h1 := card_trace K P hPK (r := r) (by omega)
  rw [Fintype.card_fin, hPc] at h1
  have h2 := card_filter_poor hrA hi
  rw [hPc, Fintype.card_fin, Nat.sub_sub] at h2
  set 𝒳 := (univ.powersetCard r).filter fun Y => Y ∩ K = P with h𝒳
  have h𝒳sub : 𝒳 ⊆ C.off r W := by
    intro Y hY
    obtain ⟨hY, hYK⟩ := mem_filter.mp hY
    have hYW : Disjoint Y W := disjoint_left.mpr fun z hz hz' => by
      have : z ∈ Y ∩ K := mem_inter.mpr ⟨hz, mem_insert_of_mem (mem_union_left _ hz')⟩
      rw [hYK] at this; simp only [hP, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [hvW hz', disjoint_left.mp hWS hz' (hfS i).1, disjoint_left.mp hWS hz' (hfS i).2]
    have hYS : Y ∩ C.S = {f i, g i} := by
      ext z; rw [mem_inter]
      constructor
      · rintro ⟨a, b⟩
        have : z ∈ Y ∩ K := mem_inter.mpr ⟨a, mem_insert_of_mem (mem_union_right _ b)⟩
        rw [hYK, hP, mem_insert] at this
        exact this.resolve_left fun e => hvS (e ▸ b)
      · intro hz
        have : z ∈ Y ∩ K := by rw [hYK]; exact mem_insert_of_mem hz
        refine ⟨(mem_inter.mp this).1, ?_⟩
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [(hfS i).1, (hfS i).2]
    refine mem_filter.mpr ⟨hY, hYW, ?_⟩
    rw [hYS]; exact Or.inl (tr_card_two.mpr (pair_mem_prs.mpr (hfg i))).2
  have h3 : 𝒜 ⊆ (C.off r W \ 𝒳) ∪ (𝒜.filter (P ⊆ ·) ∪ X.powerset) := by
    intro E hE
    by_cases hne : (E ∩ C.S).Nonempty
    · by_cases hEX : E ∈ 𝒳
      · refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hE, ?_⟩))
        rw [← (mem_filter.mp hEX).2]; exact inter_subset_left
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hin E hE hne, hEX⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_powerset.mpr (hinX E hE hne)))
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_sdiff_of_subset h𝒳sub, h1, card_powerset] at h4
  have h5 := card_le_card h𝒳sub
  rw [h1] at h5
  have h6 : 2 ^ X.card ≤ 2 ^ B * n ^ (r - 4) :=
    (Nat.pow_le_pow_right (by omega) N.cardX).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have h7 : (n - (q + (4 * l + 3) + 1)).choose (r - 3) ≤ (n - K.card).choose (r - 3) :=
    Nat.choose_le_choose _ (by omega)
  rw [add_mul] at hsm
  rw [show r - (3 + 1) = r - 4 by omega] at h2
  have : 𝒜.card < (C.off r W).card := by omega
  exact ⟨this.le, fun h => absurd h this.ne⟩

/-- **The end of the upper bound.** For large `n`, a family off a `q`-set `W` without a linear
`(2l + 2)`-star has at most `c_r(n - q)` members, and equality holds only for the construction. -/
theorem star_off (r l q L : ℕ) (hr : 4 ≤ r) (hl : 1 ≤ l) (hL : (2 * l + 4) * (r + 3) ≤ L) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (𝒜 : Family n) (W : Finset (Fin n)), (∀ E ∈ 𝒜, E.card = r) →
      (∀ E ∈ 𝒜, Disjoint E W) → W.card = q → ¬ HasLinStar 𝒜 (2 * l + 2) →
      𝒜.card ≤ coreSize r (2 * l + 2) (n - q) ∧ (𝒜.card = coreSize r (2 * l + 2) (n - q) →
        ∃ C : Cfg n l, Disjoint W C.S ∧ 𝒜 = C.off r W) := by
  obtain ⟨C₁, n₁, B, hcnt⟩ := counting r l hr L hL (ee l * (q + (4 * l + 3)))
  obtain ⟨n₂, hcfg⟩ := exists_cfg r l q L B hr hl
  obtain ⟨n₃, hex⟩ := exact_off r l q L B hr
  refine ⟨n₁ + n₂ + n₃ + B + q + 4 * l + 5, fun n hn 𝒜 W hu hW hq hs => ?_⟩
  suffices h : coreSize r (2 * l + 2) (n - q) ≤ 𝒜.card → ∃ C : Cfg n l, Disjoint W C.S ∧
      𝒜.card ≤ (C.off r W).card ∧ (𝒜.card = (C.off r W).card → 𝒜 = C.off r W) by
    by_cases hv : coreSize r (2 * l + 2) (n - q) ≤ 𝒜.card
    · obtain ⟨C, h1, h2, h3⟩ := h hv
      rw [C.off_card_core h1, hq] at h2 h3
      exact ⟨h2, fun e => ⟨C, h1, h3 e⟩⟩
    · exact ⟨by omega, fun e => absurd e.ge hv⟩
  intro hv
  have h1 := coreSize_ge (r := r) hr hl (show 4 * l + 3 ≤ n - q by omega)
  have h2 := Nat.mul_le_mul_left (ee l) (choose_shift n (q + (4 * l + 3)) (r - 3))
  rw [show r - 3 + 1 = r - 2 by omega, ← Nat.sub_sub, mul_add, ← mul_assoc] at h2
  obtain ⟨H, h3, h4, X, h5, h6⟩ := (hcnt n (by omega) 𝒜 hu hs).2 (by
    change ee l * _ ≤ _; omega)
  have N : Near r l q L B n 𝒜 W X H := ⟨hr, hl, hL, hu, hW, hq, hs, h3, h4, h5, h6, by omega⟩
  obtain ⟨C, rfl, hS, hT⟩ := hcfg n (by omega) 𝒜 W X H N hv
  have hWS : Disjoint W C.S := hS ▸ N.supp_off
  exact ⟨C, hWS, hex n (by omega) 𝒜 W X C N hWS hT⟩

end

end HouWangEvenLinearStars
