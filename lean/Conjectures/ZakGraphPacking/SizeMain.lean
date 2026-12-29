import Conjectures.ZakGraphPacking.Size

/-!
# The size theorem

`size_fin`: for fixed `γ` and large `n`, graphs on `Fin n` of maximum degree at most `(1 - γ) n`
with at most `3n - 8` edges in total pack, except for the pairs of `SizeExc`.
-/

open Finset Filter

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {U : Ultrafilter ℕ} {n : ℕ → ℕ} {F G H : ∀ k, SimpleGraph (Fin (n k))}

/-- The vertices with index in `C`. -/
def vset (n : ℕ) (C : Finset ℕ) : Finset (Fin n) := univ.filter fun v => v.val ∈ C

lemma mem_vset {n : ℕ} {C : Finset ℕ} {v : Fin n} : v ∈ vset n C ↔ v.val ∈ C := by simp [vset]

lemma card_vset {n : ℕ} {C : Finset ℕ} (h : ∀ i ∈ C, i < n) : (vset n C).card = C.card :=
  card_bij (fun v _ => v.val) (fun _ hv => mem_vset.mp hv) (fun _ _ _ _ e => Fin.ext e)
    fun i hi => ⟨⟨i, h i hi⟩, mem_vset.mpr hi, rfl⟩

lemma card_nbr_vset {n : ℕ} (F : SimpleGraph (Fin n)) {C : Finset ℕ} {L : ℕ}
    (hC : ∀ i ∈ C, i < L) (v : Fin n) :
    ((vset n C).filter fun a => F.Adj v a).card = (prof F L v ∩ C).card := by
  refine card_bij (fun a _ => a.val) (fun a ha => ?_) (fun a _ b _ e => Fin.ext e) fun i hi => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp ha
    rw [mem_vset] at h1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hC _ h1), a.2, h2.symm⟩, h1⟩
  · obtain ⟨h1, h2⟩ := mem_inter.mp hi
    obtain ⟨-, h3, h4⟩ := mem_filter.mp h1
    exact ⟨⟨i, h3⟩, mem_filter.mpr ⟨mem_vset.mpr h2, h4.symm⟩, rfl⟩

/-- When every supported profile has at least `j` elements in `C`, nearly every vertex has at
least `j` neighbours in `C`. -/
lemma Good.cross_ge (h : Good U n F) {C : Finset ℕ} {j : ℕ}
    (hj : ∀ I, Supp U n F I → j ≤ (I ∩ C).card) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in U, (j - ε) * n k ≤ cross (F k) (vset (n k) C) := by
  have h1 : ∀ᶠ k in U, ((univ.filter fun v =>
      ((vset (n k) C).filter fun a => (F k).Adj v a).card < j).card : ℝ) ≤
        ε / (2 * (j + 1)) * n k := by
    by_contra hc
    obtain ⟨I, hI, h1⟩ := h.exists_supp_prop (fun _ k => univ.filter fun v =>
      ((vset (n k) C).filter fun a => (F k).Adj v a).card < j) (fun _ _ _ _ => subset_rfl)
      (by positivity : 0 < ε / (2 * (j + 1)))
      (fun _ => (Ultrafilter.eventually_not.mpr hc).mono fun k hk => (not_le.mp hk).le)
    obtain ⟨k, v, hv, e⟩ := h1 ((I ∪ C).sup id + 1) fun i hi =>
      Nat.lt_succ_of_le (le_sup (f := id) (mem_union_left _ hi))
    have h2 := (mem_filter.mp hv).2
    rw [card_nbr_vset (F k) (L := (I ∪ C).sup id + 1) (fun i hi =>
      Nat.lt_succ_of_le (le_sup (f := id) (mem_union_right _ hi))) v, e] at h2
    exact absurd (hj I hI) (not_le.mpr h2)
  obtain ⟨N, hN⟩ := exists_nat_ge (j * C.card / (ε / 2))
  filter_upwards [h1, h.big N, h.big (C.sup id + 1)] with k h1 h2 h3
  set A := vset (n k) C
  have cA : A.card = C.card := card_vset fun i hi =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hi)) h3
  set low := univ.filter fun v => (A.filter fun a => (F k).Adj v a).card < j
  have h4 : ∀ v ∈ univ.filter (· ∉ A), j ≤ (A.filter fun a => (F k).Adj v a).card +
      if (A.filter fun a => (F k).Adj v a).card < j then j else 0 := by
    intro v _; split_ifs with h <;> omega
  have h5 := sum_le_sum h4
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h5
  have h6 : ((univ.filter (· ∉ A)).filter fun v => (A.filter fun a => (F k).Adj v a).card < j).card
      ≤ low.card := card_le_card (filter_subset_filter _ (subset_univ _))
  have h7 : (univ.filter (· ∉ A)).card + A.card = n k := by
    rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_add_card_eq_card (subset_univ _),
      card_univ, Fintype.card_fin]
  have h8 : n k * j ≤ cross (F k) A + low.card * j + C.card * j := by
    have e : n k * j = (univ.filter (· ∉ A)).card * j + C.card * j := by
      rw [← add_mul, ← cA, h7]
    rw [e]
    have h8 := h5.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h6) _)
    unfold cross
    convert Nat.add_le_add_right h8 _
  have h9 := (Nat.cast_le (α := ℝ)).mpr h8
  push_cast at h9
  have h10 : (N : ℝ) ≤ n k := by exact_mod_cast h2
  have h11 : (j * C.card : ℝ) ≤ ε / 2 * n k := by
    have : j * C.card / (ε / 2) ≤ (n k : ℝ) := hN.trans h10
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have h12 : (low.card : ℝ) * j ≤ ε / 2 * n k := by
    calc (low.card : ℝ) * j ≤ (ε / (2 * (j + 1)) * n k) * (j + 1) := by gcongr; linarith
      _ = ε / 2 * n k := by field_simp
  linarith

lemma card_busy_le {α : Type*} [Fintype α] (G : SimpleGraph α) (C : Finset α) :
    (busy G C).card + 2 * cross G C ≤ 2 * G.edgeFinset.card := by
  have h1 := two_mul_edges G C
  have h2 : (busy G C).card ≤ ∑ x ∈ univ.filter (· ∉ C),
      ((univ.filter (· ∉ C)).filter fun y => G.Adj x y).card := by
    have h3 : busy G C ⊆ univ.filter (· ∉ C) := fun x hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_busy.mp hx).1⟩
    refine le_trans ?_ (sum_le_sum_of_subset h3)
    rw [card_eq_sum_ones]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨-, y, hy, hxy⟩ := mem_busy.mp hx
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, hxy⟩⟩
  omega

/-- Vertices outside `C` adjacent exactly to the vertices with index in `I ⊆ C` are plentiful. -/
lemma Good.clean (h : Good U n F) {C I : Finset ℕ} (hIC : I ⊆ C) (hI : Supp U n F I) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in U, ρ * n k ≤ (univ.filter fun x : Fin (n k) =>
      x ∉ vset (n k) C ∧ ∀ z, (F k).Adj x z ↔ z.val ∈ I).card + (busy (F k) (vset (n k) C)).card +
        C.card := by
  obtain ⟨ρ, hρ, hI⟩ := hI
  refine ⟨ρ, hρ, ?_⟩
  set L := C.sup id + 1
  have hL : ∀ i ∈ C, i < L := fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)
  filter_upwards [hI L, h.big L] with k h1 h2
  refine h1.trans ?_
  have h3 : cls (F k) univ L I ⊆ ((univ.filter fun x : Fin (n k) =>
      x ∉ vset (n k) C ∧ ∀ z, (F k).Adj x z ↔ z.val ∈ I) ∪ busy (F k) (vset (n k) C)) ∪
        vset (n k) C := by
    intro x hx
    have hx := (mem_filter.mp hx).2
    rw [filter_true_of_mem fun i hi => hL i (hIC hi)] at hx
    by_cases hxC : x ∈ vset (n k) C
    · exact mem_union_right _ hxC
    by_cases hb : x ∈ busy (F k) (vset (n k) C)
    · exact mem_union_left _ (mem_union_right _ hb)
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxC, fun z => ?_⟩))
    constructor
    · intro hxz
      have hz : z ∈ vset (n k) C := by
        by_contra hz
        exact hb (mem_busy.mpr ⟨hxC, z, hz, hxz⟩)
      rw [← hx]
      exact mem_filter.mpr ⟨mem_range.mpr (hL _ (mem_vset.mp hz)), z.2, hxz.symm⟩
    · intro hz
      rw [← hx] at hz
      obtain ⟨-, _, hz⟩ := mem_filter.mp hz
      exact hz.symm
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_vset fun i hi => lt_of_lt_of_le (hL i hi) h2] at h4
  exact_mod_cast h4

/-- A family of two-element sets which pairwise meet and have no common element consists of the
three pairs of a triple. -/
lemma triple_of_intersecting {S : Finset ℕ → Prop} (h2 : ∀ I, S I → I.card = 2)
    (hi : ∀ I J, S I → S J → (I ∩ J).Nonempty) (ha : ∀ i, ∃ I, S I ∧ i ∉ I) :
    ∃ A : Finset ℕ, A.card = 3 ∧ (∀ a ∈ A, S (A.erase a)) ∧ ∀ I, S I → I ⊆ A := by
  obtain ⟨I0, s0, -⟩ := ha 0
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h2 _ s0)
  obtain ⟨J, sJ, aJ⟩ := ha a
  have bJ : b ∈ J := by
    obtain ⟨x, hx⟩ := hi _ _ s0 sJ
    simp only [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, h⟩
    · exact absurd h aJ
    · exact h
  obtain ⟨c, hc⟩ := card_eq_one.mp (by rw [card_erase_of_mem bJ, h2 _ sJ] : (J.erase b).card = 1)
  have eJ : J = {b, c} := by rw [← hc, insert_erase bJ]
  have hbc : b ≠ c := fun e => by
    have : c ∈ J.erase b := by rw [hc]; simp
    exact (mem_erase.mp this).1 e.symm
  subst eJ
  have hac : a ≠ c := fun e => aJ (by simp [e])
  obtain ⟨K, sK, bK⟩ := ha b
  have aK : a ∈ K := by
    obtain ⟨x, hx⟩ := hi _ _ s0 sK
    simp only [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, h⟩
    · exact h
    · exact absurd h bK
  have cK : c ∈ K := by
    obtain ⟨x, hx⟩ := hi _ _ sJ sK
    simp only [mem_inter, mem_insert, mem_singleton] at hx
    rcases hx with ⟨rfl | rfl, h⟩
    · exact absurd h bK
    · exact h
  have eK : K = {a, c} := (eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [h2 _ sK, card_pair hac])).symm
  subst eK
  have e1 : ({a, b, c} : Finset ℕ).erase a = {b, c} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have e2 : ({a, b, c} : Finset ℕ).erase b = {a, c} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have e3 : ({a, b, c} : Finset ℕ).erase c = {a, b} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  refine ⟨{a, b, c}, card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_, fun I sI => ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rwa [e1]
    · rwa [e2]
    · rwa [e3]
  · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp (h2 _ sI)
    obtain ⟨x, hx⟩ := hi _ _ s0 sI
    obtain ⟨y, hy⟩ := hi _ _ sJ sI
    obtain ⟨z, hz⟩ := hi _ _ sK sI
    simp only [mem_inter, mem_insert, mem_singleton] at hx hy hz
    intro w hw
    simp only [mem_insert, mem_singleton] at hw ⊢
    grind

/-- The limiting argument when the supported profiles on the first side pairwise meet. -/
lemma size_core (hG : Good U n G) (hH : Good U n H) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1)
    (dG : ∀ᶠ k in U, ∀ x, ((G k).degree x : ℝ) ≤ (1 - γ) * n k)
    (dH : ∀ᶠ k in U, ∀ x, ((H k).degree x : ℝ) ≤ (1 - γ) * n k)
    (he : ∀ᶠ k in U, (G k).edgeFinset.card + (H k).edgeFinset.card + 8 ≤ 3 * n k)
    (hno : ∀ᶠ k in U, ¬ Packs (G k) (H k))
    (hi : ∀ I J, Supp U n G I → Supp U n G J → (I ∩ J).Nonempty)
    (hne : ∀ I, Supp U n H I → I.Nonempty) : ∀ᶠ k in U, SizeExc (G k) (H k) := by
  have np : ∀ (φ ψ : ℕ → Finset ℕ) (Φ Ψ : Finset (Finset ℕ)), (∀ i, φ i ∈ Φ) → (∀ i, ψ i ∈ Ψ) →
      (∀ I ∈ Φ, Supp U n H I) → (∀ I ∈ Ψ, Supp U n G I) → (∀ i j, i ∈ ψ j → j ∉ φ i) → False := by
    intro φ ψ Φ Ψ a1 a2 a3 a4 a5
    obtain ⟨k, h2, h3⟩ :=
      ((packs_of_profiles hG hH h0 h1 dG dH φ ψ Φ Ψ a1 a2 a3 a4 a5).and hno).exists
    exact h3 h2
  -- sizes of the supported profiles
  have g2 : ∀ I, Supp U n G I → 2 ≤ I.card := by
    intro I hI
    by_contra hc
    have hpos : 0 < I.card := card_pos.mpr (by simpa using hi I I hI hI)
    obtain ⟨i, rfl⟩ := card_eq_one.mp (by omega : I.card = 1)
    obtain ⟨J, hJ, hiJ⟩ := hG.exists_supp_avoid h0 dG i
    obtain ⟨x, hx⟩ := hi _ _ hI hJ
    simp only [mem_inter, mem_singleton] at hx
    exact hiJ (hx.1 ▸ hx.2)
  have g1 : ∀ I, Supp U n H I → 1 ≤ I.card := fun I hI => card_pos.mpr (hne I hI)
  have g2' : ∀ I, Supp U n G I → I.card = 2 := by
    intro I hI
    by_contra hc
    obtain ⟨ρ, hρ, h3⟩ := hG.edges_ge_of_large g2 hI (by have := g2 I hI; omega)
    obtain ⟨k, h4, h5, h6⟩ := (h3.and ((hH.edges_ge g1 hρ).and he)).exists
    have h7 : (((G k).edgeFinset.card + (H k).edgeFinset.card + 8 : ℕ) : ℝ) ≤ (3 * n k : ℕ) :=
      Nat.cast_le.mpr h6
    push_cast at h4 h5 h7
    linarith
  have g1' : ∀ I, Supp U n H I → I.card = 1 := by
    intro I hI
    by_contra hc
    obtain ⟨ρ, hρ, h3⟩ := hH.edges_ge_of_large g1 hI (by have := g1 I hI; omega)
    obtain ⟨k, h4, h5, h6⟩ := (h3.and ((hG.edges_ge g2 hρ).and he)).exists
    have h7 : (((G k).edgeFinset.card + (H k).edgeFinset.card + 8 : ℕ) : ℝ) ≤ (3 * n k : ℕ) :=
      Nat.cast_le.mpr h6
    push_cast at h4 h5 h7
    linarith
  obtain ⟨A, cA, hA, hA'⟩ := triple_of_intersecting g2' hi (hG.exists_supp_avoid h0 dG)
  obtain ⟨I, hI, -⟩ := hH.exists_supp_avoid h0 dH 0
  obtain ⟨b1, rfl⟩ := card_eq_one.mp (g1' I hI)
  obtain ⟨J, hJ, hbJ⟩ := hH.exists_supp_avoid h0 dH b1
  obtain ⟨b2, rfl⟩ := card_eq_one.mp (g1' J hJ)
  have b12 : b1 ≠ b2 := by simpa using hbJ
  have hB' : ∀ I, Supp U n H I → I ⊆ {b1, b2} := by
    intro K hK
    obtain ⟨b3, rfl⟩ := card_eq_one.mp (g1' K hK)
    by_contra hc
    have hc' : b3 ≠ b1 ∧ b3 ≠ b2 := by simpa using hc
    obtain ⟨a1, a2, a3, h12, h13, h23, eA⟩ := card_eq_three.mp cA
    have m1 : a1 ∈ A := by simp [eA]
    have m2 : a2 ∈ A := by simp [eA]
    have m3 : a3 ∈ A := by simp [eA]
    refine np (fun i => if i = a2 then {b2} else if i = a3 then {b3} else {b1})
      (fun j => if j = b2 then A.erase a2 else if j = b3 then A.erase a3 else A.erase a1)
      {{b1}, {b2}, {b3}} {A.erase a1, A.erase a2, A.erase a3} ?_ ?_ ?_ ?_ ?_
    · intro i; split_ifs <;> simp
    · intro i; split_ifs <;> simp
    · intro I hI
      simp only [mem_insert, mem_singleton] at hI
      rcases hI with rfl | rfl | rfl <;> assumption
    · intro I hI
      simp only [mem_insert, mem_singleton] at hI
      rcases hI with rfl | rfl | rfl
      exacts [hA _ m1, hA _ m2, hA _ m3]
    · intro i j hij hji
      split_ifs at hij hji <;> simp only [mem_erase, mem_singleton] at hij hji <;> grind
  -- the clean vertices
  set B : Finset ℕ := {b1, b2} with hB
  have cB : B.card = 2 := card_pair b12
  have sB : ∀ b ∈ B, Supp U n H {b} := by
    intro b hb
    rw [hB] at hb; simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  have qA : ∀ a : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ (a ∈ A → ∀ᶠ k in U,
      ρ * n k ≤ (univ.filter fun x : Fin (n k) =>
      x ∉ vset (n k) A ∧ ∀ z, (G k).Adj x z ↔ z.val ∈ A.erase a).card +
        (busy (G k) (vset (n k) A)).card + A.card) := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨ρ, h2, h3⟩ := hG.clean (erase_subset a A) (hA a ha)
      exact ⟨ρ, h2, fun _ => h3⟩
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  have qB : ∀ b : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ (b ∈ B → ∀ᶠ k in U,
      ρ * n k ≤ (univ.filter fun x : Fin (n k) =>
      x ∉ vset (n k) B ∧ ∀ z, (H k).Adj x z ↔ z.val ∈ ({b} : Finset ℕ)).card +
        (busy (H k) (vset (n k) B)).card + B.card) := fun b => by
    by_cases hb : b ∈ B
    · obtain ⟨ρ, h2, h3⟩ := hH.clean (by simpa using hb : {b} ⊆ B) (sB b hb)
      exact ⟨ρ, h2, fun _ => h3⟩
    · exact ⟨1, one_pos, fun h => absurd h hb⟩
  choose r r0 hr using qA
  choose r' r0' hr' using qB
  have neA : A.Nonempty := card_pos.mp (by omega)
  have neB : B.Nonempty := card_pos.mp (by omega)
  set ρ := min (A.inf' neA r) (B.inf' neB r')
  have ρ0 : 0 < ρ := lt_min ((lt_inf'_iff _).mpr fun a _ => r0 a) ((lt_inf'_iff _).mpr fun a _ => r0' a)
  have hr2 : ∀ᶠ k in U, ∀ a ∈ A, ρ * n k ≤ (univ.filter fun x : Fin (n k) =>
      x ∉ vset (n k) A ∧ ∀ z, (G k).Adj x z ↔ z.val ∈ A.erase a).card +
        (busy (G k) (vset (n k) A)).card + A.card :=
    (eventually_all_finset _).mpr fun a ha => (hr a ha).mono fun k hk =>
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (inf'_le _ ha))
        (Nat.cast_nonneg _)).trans hk
  have hr2' : ∀ᶠ k in U, ∀ a ∈ B, ρ * n k ≤ (univ.filter fun x : Fin (n k) =>
      x ∉ vset (n k) B ∧ ∀ z, (H k).Adj x z ↔ z.val ∈ ({a} : Finset ℕ)).card +
        (busy (H k) (vset (n k) B)).card + B.card :=
    (eventually_all_finset _).mpr fun a ha => (hr' a ha).mono fun k hk =>
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (inf'_le _ ha))
        (Nat.cast_nonneg _)).trans hk
  have c1 := hG.cross_ge (C := A) (j := 2)
    (fun I hI => by rw [inter_eq_left.mpr (hA' I hI), g2' I hI]) (ε := ρ / 16) (by positivity)
  have c2 := hH.cross_ge (C := B) (j := 1)
    (fun I hI => by rw [inter_eq_left.mpr (hB' I hI), g1' I hI]) (ε := ρ / 16) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (7 / (ρ / 2))
  filter_upwards [hr2, hr2', c1, c2, he, hno, hG.big N, hG.big ((A ∪ B).sup id + 1)] with
    k hr hr' c1 c2 he hno hNk hbig
  have lt : ∀ i ∈ A ∪ B, i < n k := fun i hi =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hi)) hbig
  have e1 := card_busy_le (G k) (vset (n k) A)
  have e2 := card_busy_le (H k) (vset (n k) B)
  set s := (busy (G k) (vset (n k) A)).card + (busy (H k) (vset (n k) B)).card with hs
  have hs' : (s : ℝ) ≤ ρ / 4 * n k := by
    have h3 : s + 2 * cross (G k) (vset (n k) A) + 2 * cross (H k) (vset (n k) B) ≤
      6 * n k := by omega
    have h4 := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast at h4 c1 c2
    linarith
  have h7 : 7 ≤ ρ / 2 * n k := by
    have h8 : 7 / (ρ / 2) ≤ (n k : ℝ) := hN.trans (by exact_mod_cast hNk)
    rw [div_le_iff₀ (by positivity)] at h8; linarith
  refine size_end rfl (A := vset (n k) A) (B := vset (n k) B) (m := s + 4) (s := s)
    ((card_vset fun i hi => lt i (mem_union_left _ hi)).trans cA)
    ((card_vset fun i hi => lt i (mem_union_right _ hi)).trans cB) le_rfl ?_ ?_ (by omega)
    (by omega) (by rw [Fintype.card_fin]; exact he) hno
  · intro a ha
    have h3 := hr a.val (mem_vset.mp ha)
    have h4 : (univ.filter fun x : Fin (n k) => x ∉ vset (n k) A ∧
        ∀ z, (G k).Adj x z ↔ z.val ∈ A.erase a.val) ⊆
        univ.filter (CleanG (G k) (vset (n k) A) a) := by
      intro x hx
      obtain ⟨-, h5, h6⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, h5, fun z => ?_⟩
      rw [h6, mem_erase, mem_vset, and_comm, Ne, Ne, Fin.ext_iff]
    have h5 := (Nat.cast_le (α := ℝ)).mpr (card_le_card h4)
    have h6 : ((busy (G k) (vset (n k) A)).card : ℝ) ≤ s := by
      exact_mod_cast (by omega : (busy (G k) (vset (n k) A)).card ≤ s)
    have : ((s + 4 : ℕ) : ℝ) ≤ (univ.filter (CleanG (G k) (vset (n k) A) a)).card := by
      rw [cA] at h3
      push_cast at h3 ⊢
      linarith
    exact_mod_cast this
  · intro a ha
    have h3 := hr' a.val (mem_vset.mp ha)
    have h4 : (univ.filter fun x : Fin (n k) => x ∉ vset (n k) B ∧
        ∀ z, (H k).Adj x z ↔ z.val ∈ ({a.val} : Finset ℕ)) ⊆
        univ.filter (CleanH (H k) (vset (n k) B) a) := by
      intro x hx
      obtain ⟨-, h5, h6⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, h5, fun z => ?_⟩
      rw [h6, mem_singleton, Fin.ext_iff]
    have h5 := (Nat.cast_le (α := ℝ)).mpr (card_le_card h4)
    have h6 : ((busy (H k) (vset (n k) B)).card : ℝ) ≤ s := by
      exact_mod_cast (by omega : (busy (H k) (vset (n k) B)).card ≤ s)
    have : ((s + 4 : ℕ) : ℝ) ≤ (univ.filter (CleanH (H k) (vset (n k) B) a)).card := by
      rw [cB] at h3
      push_cast at h3 ⊢
      linarith
    exact_mod_cast this

/-- Along a sequence of pairs that do not pack, one side has pairwise meeting supported profiles
and the other has no supported empty profile. -/
lemma profiles_dichotomy (hG : Good U n G) (hH : Good U n H) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1)
    (dG : ∀ᶠ k in U, ∀ x, ((G k).degree x : ℝ) ≤ (1 - γ) * n k)
    (dH : ∀ᶠ k in U, ∀ x, ((H k).degree x : ℝ) ≤ (1 - γ) * n k)
    (hno : ∀ᶠ k in U, ¬ Packs (G k) (H k)) :
    (∀ I, Supp U n G I → I.Nonempty) ∧ (∀ I, Supp U n H I → I.Nonempty) ∧
      ((∀ I J, Supp U n G I → Supp U n G J → (I ∩ J).Nonempty) ∨
        ∀ I J, Supp U n H I → Supp U n H J → (I ∩ J).Nonempty) := by
  have np : ∀ (φ ψ : ℕ → Finset ℕ) (Φ Ψ : Finset (Finset ℕ)), (∀ i, φ i ∈ Φ) → (∀ i, ψ i ∈ Ψ) →
      (∀ I ∈ Φ, Supp U n H I) → (∀ I ∈ Ψ, Supp U n G I) → (∀ i j, i ∈ ψ j → j ∉ φ i) → False := by
    intro φ ψ Φ Ψ a1 a2 a3 a4 a5
    obtain ⟨k, h2, h3⟩ :=
      ((packs_of_profiles hG hH h0 h1 dG dH φ ψ Φ Ψ a1 a2 a3 a4 a5).and hno).exists
    exact h3 h2
  obtain ⟨I, hI, -⟩ := hG.exists_supp_avoid h0 dG 0
  obtain ⟨J, hJ, -⟩ := hH.exists_supp_avoid h0 dH 0
  refine ⟨fun K hK => ?_, fun K hK => ?_, ?_⟩
  · by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc; subst hc
    exact np (fun _ => J) (fun _ => ∅) {J} {∅} (by simp) (by simp) (by simpa using hJ)
      (by simpa using hK) (by simp)
  · by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc; subst hc
    exact np (fun _ => ∅) (fun _ => I) {∅} {I} (by simp) (by simp) (by simpa using hK)
      (by simpa using hI) (by simp)
  · by_contra hc
    push Not at hc
    obtain ⟨⟨P1, P2, s1, s2, d1⟩, Q1, Q2, s3, s4, d2⟩ := hc
    have d1' : ∀ x, x ∈ P1 → x ∉ P2 := fun x h h' => by
      have := mem_inter.mpr ⟨h, h'⟩; rw [d1] at this; simp at this
    have d2' : ∀ x, x ∈ Q1 → x ∉ Q2 := fun x h h' => by
      have := mem_inter.mpr ⟨h, h'⟩; rw [d2] at this; simp at this
    refine np (fun i => if i ∈ P1 then Q1 else Q2) (fun j => if j ∈ Q1 then P2 else P1)
      {Q1, Q2} {P1, P2} ?_ ?_ ?_ ?_ ?_
    · intro i; split_ifs <;> simp
    · intro i; split_ifs <;> simp
    · intro I hI
      simp only [mem_insert, mem_singleton] at hI
      rcases hI with rfl | rfl <;> assumption
    · intro I hI
      simp only [mem_insert, mem_singleton] at hI
      rcases hI with rfl | rfl <;> assumption
    · intro i j hij hji
      split_ifs at hij hji <;> grind

lemma IsHub.of_iso {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β} (e : G ≃g G')
    {C : Finset α} {c j : ℕ} (h : IsHub G C c j) : IsHub G' (C.map e.toEquiv.toEmbedding) c j := by
  have hm : ∀ x, x ∈ C.map e.toEquiv.toEmbedding ↔ e.symm x ∈ C := fun x => by
    rw [mem_map_equiv]; rfl
  have ha : ∀ x y, G'.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := fun x y =>
    (e.symm.map_adj_iff).symm
  refine ⟨by rw [card_map]; exact h.card, fun x hx y hy => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [ha]; exact h.indep _ ((hm x).mp hx) _ ((hm y).mp hy)
  · rw [← h.reg (e.symm x) (fun h' => hx ((hm x).mpr h')), filter_map, card_map]
    congr 1
    refine filter_congr fun a _ => ?_
    simp only [Function.comp]
    rw [ha]
    have : e.symm (e.toEquiv.toEmbedding a) = a := e.toEquiv.symm_apply_apply a
    rw [this]
  · rw [ha]; exact h.out _ (fun h' => hx ((hm x).mpr h')) _ (fun h' => hy ((hm y).mpr h'))

lemma SizeExc.of_iso {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    {G : SimpleGraph α} {H : SimpleGraph β} {G' : SimpleGraph α'} {H' : SimpleGraph β'}
    (e : G ≃g G') (e' : H ≃g H') (h : SizeExc G H) : SizeExc G' H' := by
  obtain ⟨A, B, hA, hB, hd⟩ := h
  refine ⟨_, _, hA.of_iso e, hB.of_iso e', fun a ha b hb => ?_⟩
  obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
  have := hd a' ha' b' hb'
  rw [Fintype.card_congr e.toEquiv, ← e.degree_eq a', ← e'.degree_eq b'] at this
  convert this using 2

/-- The size theorem on the vertex set `Fin n`. -/
lemma size_fin {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    ∃ N, ∀ n, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      ¬ ((∀ x, (G.degree x : ℝ) ≤ (1 - γ) * n) ∧ (∀ x, (H.degree x : ℝ) ≤ (1 - γ) * n) ∧
        G.edgeFinset.card + H.edgeFinset.card + 8 ≤ 3 * n ∧ ¬ Packs G H ∧
        ¬ SizeExc G H ∧ ¬ SizeExc H G) := by
  refine eventually_not_of_seq (fun n G H => _) ?_ ?_
  · rintro n G G' H H' ⟨e⟩ ⟨e'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨fun x => ?_, fun x => ?_, ?_, fun h => a4 (h.of_iso e e'),
      fun h => a5 (h.of_iso e.symm e'.symm), fun h => a6 (h.of_iso e'.symm e.symm)⟩
    · have := a1 (e.symm x)
      rwa [e.symm.degree_eq x] at this
    · have := a2 (e'.symm x)
      rwa [e'.symm.degree_eq x] at this
    · rwa [← e.card_edgeFinset_eq, ← e'.card_edgeFinset_eq]
  · intro U n G H hbig aG aH hp
    have he : ∀ k, (G k).edgeFinset.card + (H k).edgeFinset.card + 8 ≤ 3 * n k :=
      fun k => (hp k).2.2.1
    have hG : Good U n G := ⟨hbig, aG, Eventually.of_forall fun k => by
      rw [(G k).sum_degrees_eq_twice_card_edges]; have := he k; omega⟩
    have hH : Good U n H := ⟨hbig, aH, Eventually.of_forall fun k => by
      rw [(H k).sum_degrees_eq_twice_card_edges]; have := he k; omega⟩
    have dG := Eventually.of_forall (f := (U : Filter ℕ)) fun k => (hp k).1
    have dH := Eventually.of_forall (f := (U : Filter ℕ)) fun k => (hp k).2.1
    have hno := Eventually.of_forall (f := (U : Filter ℕ)) fun k => (hp k).2.2.2.1
    obtain ⟨n1, n2, h | h⟩ := profiles_dichotomy hG hH h0 h1 dG dH hno
    · obtain ⟨k, hk⟩ := (size_core hG hH h0 h1 dG dH (Eventually.of_forall he) hno h n2).exists
      exact (hp k).2.2.2.2.1 hk
    · obtain ⟨k, hk⟩ := (size_core hH hG h0 h1 dH dG
        (Eventually.of_forall fun k => by have := he k; omega)
        (hno.mono fun k hk h => hk h.symm) h n1).exists
      exact (hp k).2.2.2.2.2 hk

end

end ZakGraphPacking
