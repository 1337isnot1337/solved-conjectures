import Conjectures.GeneralPositionNordhausGaddum.TutteBerge
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Graphs with bounded degree and matching number

The edge bound of Abbott, Hanson and Sauer for even maximum degree, with the structure near the
maximum, derived from the Tutte–Berge barrier of the shared package.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical
open GeneralPositionNordhausGaddum (comps oddComps compOf comps_closed comps_subset comps_disjoint
  sum_card_comps IsMatchingOn covered mem_covered exists_barrier mem_comps compOf_mem_comps
  self_mem_compOf)

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbours of `v`. -/
def nb (L : SimpleGraph V) (v : V) : Finset V := univ.filter (L.Adj v)

@[simp] lemma mem_nb {L : SimpleGraph V} {v w : V} : w ∈ nb L v ↔ L.Adj v w := by simp [nb]

/-- The edges of `L` as two-element sets. -/
def prs (L : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun P => ∃ x y, L.Adj x y ∧ P = {x, y}

lemma mem_prs {L : SimpleGraph V} {P : Finset V} : P ∈ prs L ↔ ∃ x y, L.Adj x y ∧ P = {x, y} := by
  simp [prs]

lemma pair_mem_prs {L : SimpleGraph V} {x y : V} : ({x, y} : Finset V) ∈ prs L ↔ L.Adj x y := by
  rw [mem_prs]
  constructor
  · rintro ⟨a, b, h, he⟩
    have hx : x ∈ ({a, b} : Finset V) := he ▸ (by simp)
    have hy : y ∈ ({a, b} : Finset V) := he ▸ (by simp)
    have ha : a ∈ ({x, y} : Finset V) := he ▸ (by simp)
    have hb : b ∈ ({x, y} : Finset V) := he ▸ (by simp)
    have hab := h.ne
    simp only [mem_insert, mem_singleton] at hx hy ha hb
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp_all
    · exact h
    · exact h.symm
    · simp_all
  · exact fun h => ⟨x, y, h, rfl⟩

lemma prs_card_two {L : SimpleGraph V} {P : Finset V} (h : P ∈ prs L) : P.card = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp h; exact card_pair hxy.ne

lemma handshake (L : SimpleGraph V) : ∑ v, (nb L v).card = 2 * (prs L).card := by
  have h1 : ∀ v, (nb L v).card = ((prs L).filter (v ∈ ·)).card := by
    intro v
    apply card_bij (fun w _ => ({v, w} : Finset V))
    · intro w hw; simpa [pair_mem_prs] using hw
    · intro a ha b hb hab
      have : a ∈ ({v, b} : Finset V) := hab ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      exact this.resolve_left (by rintro rfl; simp at ha)
    · intro P hP
      obtain ⟨hP, hv⟩ := mem_filter.mp hP
      obtain ⟨x, y, h, rfl⟩ := mem_prs.mp hP
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨y, by simpa using h, rfl⟩
      · exact ⟨x, by simpa using h.symm, pair_comm _ _⟩
  simp_rw [h1]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V)) (t := prs L)
    (fun v P => v ∈ P)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, sum_congr rfl (fun P hP => ?_), sum_const, smul_eq_mul, mul_comm]
  rw [filter_mem_eq_inter, univ_inter]; exact prs_card_two hP

/-- `j` disjoint edges. -/
def HasMatching (L : SimpleGraph V) (j : ℕ) : Prop :=
  ∃ f g : Fin j → V, (∀ i, L.Adj (f i) (g i)) ∧
    ∀ i i', i ≠ i' → Disjoint ({f i, g i} : Finset V) {f i', g i'}

lemma HasMatching.mono {L : SimpleGraph V} {i j : ℕ} (h : HasMatching L j) (hij : i ≤ j) :
    HasMatching L i := by
  obtain ⟨f, g, h1, h2⟩ := h
  exact ⟨f ∘ Fin.castLE hij, g ∘ Fin.castLE hij, fun _ => h1 _, fun a b hab =>
    h2 _ _ (fun e => hab (Fin.castLE_injective hij e))⟩

lemma hasMatching_of_on {L N : SimpleGraph V} (hN : ∀ a b, N.Adj a b → L.Adj a b)
    (hu : ∀ a b c, N.Adj a b → N.Adj a c → b = c) (j : ℕ) (T : Finset V)
    (hT : ∀ v ∈ T, ∃ w ∈ T, N.Adj v w) (hc : 2 * j ≤ T.card) :
    ∃ f g : Fin j → V, (∀ i, L.Adj (f i) (g i)) ∧ (∀ i, f i ∈ T ∧ g i ∈ T) ∧
      ∀ i i', i ≠ i' → Disjoint ({f i, g i} : Finset V) {f i', g i'} := by
  induction j generalizing T with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    obtain ⟨v, hv⟩ : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨w, hw, hvw⟩ := hT v hv
    obtain ⟨f, g, h1, h2, h3⟩ := ih ((T.erase v).erase w) (by
      intro a ha
      simp only [mem_erase] at ha
      obtain ⟨b, hb, hab⟩ := hT a ha.2.2
      refine ⟨b, ?_, hab⟩
      simp only [mem_erase]
      refine ⟨fun h => ha.2.1 ?_, fun h => ha.1 ?_, hb⟩
      · subst h; exact hu _ _ _ hab.symm hvw.symm
      · subst h; exact hu _ _ _ hab.symm hvw) (by
      have := pred_card_le_card_erase (s := T) (a := v)
      have := pred_card_le_card_erase (s := T.erase v) (a := w)
      omega)
    have hd : ∀ i, Disjoint ({v, w} : Finset V) {f i, g i} := by
      intro i
      obtain ⟨ha, hb⟩ := h2 i
      simp only [mem_erase] at ha hb
      rw [disjoint_left]; intro z; simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl) (h | h)
      exacts [ha.2.1 h.symm, hb.2.1 h.symm, ha.1 h.symm, hb.1 h.symm]
    refine ⟨Fin.cons v f, Fin.cons w g, fun i => ?_, fun i => ?_, fun i i' => ?_⟩
    · refine Fin.cases (hN _ _ hvw) (fun i => ?_) i; simpa using h1 i
    · refine Fin.cases ⟨hv, hw⟩ (fun i => ?_) i
      have := h2 i; simp only [mem_erase] at this
      exact ⟨this.1.2.2, this.2.2.2⟩
    · refine Fin.cases (fun h => ?_) (fun i => ?_) i
      · revert h; refine Fin.cases (fun h => absurd rfl h) (fun i' _ => ?_) i'
        simpa using hd i'
      · refine Fin.cases (fun _ => ?_) (fun i' h => ?_) i'
        · simpa using (hd i).symm
        · simpa using h3 i i' (fun e => h (by rw [e]))

/-- The neighbours of `v` inside `C`. -/
def nbIn (L : SimpleGraph V) (C : Finset V) (v : V) : Finset V := C.filter (L.Adj v)

lemma nbIn_subset_nb {L : SimpleGraph V} {C : Finset V} {v : V} : nbIn L C v ⊆ nb L v :=
  fun w hw => by simpa using (mem_filter.mp hw).2

/-- The contribution allowed for a component with `n` vertices. -/
def wt (l n : ℕ) : ℕ := 4 * l * (n / 2) + if n % 2 = 1 ∧ 2 * l + 1 ≤ n then 2 * l else 0

lemma comp_bound {L : SimpleGraph V} {l : ℕ} (hΔ : ∀ v, (nb L v).card ≤ 2 * l) (C : Finset V) :
    ∑ v ∈ C, (nbIn L C v).card ≤ wt l C.card := by
  have h1 : ∀ v ∈ C, (nbIn L C v).card ≤ 2 * l := fun v _ => (card_le_card nbIn_subset_nb).trans (hΔ v)
  have h2 : ∀ v ∈ C, (nbIn L C v).card ≤ C.card - 1 := fun v hv => by
    rw [← card_erase_of_mem hv]
    refine card_le_card fun w hw => mem_erase.mpr ⟨?_, (mem_filter.mp hw).1⟩
    exact ((mem_filter.mp hw).2).ne'
  have s1 := sum_le_card_nsmul C _ _ h1
  have s2 := sum_le_card_nsmul C _ _ h2
  rw [smul_eq_mul] at s1 s2
  unfold wt
  obtain ⟨i, hi | hi⟩ : ∃ i, C.card = 2 * i ∨ C.card = 2 * i + 1 := ⟨C.card / 2, by omega⟩
  · rw [hi] at s1 ⊢
    have : 2 * i / 2 = i := by omega
    rw [this]; nlinarith [Nat.zero_le (if 2 * i % 2 = 1 ∧ 2 * l + 1 ≤ 2 * i then 2 * l else 0)]
  · rw [hi] at s1 s2 ⊢
    have h3 : (2 * i + 1) / 2 = i := by omega
    rw [h3]
    by_cases hl : l ≤ i
    · rw [ite_eq_left ⟨by omega, by omega⟩]; nlinarith
    · refine le_trans s2 (le_trans ?_ (Nat.le_add_right _ _))
      have : 2 * i + 1 ≤ 2 * l := by omega
      simp only [Nat.add_sub_cancel]; nlinarith

/-- The data extracted from the Tutte–Berge barrier. -/
lemma barrier_data {L : SimpleGraph V} {j : ℕ} (hν : ¬ HasMatching L (j + 1))
    (hV : 2 * (j + 1) ≤ Fintype.card V) :
    ∃ A : Finset V, A.card + ∑ C ∈ comps L (univ \ A), C.card / 2 ≤ j := by
  obtain ⟨A, -, hA⟩ := exists_barrier (J := L) univ (j + 1) (by simpa using hV) (by
    intro M hM
    by_contra hcon; push Not at hcon
    refine hν ?_
    obtain ⟨f, g, h1, _, h3⟩ := hasMatching_of_on hM.1 hM.3 (j + 1) (covered M univ) (by
      intro v hv
      obtain ⟨-, w, h⟩ := mem_covered.mp hv
      exact ⟨w, mem_covered.mpr ⟨mem_univ _, v, h.symm⟩, h⟩) hcon
    exact ⟨f, g, h1, h3⟩)
  refine ⟨A, ?_⟩
  have h1 := sum_card_comps (J := L) (univ \ A)
  have h2 : (univ \ A).card + A.card = (univ : Finset V).card := by
    rw [card_sdiff_of_subset (subset_univ A)]; have := card_le_card (subset_univ A); omega
  have h3 : (oddComps L (univ \ A)).card = ∑ C ∈ comps L (univ \ A), C.card % 2 := by
    rw [oddComps, card_filter]
    refine sum_congr rfl fun C _ => ?_
    split_ifs with h
    · exact (Nat.odd_iff.mp h).symm
    · rw [Nat.odd_iff] at h; omega
  have h4 : ∑ C ∈ comps L (univ \ A), C.card =
      2 * ∑ C ∈ comps L (univ \ A), C.card / 2 + ∑ C ∈ comps L (univ \ A), C.card % 2 := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun C _ => (Nat.div_add_mod _ _).symm
  omega

/-- The sum of degrees, split by a barrier. -/
lemma degree_split (L : SimpleGraph V) (A : Finset V) :
    ∑ v, (nb L v).card ≤ 2 * ∑ v ∈ A, (nb L v).card +
      ∑ C ∈ comps L (univ \ A), ∑ v ∈ C, (nbIn L C v).card := by
  have h1 : ∑ v, (nb L v).card = ∑ v ∈ A, (nb L v).card + ∑ v ∈ univ \ A, (nb L v).card := by
    rw [add_comm, sum_sdiff (subset_univ A)]
  have h2 : ∀ v ∈ univ \ A, (nb L v).card = (nbIn L A v).card + (nbIn L (univ \ A) v).card := by
    intro v _
    rw [← card_union_of_disjoint]
    · congr 1; ext w; simp only [mem_nb, nbIn, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    · rw [disjoint_left]; intro w hw hw'
      exact (mem_sdiff.mp (mem_filter.mp hw').1).2 (mem_filter.mp hw).1
  have h3 : ∑ v ∈ univ \ A, (nbIn L A v).card ≤ ∑ v ∈ A, (nb L v).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ \ A) (t := A) L.Adj
    simp only [bipartiteAbove, bipartiteBelow] at this
    simp only [nbIn]; rw [this]
    refine sum_le_sum fun v _ => card_le_card fun w hw => ?_
    simpa using (mem_filter.mp hw).2.symm
  have h4 : ∑ v ∈ univ \ A, (nbIn L (univ \ A) v).card =
      ∑ C ∈ comps L (univ \ A), ∑ v ∈ C, (nbIn L C v).card := by
    have hU : univ \ A = (comps L (univ \ A)).biUnion (fun C => C) := by
      ext v; simp only [mem_biUnion]
      exact ⟨fun h => ⟨_, compOf_mem_comps h, self_mem_compOf h⟩,
        fun ⟨C, hC, hv⟩ => comps_subset hC hv⟩
    rw [sum_congr hU (fun _ _ => rfl),
      sum_biUnion (fun C hC C' hC' hne => comps_disjoint hC hC' hne)]
    refine sum_congr rfl fun C hC => sum_congr rfl fun v hv => ?_
    congr 1; ext w
    simp only [nbIn, mem_filter]
    exact ⟨fun ⟨a, b⟩ => ⟨comps_closed hC hv a b, b⟩, fun ⟨a, b⟩ => ⟨comps_subset hC a, b⟩⟩
  rw [h1, sum_congr rfl h2, sum_add_distrib, h4]; omega

/-- The odd components with at least `2l + 1` vertices. -/
def bigs (L : SimpleGraph V) (l : ℕ) (A : Finset V) : Finset (Finset V) :=
  (comps L (univ \ A)).filter fun C => C.card % 2 = 1 ∧ 2 * l + 1 ≤ C.card

lemma sum_wt (L : SimpleGraph V) (l : ℕ) (A : Finset V) :
    ∑ C ∈ comps L (univ \ A), wt l C.card =
      4 * l * ∑ C ∈ comps L (univ \ A), C.card / 2 + (bigs L l A).card * (2 * l) := by
  simp only [wt, sum_add_distrib, ← mul_sum]
  rw [bigs, ← sum_filter, sum_const, smul_eq_mul]

lemma bigs_le (L : SimpleGraph V) (l : ℕ) (A : Finset V) :
    (bigs L l A).card * l ≤ ∑ C ∈ comps L (univ \ A), C.card / 2 := by
  rw [← smul_eq_mul]
  refine (card_nsmul_le_sum (bigs L l A) (fun C => C.card / 2) l fun C hC => ?_).trans
    (sum_le_sum_of_subset (filter_subset _ _))
  have := (mem_filter.mp hC).2
  omega

lemma degree_le {L : SimpleGraph V} {l : ℕ} (hΔ : ∀ v, (nb L v).card ≤ 2 * l) (A : Finset V) :
    2 * (prs L).card ≤ 4 * l * (A.card + ∑ C ∈ comps L (univ \ A), C.card / 2) +
      (bigs L l A).card * (2 * l) := by
  have h1 := degree_split L A
  rw [handshake] at h1
  have h2 := sum_le_card_nsmul A _ _ (fun v _ => hΔ v)
  have h3 := sum_le_sum (fun C (_ : C ∈ comps L (univ \ A)) => comp_bound hΔ C)
  rw [sum_wt] at h3
  rw [smul_eq_mul] at h2
  nlinarith

/-- **Graph bound, part 1.** -/
theorem edge_bound {L : SimpleGraph V} {l j : ℕ} (hl : 1 ≤ l) (hΔ : ∀ v, (nb L v).card ≤ 2 * l)
    (hj : j ≤ 2 * l) (hν : ¬ HasMatching L (j + 1)) (hV : 2 * (j + 1) ≤ Fintype.card V) :
    (prs L).card ≤ 2 * l * j + 2 * l := by
  obtain ⟨A, hA⟩ := barrier_data hν hV
  have h1 := degree_le hΔ A
  have h2 := bigs_le L l A
  have h3 : (bigs L l A).card ≤ 2 := by
    by_contra h; push Not at h
    have : 3 * l ≤ (bigs L l A).card * l := Nat.mul_le_mul_right _ h
    omega
  have h4 := Nat.mul_le_mul_right (2 * l) h3
  have h5 := Nat.mul_le_mul_left (4 * l) hA
  nlinarith

/-- Two vertices of degree `d` with disjoint closed neighbourhoods. -/
def TwoStars (L : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ x y, (nb L x).card = d ∧ (nb L y).card = d ∧
    Disjoint (insert x (nb L x)) (insert y (nb L y))

lemma eq_of_mem_comps {L : SimpleGraph V} {A C C' : Finset V} (hC : C ∈ comps L (univ \ A))
    (hC' : C' ∈ comps L (univ \ A)) {v : V} (h : v ∈ C) (h' : v ∈ C') : C = C' := by
  by_contra hne
  exact disjoint_left.mp (comps_disjoint hC hC' hne) h h'

/-- **Graph bound, parts 2 and 3.** -/
theorem edge_structure {L : SimpleGraph V} {l : ℕ} (hl : 1 ≤ l)
    (hΔ : ∀ v, (nb L v).card ≤ 2 * l) (hν : ¬ HasMatching L (2 * l + 1))
    (hV : 2 * (2 * l + 1) ≤ Fintype.card V) (he : 2 * l * (2 * l) + l ≤ (prs L).card) :
    (∃ S₁ S₂ : Finset V, Disjoint S₁ S₂ ∧ S₁.card = 2 * l + 1 ∧ S₂.card = 2 * l + 1 ∧
      ∀ x y, L.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) ∨
    ((prs L).card = 2 * l * (2 * l) + l ∧ (TwoStars L (2 * l) ∨
      ∃ S : Finset V, S.card = 4 * l + 1 ∧ (∀ v ∈ S, (nb L v).card = 2 * l) ∧
        ∀ x y, L.Adj x y → x ∈ S)) := by
  obtain ⟨A, hA⟩ := barrier_data hν hV
  have h1 := degree_le hΔ A
  have h2 := bigs_le L l A
  have h5 := Nat.mul_le_mul_left (4 * l) hA
  have hb0 : (bigs L l A).card ≠ 0 := by
    intro h; rw [h] at h1; nlinarith
  have h3 : (bigs L l A).card ≤ 2 := by
    by_contra h; push Not at h
    have : 3 * l ≤ (bigs L l A).card * l := Nat.mul_le_mul_right _ h
    omega
  have hbsub : bigs L l A ⊆ comps L (univ \ A) := filter_subset _ _
  rcases (show (bigs L l A).card = 2 ∨ (bigs L l A).card = 1 by omega) with hb | hb
  · left
    obtain ⟨S₁, S₂, hne, hS⟩ := card_eq_two.mp hb
    have m1 : S₁ ∈ bigs L l A := by rw [hS]; simp
    have m2 : S₂ ∈ bigs L l A := by rw [hS]; simp
    have c1 := (mem_filter.mp m1).2
    have c2 := (mem_filter.mp m2).2
    have h6 : ∑ C ∈ bigs L l A, C.card / 2 = S₁.card / 2 + S₂.card / 2 := by
      rw [hS, sum_pair hne]
    have h7 := sum_sdiff (f := fun C : Finset V => C.card / 2) hbsub
    have hA0 : A = ∅ := card_eq_zero.mp (by omega)
    have h8 : ∑ C ∈ comps L (univ \ A) \ bigs L l A, C.card / 2 = 0 := by omega
    refine ⟨S₁, S₂, comps_disjoint (hbsub m1) (hbsub m2) hne, by omega, by omega, ?_⟩
    intro x y hxy
    have hx : x ∈ univ \ A := by simp [hA0]
    have hy : y ∈ univ \ A := by simp [hA0]
    set C := compOf L (univ \ A) x
    have hC : C ∈ comps L (univ \ A) := compOf_mem_comps hx
    have hxC : x ∈ C := self_mem_compOf hx
    have hyC : y ∈ C := comps_closed hC hxC hy hxy
    by_cases hCb : C ∈ bigs L l A
    · rw [hS] at hCb; simp only [mem_insert, mem_singleton] at hCb
      rcases hCb with h | h
      · left; rw [← h]; exact ⟨hxC, hyC⟩
      · right; rw [← h]; exact ⟨hxC, hyC⟩
    · exfalso
      have := (sum_eq_zero_iff.mp h8) C (mem_sdiff.mpr ⟨hC, hCb⟩)
      have : 1 < C.card := one_lt_card.mpr ⟨x, hxC, y, hyC, hxy.ne⟩
      omega
  · right
    rw [hb] at h1
    have s1 := degree_split L A
    rw [handshake] at s1
    have s2 := sum_le_sum (fun v (_ : v ∈ A) => hΔ v)
    have s3 := sum_le_sum (fun C (_ : C ∈ comps L (univ \ A)) => comp_bound hΔ C)
    have s4 := sum_wt L l A
    rw [hb] at s4
    have s5 : ∑ _v ∈ A, 2 * l = A.card * (2 * l) := by rw [sum_const, smul_eq_mul]
    have s6 : 4 * l * (A.card + ∑ C ∈ comps L (univ \ A), C.card / 2) =
      2 * (A.card * (2 * l)) + 4 * l * ∑ C ∈ comps L (univ \ A), C.card / 2 := by ring
    have s7 : 4 * l * (2 * l) = 2 * (2 * l * (2 * l)) := by ring
    have e1 : ∑ v ∈ A, (nb L v).card = ∑ _v ∈ A, 2 * l := by omega
    have e2 : ∑ C ∈ comps L (univ \ A), ∑ v ∈ C, (nbIn L C v).card =
        ∑ C ∈ comps L (univ \ A), wt l C.card := by omega
    have e3 : A.card + ∑ C ∈ comps L (univ \ A), C.card / 2 = 2 * l := by
      have : 4 * l * (2 * l) = 4 * l * (A.card + ∑ C ∈ comps L (univ \ A), C.card / 2) := by omega
      exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
    have e4 : (prs L).card = 2 * l * (2 * l) + l := by omega
    have e1' := (sum_eq_sum_iff_of_le (fun v (_ : v ∈ A) => hΔ v)).mp e1
    have e2' := (sum_eq_sum_iff_of_le (fun C (_ : C ∈ comps L (univ \ A)) => comp_bound hΔ C)).mp e2
    refine ⟨e4, ?_⟩
    obtain ⟨S, hS⟩ := card_eq_one.mp hb
    have mS : S ∈ bigs L l A := by rw [hS]; simp
    have cS := (mem_filter.mp mS).2
    have hSC := hbsub mS
    -- a component with full internal degree sum has full degrees
    have full : ∀ C ∈ comps L (univ \ A), wt l C.card = C.card * (2 * l) →
        ∀ v ∈ C, nbIn L C v = nb L v ∧ (nb L v).card = 2 * l := by
      intro C hC hw v hv
      have h := e2' C hC
      rw [hw, ← smul_eq_mul, ← sum_const] at h
      have h' := (sum_eq_sum_iff_of_le (fun v (_ : v ∈ C) =>
        (card_le_card (nbIn_subset_nb (L := L) (C := C) (v := v))).trans (hΔ v))).mp h v hv
      have := hΔ v
      have h9 := eq_of_subset_of_card_le (nbIn_subset_nb (L := L) (C := C) (v := v)) (by omega)
      exact ⟨h9, by rw [← h9]; exact h'⟩
    have wtS : wt l S.card = S.card * (2 * l) := by
      unfold wt; rw [ite_eq_left ⟨cS.1, cS.2⟩]
      obtain ⟨i, hi⟩ : ∃ i, S.card = 2 * i + 1 := ⟨S.card / 2, by omega⟩
      rw [hi, show (2 * i + 1) / 2 = i by omega]; ring
    have fS := full S hSC wtS
    obtain ⟨s, hs⟩ : S.Nonempty := card_pos.mp (by omega)
    have hsS : insert s (nb L s) ⊆ S := insert_subset hs (by
      rw [← (fS s hs).1]; exact filter_subset _ _)
    -- another full vertex gives two stars
    have other : ∀ x, (nb L x).card = 2 * l → x ∉ S → TwoStars L (2 * l) := by
      intro x hx hxS
      refine ⟨s, x, (fS s hs).2, hx, disjoint_of_subset_left hsS ?_⟩
      rw [disjoint_left]; intro z hz hz'
      rcases mem_insert.mp hz' with rfl | h
      · exact hxS hz
      · have : x ∈ nbIn L S z := by rw [(fS z hz).1]; simpa using (mem_nb.mp h).symm
        exact hxS (mem_filter.mp this).1
    by_cases hA0 : A = ∅
    swap
    · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hA0
      left; exact other a (e1' a ha) fun h => (mem_sdiff.mp (comps_subset hSC h)).2 ha
    by_cases hC' : ∃ C ∈ comps L (univ \ A), C ≠ S ∧ C.card / 2 ≠ 0
    · left
      obtain ⟨C, hC, hne, hc0⟩ := hC'
      have hnb : C ∉ bigs L l A := by rw [hS]; simpa using hne
      have hsmall : ¬ (C.card % 2 = 1 ∧ 2 * l + 1 ≤ C.card) := fun h =>
        hnb (mem_filter.mpr ⟨hC, h⟩)
      have hCe := e2' C hC
      obtain ⟨i, hi | hi⟩ : ∃ i, C.card = 2 * i ∨ C.card = 2 * i + 1 := ⟨C.card / 2, by omega⟩
      · obtain ⟨v, hv⟩ : C.Nonempty := card_pos.mp (by omega)
        have := full C hC (by
          unfold wt; rw [ite_eq_right hsmall, hi, show 2 * i / 2 = i by omega]; ring) v hv
        exact other v this.2 fun h => hne (eq_of_mem_comps hC hSC hv h)
      · exfalso
        have h2' : ∑ v ∈ C, (nbIn L C v).card ≤ C.card * (C.card - 1) := by
          rw [← smul_eq_mul]
          refine sum_le_card_nsmul C _ _ fun v hv => ?_
          rw [← card_erase_of_mem hv]
          exact card_le_card fun w hw => mem_erase.mpr
            ⟨((mem_filter.mp hw).2).ne', (mem_filter.mp hw).1⟩
        rw [hCe] at h2'
        unfold wt at h2'
        rw [ite_eq_right hsmall, hi, show (2 * i + 1) / 2 = i by omega, Nat.add_sub_cancel] at h2'
        have hi1 : 2 * i + 1 < 2 * l := by omega
        have hi0 : 0 < i := by omega
        nlinarith
    · right
      push Not at hC'
      have h7 : ∑ C ∈ comps L (univ \ A), C.card / 2 = S.card / 2 :=
        sum_eq_single S (fun C hC h => hC' C hC h) (fun h => absurd hSC h)
      rw [hA0] at e3 h7
      rw [h7, card_empty] at e3
      refine ⟨S, by omega, fun v hv => (fS v hv).2, fun x y hxy => ?_⟩
      have hx : x ∈ univ \ A := by simp [hA0]
      have hy : y ∈ univ \ A := by simp [hA0]
      have hC : compOf L (univ \ A) x ∈ comps L (univ \ A) := compOf_mem_comps hx
      have hxC : x ∈ compOf L (univ \ A) x := self_mem_compOf hx
      have hyC := comps_closed hC hxC hy hxy
      by_contra hxS
      have h0 := hC' _ hC (fun h => hxS (h ▸ hxC))
      have : 1 < (compOf L (univ \ A) x).card := one_lt_card.mpr ⟨x, hxC, y, hyC, hxy.ne⟩
      omega

/-- With at least `4l² + l` edges there are `2l` disjoint edges. -/
theorem matching_of_many {L : SimpleGraph V} {l : ℕ} (hl : 1 ≤ l)
    (hΔ : ∀ v, (nb L v).card ≤ 2 * l) (hV : 2 * (2 * l + 1) ≤ Fintype.card V)
    (he : 2 * l * (2 * l) + l ≤ (prs L).card) : HasMatching L (2 * l) := by
  by_contra h
  have := edge_bound hl hΔ (j := 2 * l - 1) (by omega)
    (by rwa [show 2 * l - 1 + 1 = 2 * l by omega]) (by omega)
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega] at this
  nlinarith

end

end HouWangSharedNeighbors
