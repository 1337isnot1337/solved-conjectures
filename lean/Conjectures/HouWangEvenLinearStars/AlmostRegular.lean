import Conjectures.HouWangEvenLinearStars.Matching
import Mathlib.Data.Fin.VecNotation

/-!
# Fewest triangles in an almost regular graph

On `4l + 3` vertices let one vertex `z` have degree `2l` and all others degree `2l + 1`. We compare
the number of triangles with the number of edges in a set `K` of pairwise intersecting edges off the
closed neighbourhood of `z`, and find the unique graph in the case of equality.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One vertex of degree `2l`, all others of degree `2l + 1`, on `4l + 3` vertices. -/
structure AReg (G : SimpleGraph V) (S : Finset V) (l : ℕ) (z : V) : Prop where
  card : S.card = 4 * l + 3
  mem : z ∈ S
  degz : (nb G z).card = 2 * l
  deg : ∀ v ∈ S, v ≠ z → (nb G v).card = 2 * l + 1
  sup : ∀ x y, G.Adj x y → x ∈ S

/-- The extremal graph with its parts: `P₁, P₀` and `Q₁, Q₀` are the two sides, `z` is joined to
`P₁` and `Q₁`, and the pairs missing between the sides form a matching of `P₁` and `Q₁`. -/
structure Parts (G : SimpleGraph V) (S : Finset V) (l : ℕ) (z : V) (P₁ P₀ Q₁ Q₀ : Finset V) :
    Prop where
  cP₁ : P₁.card = l
  cP₀ : P₀.card = l + 1
  cQ₁ : Q₁.card = l
  cQ₀ : Q₀.card = l + 1
  cover : ∀ v, v ∈ S ↔ v = z ∨ (v ∈ P₁ ∨ v ∈ P₀) ∨ (v ∈ Q₁ ∨ v ∈ Q₀)
  zadj : ∀ v, G.Adj z v ↔ v ∈ P₁ ∨ v ∈ Q₁
  indP : ∀ u ∈ P₁ ∪ P₀, ∀ v ∈ P₁ ∪ P₀, ¬ G.Adj u v
  indQ : ∀ u ∈ Q₁ ∪ Q₀, ∀ v ∈ Q₁ ∪ Q₀, ¬ G.Adj u v
  comP : ∀ u ∈ P₀, ∀ v ∈ Q₁ ∪ Q₀, G.Adj u v
  comQ : ∀ u ∈ P₁ ∪ P₀, ∀ v ∈ Q₀, G.Adj u v
  misP : ∀ u ∈ P₁, ∃ v ∈ Q₁, ¬ G.Adj u v ∧ ∀ w ∈ Q₁, ¬ G.Adj u w → w = v
  misQ : ∀ v ∈ Q₁, ∃ u ∈ P₁, ¬ G.Adj u v ∧ ∀ w ∈ P₁, ¬ G.Adj w v → w = u
  sup : ∀ x y, G.Adj x y → x ∈ S
  zP : z ∉ P₁ ∪ P₀
  zQ : z ∉ Q₁ ∪ Q₀
  dPQ : Disjoint (P₁ ∪ P₀) (Q₁ ∪ Q₀)
  dP : Disjoint P₁ P₀
  dQ : Disjoint Q₁ Q₀

lemma Parts.swap {G : SimpleGraph V} {S : Finset V} {l : ℕ} {z : V} {P₁ P₀ Q₁ Q₀ : Finset V}
    (D : Parts G S l z P₁ P₀ Q₁ Q₀) : Parts G S l z Q₁ Q₀ P₁ P₀ where
  cP₁ := D.cQ₁
  cP₀ := D.cQ₀
  cQ₁ := D.cP₁
  cQ₀ := D.cP₀
  cover := fun v => by rw [D.cover, or_comm (a := v ∈ P₁ ∨ v ∈ P₀)]
  zadj := fun v => by rw [D.zadj, or_comm]
  indP := D.indQ
  indQ := D.indP
  comP := fun u hu v hv => (D.comQ v hv u hu).symm
  comQ := fun u hu v hv => (D.comP v hv u hu).symm
  misP := fun u hu => by
    obtain ⟨v, h1, h2, h3⟩ := D.misQ u hu
    exact ⟨v, h1, fun h => h2 h.symm, fun w hw h => h3 w hw fun h' => h h'.symm⟩
  misQ := fun u hu => by
    obtain ⟨v, h1, h2, h3⟩ := D.misP u hu
    exact ⟨v, h1, fun h => h2 h.symm, fun w hw h => h3 w hw fun h' => h h'.symm⟩
  sup := D.sup
  zP := D.zQ
  zQ := D.zP
  dPQ := D.dPQ.symm
  dP := D.dQ
  dQ := D.dP

/-- Pairwise intersecting edges form a star or a triangle. -/
lemma star_or_triangle {K : SimpleGraph V} (w₀ : V) (hK : ¬ HasMatching K 2) :
    (∃ w, (prs K).card ≤ (nb K w).card) ∨
      ((prs K).card ≤ 3 ∧ ∃ a b c, K.Adj a b ∧ K.Adj a c ∧ K.Adj b c) := by
  have hint : ∀ {a b c d}, K.Adj a b → K.Adj c d → c = a ∨ c = b ∨ d = a ∨ d = b := by
    intro a b c d h1 h2
    by_contra hcon; push Not at hcon
    obtain ⟨c1, c2, c3, c4⟩ := hcon
    refine hK ⟨![a, c], ![b, d], fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simpa
    · fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  have star : ∀ w, (∀ e ∈ prs K, w ∈ e) → (prs K).card ≤ (nb K w).card := by
    intro w hw
    have : prs K ⊆ (nb K w).image fun y => {w, y} := by
      intro e he
      have hwe := hw e he
      obtain ⟨a, b, hab, rfl⟩ := mem_prs.mp he
      simp only [mem_insert, mem_singleton] at hwe
      rcases hwe with rfl | rfl
      · exact mem_image.mpr ⟨b, mem_nb.mpr hab, rfl⟩
      · exact mem_image.mpr ⟨a, mem_nb.mpr hab.symm, pair_comm _ _⟩
    exact (card_le_card this).trans card_image_le
  by_cases h0 : ∃ a b, K.Adj a b
  swap
  · push Not at h0
    have : prs K = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
      obtain ⟨a, b, hab, -⟩ := mem_prs.mp he; exact h0 a b hab
    exact Or.inl ⟨w₀, by rw [this]; simp⟩
  obtain ⟨a, b, hab⟩ := h0
  by_cases ha : ∀ e ∈ prs K, a ∈ e
  · exact Or.inl ⟨a, star a ha⟩
  by_cases hb : ∀ e ∈ prs K, b ∈ e
  · exact Or.inl ⟨b, star b hb⟩
  right
  push Not at ha hb
  obtain ⟨e, he, hae⟩ := ha
  obtain ⟨f, hf, hbf⟩ := hb
  obtain ⟨c, hbc, hca⟩ : ∃ c, K.Adj b c ∧ c ≠ a := by
    obtain ⟨p, q, hpq, rfl⟩ := mem_prs.mp he
    simp only [mem_insert, mem_singleton, not_or] at hae
    rcases hint hab hpq with h | h | h | h
    · exact absurd h.symm hae.1
    · exact ⟨q, h ▸ hpq, Ne.symm hae.2⟩
    · exact absurd h.symm hae.2
    · exact ⟨p, h ▸ hpq.symm, Ne.symm hae.1⟩
  obtain ⟨c', hac, hcb⟩ : ∃ c, K.Adj a c ∧ c ≠ b := by
    obtain ⟨p, q, hpq, rfl⟩ := mem_prs.mp hf
    simp only [mem_insert, mem_singleton, not_or] at hbf
    rcases hint hab hpq with h | h | h | h
    · exact ⟨q, h ▸ hpq, Ne.symm hbf.2⟩
    · exact absurd h.symm hbf.1
    · exact ⟨p, h ▸ hpq.symm, Ne.symm hbf.1⟩
    · exact absurd h.symm hbf.2
  obtain rfl : c' = c := by
    rcases hint hbc hac with h | h | h | h
    exacts [absurd h hab.ne, absurd h.symm hca, absurd h hcb, h]
  refine ⟨?_, a, b, c', hab, hac, hbc⟩
  have : prs K ⊆ {{a, b}, {a, c'}, {b, c'}} := by
    intro e he
    obtain ⟨p, q, hpq, rfl⟩ := mem_prs.mp he
    have h1 := hint hab hpq
    have h2 := hint hac hpq
    have h3 := hint hbc hpq
    have n1 := hab.ne; have n2 := hac.ne; have n3 := hbc.ne; have n4 := hpq.ne
    simp only [mem_insert, mem_singleton]
    rcases h1 with rfl | rfl | rfl | rfl
    · rcases h3 with h | h | rfl | rfl
      · exact absurd h n1
      · exact absurd h n2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases h2 with h | h | rfl | rfl
      · exact absurd h.symm n1
      · exact absurd h n3
      · exact Or.inl (pair_comm _ _)
      · exact Or.inr (Or.inr rfl)
    · rcases h3 with rfl | rfl | h | h
      · exact Or.inl (pair_comm _ _)
      · exact Or.inr (Or.inl (pair_comm _ _))
      · exact absurd h n1
      · exact absurd h n2
    · rcases h2 with rfl | rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (pair_comm _ _))
      · exact absurd h.symm n1
      · exact absurd h n3
  exact (card_le_card this).trans card_le_three

namespace AReg

variable {G : SimpleGraph V} {S : Finset V} {l : ℕ} {z : V} (R : AReg G S l z)
include R

lemma nb_sub (v : V) : nb G v ⊆ S := fun w hw => R.sup w v (mem_nb.mp hw).symm

section base

variable {v : V} (hv : v ∈ S) (hvz : v ≠ z)
include hv hvz

lemma far_card : (far G S v).card = 2 * l + 1 := by
  have h1 : v ∈ S \ nb G v := mem_sdiff.mpr ⟨hv, fun h => (mem_nb.mp h).ne rfl⟩
  rw [far, card_erase_of_mem h1, card_sdiff_of_subset (R.nb_sub v), R.card, R.deg v hv hvz]; omega

omit hv hvz in
/-- The neighbours of a point of `far` lie in `nb v` and in `far`. -/
lemma far_deg {y : V} (hy : y ∈ far G S v) :
    (nbIn G (far G S v) y).card + (nbIn G (nb G v) y).card = (nb G y).card := by
  obtain ⟨h1, h2, h3⟩ := Reg.mem_far.mp hy
  rw [← card_union_of_disjoint]
  · congr 1; ext w
    simp only [nbIn, mem_union, mem_filter, mem_nb, Reg.mem_far]
    constructor
    · tauto
    · intro h
      by_cases hw : G.Adj v w
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl ⟨⟨fun e => h3 (e ▸ h.symm), R.sup w y h.symm, hw⟩, h⟩
  · rw [disjoint_left]; intro w hw hw'
    exact (Reg.mem_far.mp (mem_filter.mp hw).1).2.2 (mem_nb.mp (mem_filter.mp hw').1)

omit hv hvz in
lemma near_deg {x : V} (hx : x ∈ nb G v) :
    (nbIn G (nb G v) x).card + (nbIn G (far G S v) x).card + 1 = (nb G x).card := by
  have hd1 : Disjoint (nbIn G (nb G v) x) (nbIn G (far G S v) x) := by
    rw [disjoint_left]; intro w hw hw'
    exact (Reg.mem_far.mp (mem_filter.mp hw').1).2.2 (mem_nb.mp (mem_filter.mp hw).1)
  have hd2 : v ∉ nbIn G (nb G v) x ∪ nbIn G (far G S v) x := fun h => by
    rcases mem_union.mp h with h | h
    · exact (mem_nb.mp (mem_filter.mp h).1).ne rfl
    · exact (Reg.mem_far.mp (mem_filter.mp h).1).1 rfl
  rw [← card_union_of_disjoint hd1, ← card_insert_of_notMem hd2]
  congr 1; ext w
  simp only [nbIn, mem_insert, mem_union, mem_filter, mem_nb, Reg.mem_far]
  constructor
  · rintro (rfl | h | h)
    exacts [(mem_nb.mp hx).symm, h.2, h.2]
  · intro h
    by_cases hwv : w = v
    · exact Or.inl hwv
    by_cases hw : G.Adj v w
    · exact Or.inr (Or.inl ⟨hw, h⟩)
    · exact Or.inr (Or.inr ⟨⟨hwv, R.sup w x h.symm, hw⟩, h⟩)

omit hv hvz in
lemma sum_deg {T : Finset V} (hT : T ⊆ S) :
    ∑ x ∈ T, (nb G x).card + (if z ∈ T then 1 else 0) = T.card * (2 * l + 1) := by
  have h1 : ∀ x ∈ T, (nb G x).card + (if x = z then 1 else 0) = 2 * l + 1 := by
    intro x hx
    split_ifs with h
    · rw [h, R.degz]
    · exact R.deg x (hT hx) h
  have h2 := sum_congr rfl h1
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq'] at h2
  exact h2

/-- The edges in the two parts. -/
lemma far_edges : 2 * (prsIn G (far G S v)).card + (if z ∈ far G S v then 1 else 0) =
    2 * (prsIn G (nb G v)).card + (2 * l + 1) + (if z ∈ nb G v then 1 else 0) := by
  have h1 := sum_congr rfl (fun y (hy : y ∈ far G S v) => R.far_deg hy)
  have h2 := sum_congr rfl (fun x (hx : x ∈ nb G v) => R.near_deg hx)
  have s1 := R.sum_deg (show far G S v ⊆ S from (erase_subset _ _).trans sdiff_subset)
  have s2 := R.sum_deg (R.nb_sub v)
  rw [R.far_card hv hvz, ← h1, sum_add_distrib, handshakeIn] at s1
  rw [R.deg v hv hvz, ← h2, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    handshakeIn, R.deg v hv hvz] at s2
  have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := far G S v) (t := nb G v) G.Adj
  simp only [bipartiteAbove, bipartiteBelow] at h3
  have h4 : ∑ x ∈ nb G v, (nbIn G (far G S v) x).card =
      ∑ b ∈ nb G v, ((far G S v).filter (fun a => G.Adj a b)).card :=
    sum_congr rfl fun b _ => by simp only [nbIn, SimpleGraph.adj_comm]
  simp only [nbIn] at *
  linarith

omit hv hvz in
/-- The triangles contain cones over the edges inside the two parts. -/
lemma tri_ge : ∑ e ∈ prsIn G (nb G v), (cod G (S \ nb G v) e).card +
    ∑ e ∈ prsIn G (far G S v), (cod G (nb G v) e).card ≤ (tri G).card := by
  have d1 : Disjoint (nb G v) (S \ nb G v) := disjoint_sdiff
  have d2 : Disjoint (far G S v) (nb G v) := by
    rw [disjoint_left]; intro w hw hw'; exact (Reg.mem_far.mp hw).2.2 (mem_nb.mp hw')
  rw [← cone_card d1, ← cone_card d2, ← card_union_of_disjoint]
  · exact card_le_card (union_subset (fun P hP => (cone_inter d1 hP).1)
      fun P hP => (cone_inter d2 hP).1)
  · rw [disjoint_left]; intro P hP hP'
    have := (cone_inter d1 hP).2.1
    have := (cone_inter d2 hP').2.2
    omega

omit R hv hvz in
lemma cod_ge {W : Finset V} (x y : V) :
    (nbIn G W x).card + (nbIn G W y).card ≤ W.card + (cod G W {x, y}).card := by
  have h6 : nbIn G W x ∩ nbIn G W y = cod G W {x, y} := by
    ext w; simp only [nbIn, cod, mem_inter, mem_filter, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq, G.adj_comm w]; tauto
  rw [← h6, ← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) _

omit hv hvz in
lemma deg_pair {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    (nb G x).card + (nb G y).card + (if z ∈ ({x, y} : Finset V) then 1 else 0) = 4 * l + 2 := by
  by_cases h1 : x = z
  · have := R.deg y hy (fun h => hxy (h1.trans h.symm))
    rw [ite_eq_left (by simp [h1]), h1, R.degz]; omega
  · by_cases h2 : y = z
    · have := R.deg x hx h1
      rw [ite_eq_left (by simp [h2]), h2, R.degz]; omega
    · have := R.deg y hy h2
      have := R.deg x hx h1
      rw [ite_eq_right (by simp [Ne.symm h1, Ne.symm h2])]; omega

lemma cod_far {e : Finset V} (he : e ∈ prsIn G (far G S v)) :
    2 * l ≤ (cod G (nb G v) e).card + (prsIn G (far G S v)).card + if z ∈ e then 1 else 0 := by
  obtain ⟨he, hs⟩ := mem_filter.mp he
  obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp he
  have hx := hs (show x ∈ ({x, y} : Finset V) by simp)
  have hy := hs (show y ∈ ({x, y} : Finset V) by simp)
  have h1 := nbIn_add_le hxy hx hy
  have h2 := R.far_deg hx
  have h3 := R.far_deg hy
  have h4 := cod_ge (G := G) (W := nb G v) x y
  have h5 := R.deg_pair (Reg.mem_far.mp hx).2.1 (Reg.mem_far.mp hy).2.1 hxy.ne
  rw [R.deg v hv hvz] at h4
  omega

lemma cod_near {e : Finset V} (he : e ∈ prsIn G (nb G v)) :
    2 * l ≤ (cod G (S \ nb G v) e).card + (prsIn G (nb G v)).card + 1 +
      if z ∈ e then 1 else 0 := by
  obtain ⟨he, hs⟩ := mem_filter.mp he
  obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp he
  have hx := hs (show x ∈ ({x, y} : Finset V) by simp)
  have hy := hs (show y ∈ ({x, y} : Finset V) by simp)
  have h1 := nbIn_add_le hxy hx hy
  have h2 : ∀ {x}, x ∈ nb G v →
      (nbIn G (nb G v) x).card + (nbIn G (S \ nb G v) x).card = (nb G x).card := by
    intro x hx
    rw [← R.near_deg hx, add_assoc]
    congr 1
    have hm : v ∈ nbIn G (S \ nb G v) x := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hv, fun h => (mem_nb.mp h).ne rfl⟩, (mem_nb.mp hx).symm⟩
    have : nbIn G (far G S v) x = (nbIn G (S \ nb G v) x).erase v := by
      ext w; simp only [nbIn, far, mem_filter, mem_erase]; tauto
    rw [this, card_erase_add_one hm]
  have h3 := h2 hx
  have h3' := h2 hy
  have h4 := cod_ge (G := G) (W := S \ nb G v) x y
  have h5 := R.deg_pair (R.nb_sub v hx) (R.nb_sub v hy) hxy.ne
  rw [card_sdiff_of_subset (R.nb_sub v), R.card, R.deg v hv hvz] at h4
  omega

omit R hv hvz in
/-- The edges at `z` inside a part. -/
lemma sum_z (T : Finset V) (hz : z ∈ T) :
    ∑ e ∈ prsIn G T, (if z ∈ e then 1 else 0) = (nbIn G T z).card := by
  rw [← card_filter]
  symm
  refine card_bij (fun w _ => ({z, w} : Finset V)) (fun w hw => ?_) (fun a ha b hb hab => ?_)
    fun P hP => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pair_mem_prs.mpr h2,
      insert_subset hz (singleton_subset_iff.mpr h1)⟩, by simp⟩
  · have : a ∈ ({z, b} : Finset V) := by rw [← show ({z, a} : Finset V) = {z, b} from hab]; simp
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left fun h => (mem_filter.mp ha).2.ne h.symm
  · obtain ⟨hP, hz'⟩ := mem_filter.mp hP
    obtain ⟨hP, hT⟩ := mem_filter.mp hP
    obtain ⟨x, y, h, rfl⟩ := mem_prs.mp hP
    simp only [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact ⟨y, mem_filter.mpr ⟨hT (by simp), h⟩, rfl⟩
    · exact ⟨x, mem_filter.mpr ⟨hT (by simp), h.symm⟩, pair_comm _ _⟩

omit R hv hvz in
lemma sum_z_le (T : Finset V) : ∑ e ∈ prsIn G T, (if z ∈ e then 1 else 0) ≤ (prsIn G T).card := by
  rw [← card_filter]; exact card_filter_le _ _

/-- The triangle count along `v`, with `t` edges in its neighbourhood. -/
lemma tri_count {t y : ℕ} (ht : (prsIn G (nb G v)).card = t)
    (hy : (prsIn G (far G S v)).card = y) :
    t * (2 * l - 1 - t) + y * (2 * l - y) ≤ (tri G).card +
      ∑ e ∈ prsIn G (nb G v), (if z ∈ e then 1 else 0) +
        ∑ e ∈ prsIn G (far G S v), (if z ∈ e then 1 else 0) := by
  have h1 := card_nsmul_le_sum (prsIn G (nb G v))
    (fun e => (cod G (S \ nb G v) e).card + if z ∈ e then 1 else 0) (2 * l - 1 - t)
    (fun e he => by have := R.cod_near hv hvz he; omega)
  have h2 := card_nsmul_le_sum (prsIn G (far G S v))
    (fun e => (cod G (nb G v) e).card + if z ∈ e then 1 else 0) (2 * l - y)
    (fun e he => by have := R.cod_far hv hvz he; omega)
  rw [smul_eq_mul, sum_add_distrib, ht] at h1
  rw [smul_eq_mul, sum_add_distrib, hy] at h2
  have := R.tri_ge (v := v)
  omega

end base

/-- `K` is a graph of pairwise intersecting edges of `G` off the closed neighbourhood of `z`. -/
structure _root_.HouWangEvenLinearStars.Off (G K : SimpleGraph V) (S : Finset V) (z : V) :
    Prop where
  adj : ∀ x y, K.Adj x y → G.Adj x y ∧ x ≠ z ∧ ¬ G.Adj z x
  mat : ¬ HasMatching K 2

variable {K : SimpleGraph V} (O : Off G K S z)
include O

omit R in
lemma nbK_sub (w : V) : nb K w ⊆ nb G w \ nb G z := fun x hx => by
  have h := mem_nb.mp hx
  exact mem_sdiff.mpr ⟨mem_nb.mpr (O.adj _ _ h).1, fun h' => (O.adj _ _ h.symm).2.2 (mem_nb.mp h')⟩

/-- A star of `K` is limited by the common neighbours of its centre and `z`. -/
lemma nbK_le (w : V) : (nb K w).card = 0 ∨ (w ∈ S ∧ w ≠ z ∧ ¬ G.Adj z w ∧
    (nb K w).card + (nb G w ∩ nb G z).card ≤ 2 * l + 1) := by
  rcases (nb K w).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · left; rw [h]; rfl
  right
  obtain ⟨h1, h2, h3⟩ := O.adj _ _ (mem_nb.mp hx)
  have hw := R.sup _ _ h1
  refine ⟨hw, h2, h3, ?_⟩
  have h4 := card_le_card (nbK_sub O w)
  have h5 := card_sdiff_add_card_inter (nb G w) (nb G z)
  rw [R.deg w hw h2] at h5
  omega

lemma K_crude : (prs K).card ≤ 2 * l + 1 ∨ ((prs K).card ≤ 3 ∧ l = 0) := by
  rcases star_or_triangle z O.mat with ⟨w, hw⟩ | ⟨h, -⟩
  · rcases R.nbK_le O w with h | ⟨-, -, -, h⟩ <;> left <;> omega
  · rcases Nat.eq_zero_or_pos l with h0 | h0
    exacts [Or.inr ⟨h, h0⟩, Or.inl (by omega)]

/-- **First case**: an independent neighbourhood of a vertex `v` not adjacent to `z`. -/
lemma case_far (hl : 1 ≤ l) {v : V} (hv : v ∈ S) (hvz : v ≠ z) (hzv : ¬ G.Adj z v)
    (h0 : prsIn G (nb G v) = ∅) :
    (prs K).card + 2 * (l * (l - 1)) ≤ l + 1 + 2 * (tri G).card ∧
      ((prs K).card + 2 * (l * (l - 1)) = l + 1 + 2 * (tri G).card →
        (nbIn G (far G S v) z).card = l ∧ (prsIn G (far G S v)).card = l ∧
          ∃ w, (nb K w).card = l + 1) := by
  set X := nb G v with hX
  set Y := far G S v with hY
  have hzY : z ∈ Y := Reg.mem_far.mpr ⟨hvz.symm, R.mem, fun h => hzv h.symm⟩
  have hzX : z ∉ X := fun h => hzv (mem_nb.mp h).symm
  have hXc : X.card = 2 * l + 1 := R.deg v hv hvz
  have hYc : Y.card = 2 * l + 1 := R.far_card hv hvz
  have hy : (prsIn G Y).card = l := by
    have := R.far_edges hv hvz
    rw [← hX, ← hY, ite_eq_left hzY, ite_eq_right hzX, h0, card_empty] at this
    omega
  set a := (nbIn G Y z).card with ha
  have hal : a ≤ l := by rw [ha, ← sum_z Y hzY, ← hy]; exact sum_z_le Y
  have hT := R.tri_count hv hvz (t := 0) (y := l) (by rw [← hX, h0]; rfl) hy
  rw [← hX, ← hY, h0, sum_empty, sum_z Y hzY, ← ha, zero_mul,
    show 2 * l - l = l by omega] at hT
  have indX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y := fun x hx y hy h => by
    have : ({x, y} : Finset V) ∈ prsIn G X := mem_filter.mpr ⟨pair_mem_prs.mpr h,
      insert_subset hx (singleton_subset_iff.mpr hy)⟩
    rw [h0] at this; simp at this
  have hXz : (nbIn G X z).card + a = 2 * l := by
    have := R.far_deg hzY; rw [← hX, ← hY, R.degz] at this; omega
  have hsub : ∀ {w} {W}, nbIn G W w ⊆ nb G w := fun {w W} => nbIn_subset_nb
  -- stars
  have hstar : ∀ w, (nb K w).card + a ≤ 2 * l + 1 := by
    intro w
    rcases R.nbK_le O w with h | ⟨hwS, hwz, hzw, h⟩
    · omega
    refine le_trans (Nat.add_le_add_left ?_ _) h
    by_cases hwv : w = v
    · have : nbIn G X z ⊆ nb G w ∩ nb G z := fun x hx =>
        mem_inter.mpr ⟨hwv ▸ (mem_filter.mp hx).1, hsub hx⟩
      have := card_le_card this; omega
    by_cases hwX : w ∈ X
    · have h1 := R.near_deg hwX
      have h2 : nbIn G X w = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        indX w hwX y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      rw [← hX, ← hY, h2, card_empty, R.deg w hwS hwz] at h1
      have h3 : nbIn G Y w ⊆ Y.erase z := fun y hy => mem_erase.mpr
        ⟨fun e => hzw (e ▸ (mem_filter.mp hy).2.symm), (mem_filter.mp hy).1⟩
      have h4 := eq_of_subset_of_card_le h3 (by rw [card_erase_of_mem hzY]; omega)
      refine card_le_card fun y hy => mem_inter.mpr ⟨hsub (W := Y) ?_, hsub hy⟩
      rw [h4]; exact mem_erase.mpr ⟨(mem_nb.mp (hsub hy)).ne', (mem_filter.mp hy).1⟩
    · have hwY : w ∈ Y := Reg.mem_far.mpr ⟨hwv, hwS, fun h => hwX (mem_nb.mpr h)⟩
      have h1 := R.far_deg hwY
      rw [R.deg w hwS hwz, ← hX, ← hY] at h1
      have h2 : (nbIn G Y w).card + a ≤ l := by
        rw [← hy, ha]
        rw [← card_image_of_injOn (s := nbIn G Y w) (f := fun y => ({w, y} : Finset V))
          (fun p hp q hq h => ?_), ← card_image_of_injOn (s := nbIn G Y z)
          (f := fun y => ({z, y} : Finset V)) (fun p hp q hq h => ?_), ← card_union_of_disjoint]
        · refine card_le_card (union_subset ?_ ?_) <;> intro e he <;>
            obtain ⟨y, hy, rfl⟩ := mem_image.mp he <;> obtain ⟨h3, h4⟩ := mem_filter.mp hy
          · exact mem_filter.mpr ⟨pair_mem_prs.mpr h4,
              insert_subset hwY (singleton_subset_iff.mpr h3)⟩
          · exact mem_filter.mpr ⟨pair_mem_prs.mpr h4,
              insert_subset hzY (singleton_subset_iff.mpr h3)⟩
        · rw [disjoint_left]; intro e he he'
          obtain ⟨p, hp, rfl⟩ := mem_image.mp he
          obtain ⟨q, hq, h⟩ := mem_image.mp he'
          have : z ∈ ({w, p} : Finset V) := by
            rw [← show ({z, q} : Finset V) = {w, p} from h]; simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with e | e
          · exact hwz e.symm
          · exact hzw (e ▸ (mem_filter.mp hp).2.symm)
        · have : p ∈ ({z, q} : Finset V) := by
            rw [← show ({z, p} : Finset V) = {z, q} from h]; simp
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left (mem_nb.mp (hsub hp)).ne'
        · have : p ∈ ({w, q} : Finset V) := by
            rw [← show ({w, p} : Finset V) = {w, q} from h]; simp
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left (mem_nb.mp (hsub hp)).ne'
      have h3 := cod_ge (G := G) (W := X) w z
      have h4 : cod G X {w, z} ⊆ nb G w ∩ nb G z := fun x hx => by
        have := (mem_filter.mp hx).2
        exact mem_inter.mpr ⟨mem_nb.mpr (this w (by simp)).symm, mem_nb.mpr (this z (by simp)).symm⟩
      have := card_le_card h4
      omega
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e1 : (p + 1) * (p + 1) = (p + 1) * p + (p + 1) := by ring
  rcases star_or_triangle z O.mat with ⟨w, hw⟩ | ⟨h3, b₁, b₂, b₃, k1, k2, k3⟩
  · have := hstar w
    refine ⟨by omega, fun h => ⟨by omega, hy, w, by omega⟩⟩
  · -- a triangle leaves an edge of `Y` off `z`
    have ha' : a + 1 ≤ p + 1 := by
      have hS : ∀ {b b'}, K.Adj b b' → b ≠ z ∧ (b ∈ X ∨ b ∈ Y ∨ b = v) := fun {b b'} h => by
        obtain ⟨h1, h2, -⟩ := O.adj _ _ h
        refine ⟨h2, ?_⟩
        by_cases e : b = v
        · exact Or.inr (Or.inr e)
        by_cases e' : b ∈ X
        · exact Or.inl e'
        · exact Or.inr (Or.inl (Reg.mem_far.mpr ⟨e, R.sup _ _ h1, fun h => e' (mem_nb.mpr h)⟩))
      have hvX : ∀ {b}, G.Adj v b → b ∈ X := fun h => mem_nb.mpr h
      have g1 := (O.adj _ _ k1).1
      have g2 := (O.adj _ _ k2).1
      have g3 := (O.adj _ _ k3).1
      have hE : ∀ {b b'}, G.Adj b b' → b ∈ Y → b' ∈ Y → b ≠ z → b' ≠ z → a + 1 ≤ p + 1 := by
        intro b b' g hb hb' hbz hbz'
        rw [ha, ← sum_z Y hzY, ← card_filter, ← hy]
        refine card_lt_card (ssubset_iff_of_subset (filter_subset _ _) |>.mpr ⟨{b, b'}, ?_, ?_⟩)
        · exact mem_filter.mpr ⟨pair_mem_prs.mpr g,
            insert_subset hb (singleton_subset_iff.mpr hb')⟩
        · intro h
          have := (mem_filter.mp h).2
          simp only [mem_insert, mem_singleton] at this
          rcases this with e | e
          exacts [hbz e.symm, hbz' e.symm]
      obtain ⟨z1, c1⟩ := hS k1
      obtain ⟨z2, c2⟩ := hS k1.symm
      obtain ⟨z3, c3⟩ := hS k2.symm
      rcases c1 with c1 | c1 | rfl
      · rcases c2 with c2 | c2 | rfl
        · exact absurd g1 (indX _ c1 _ c2)
        · rcases c3 with c3 | c3 | rfl
          · exact absurd g2 (indX _ c1 _ c3)
          · exact hE g3 c2 c3 z2 z3
          · exact absurd g1 (indX _ c1 _ (hvX g3.symm))
        · exact absurd g2 (indX _ c1 _ (hvX g3))
      · rcases c2 with c2 | c2 | rfl
        · rcases c3 with c3 | c3 | rfl
          · exact absurd g3 (indX _ c2 _ c3)
          · exact hE g2 c1 c3 z1 z3
          · exact absurd g1 (indX _ (hvX g2.symm) _ c2)
        · exact hE g1 c1 c2 z1 z2
        · exact absurd g2 (indX _ (hvX g1.symm) _ (hvX g3))
      · exact absurd g3 (indX _ (hvX g1) _ (hvX g2))
    exact ⟨by omega, fun h => by omega⟩

/-- **Second case**: an independent neighbourhood of a neighbour `v` of `z`. -/
lemma case_near (hl : 2 ≤ l) {v : V} (hv : v ∈ S) (hzv : G.Adj z v)
    (h0 : prsIn G (nb G v) = ∅) :
    (prs K).card + 2 * (l * (l - 1)) < l + 1 + 2 * (tri G).card := by
  have hvz : v ≠ z := hzv.ne'
  obtain ⟨X, hX⟩ : ∃ X, X = nb G v := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = far G S v := ⟨_, rfl⟩
  have hzX : z ∈ X := hX ▸ mem_nb.mpr hzv.symm
  have hzY : z ∉ Y := fun h => (Reg.mem_far.mp (hY ▸ h)).2.2 hzv.symm
  have hXc : X.card = 2 * l + 1 := hX ▸ R.deg v hv hvz
  have hYc : Y.card = 2 * l + 1 := hY ▸ R.far_card hv hvz
  have hfd : ∀ {y}, y ∈ Y → (nbIn G Y y).card + (nbIn G X y).card = 2 * l + 1 := by
    intro y hy
    have := R.far_deg (hY ▸ hy)
    rwa [← hX, ← hY, R.deg y (Reg.mem_far.mp (hY ▸ hy)).2.1 fun e => hzY (e ▸ hy)] at this
  have hy : (prsIn G Y).card = l + 1 := by
    have := R.far_edges hv hvz
    rw [← hX, ← hY, ite_eq_right hzY, ite_eq_left hzX, hX, h0, card_empty] at this
    omega
  -- every edge of `Y` has many common neighbours in `X`
  have hcod : ∀ e ∈ prsIn G Y, l - 1 ≤ (cod G X e).card := by
    intro e he
    have h1 := R.cod_far hv hvz (hY ▸ he)
    rw [← hX, ← hY, hy, ite_eq_right fun h => hzY ((mem_filter.mp he).2 h)] at h1
    omega
  have hT := R.tri_ge (v := v)
  rw [← hX, ← hY, hX, h0, ← hX, sum_empty, zero_add] at hT
  have hT1 := card_nsmul_le_sum _ _ _ hcod
  rw [hy, smul_eq_mul] at hT1
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel] at *
  have e1 : (p + 1 + 1) * p = (p + 1) * p + p := by ring
  by_cases hK : (prs K).card ≤ 2 * (p + 1)
  · omega
  push Not at hK
  -- otherwise some edge of `Y` has one more
  have hK' : (prs K).card = 2 * (p + 1) + 1 := by
    rcases R.K_crude O with h | h <;> omega
  suffices h : ∃ e ∈ prsIn G Y, p + 1 ≤ (cod G X e).card by
    obtain ⟨e, he, h⟩ := h
    have h1 := card_nsmul_le_sum ((prsIn G Y).erase e) (fun e => (cod G X e).card) p
      fun e he => hcod e (mem_of_mem_erase he)
    have h2 := sum_erase_add _ (fun e => (cod G X e).card) he
    rw [card_erase_of_mem he, hy, smul_eq_mul, Nat.add_sub_cancel] at h1
    omega
  rcases star_or_triangle z O.mat with ⟨w, hw⟩ | ⟨h3, -⟩
  swap
  · omega
  rcases R.nbK_le O w with h | ⟨hwS, hwz, hzw, h⟩
  · omega
  have hdis : nb G w ∩ nb G z = ∅ := card_eq_zero.mp (by omega)
  have hno : ∀ {x}, G.Adj w x → ¬ G.Adj z x := fun h1 h2 => by
    have := mem_inter.mpr ⟨mem_nb.mpr h1, mem_nb.mpr h2⟩
    rw [hdis] at this; simp at this
  have hwv : w ≠ v := fun e => hzw (e ▸ hzv)
  have hwX : w ∉ X := fun h => hno (mem_nb.mp (hX ▸ h)).symm hzv
  have hwY : w ∈ Y := hY ▸ Reg.mem_far.mpr ⟨hwv, hwS, fun h => hwX (hX ▸ mem_nb.mpr h)⟩
  have hXz : ∀ {y}, y ∈ Y → ¬ G.Adj z y → nbIn G X y ⊆ X.erase z := fun {y} _ hzy x hx =>
    mem_erase.mpr ⟨fun e => hzy (e ▸ (mem_filter.mp hx).2.symm), (mem_filter.mp hx).1⟩
  have hXzc : (X.erase z).card = 2 * (p + 1) := by rw [card_erase_of_mem hzX]; omega
  have h1 := card_le_card (hXz hwY hzw)
  have h2 := hfd hwY
  obtain ⟨f, hf⟩ := card_pos.mp (show 0 < (nbIn G Y w).card by omega)
  obtain ⟨hfY, hwf⟩ := mem_filter.mp hf
  have hzf := hno hwf
  refine ⟨{w, f}, mem_filter.mpr ⟨pair_mem_prs.mpr hwf,
    insert_subset hwY (singleton_subset_iff.mpr hfY)⟩, ?_⟩
  have h3 := nbIn_add_le hwf hwY hfY
  have h4 := hfd hfY
  have e : ∀ {y}, y ∈ Y → ¬ G.Adj z y → nbIn G (X.erase z) y = nbIn G X y := by
    intro y hy hzy
    refine Subset.antisymm (filter_subset_filter _ (erase_subset _ _)) fun x hx => ?_
    exact mem_filter.mpr ⟨hXz hy hzy hx, (mem_filter.mp hx).2⟩
  have h5 := cod_ge (G := G) (W := X.erase z) w f
  rw [e hwY hzw, e hfY hzf, hXzc] at h5
  have h6 : (cod G (X.erase z) {w, f}).card ≤ (cod G X {w, f}).card :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  omega

/-- **Triangles against intersecting edges.** -/
theorem star_le (hl : 1 ≤ l) :
    (prs K).card + 2 * (l * (l - 1)) ≤ l + 1 + 2 * (tri G).card ∧
      ((prs K).card + 2 * (l * (l - 1)) = l + 1 + 2 * (tri G).card →
        ∃ v ∈ S, v ≠ z ∧ ¬ G.Adj z v ∧ prsIn G (nb G v) = ∅ ∧
        (nbIn G (far G S v) z).card = l ∧ (prsIn G (far G S v)).card = l ∧
          ∃ w, (nb K w).card = l + 1) := by
  by_cases hA : ∃ v ∈ S, v ≠ z ∧ ¬ G.Adj z v ∧ prsIn G (nb G v) = ∅
  · obtain ⟨v, hv, hvz, hzv, h0⟩ := hA
    obtain ⟨h1, h2⟩ := R.case_far O hl hv hvz hzv h0
    exact ⟨h1, fun h => ⟨v, hv, hvz, hzv, h0, h2 h⟩⟩
  suffices h : (prs K).card + 2 * (l * (l - 1)) < l + 1 + 2 * (tri G).card from
    ⟨h.le, fun h' => absurd h' h.ne⟩
  have hK : (prs K).card ≤ 2 * l + 1 := by rcases R.K_crude O with h | h <;> omega
  by_cases hB : ∃ v ∈ S, v ≠ z ∧ prsIn G (nb G v) = ∅
  · obtain ⟨v, hv, hvz, h0⟩ := hB
    have hzv : G.Adj z v := by by_contra h; exact hA ⟨v, hv, hvz, h, h0⟩
    rcases Nat.lt_or_ge l 2 with h2 | h2
    · obtain rfl : l = 1 := by omega
      -- a triangle exists, since the vertices not adjacent to `z` have edges in their link
      obtain ⟨u, hu⟩ : ((S \ nb G z).erase z).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_sdiff.mpr ⟨R.mem, fun h => (mem_nb.mp h).ne rfl⟩),
          card_sdiff_of_subset (R.nb_sub z), R.card, R.degz]; omega
      obtain ⟨huz, hu⟩ := mem_erase.mp hu
      obtain ⟨huS, hu⟩ := mem_sdiff.mp hu
      obtain ⟨e, he⟩ : (prsIn G (nb G u)).Nonempty := nonempty_iff_ne_empty.mpr fun h =>
        hA ⟨u, huS, huz, fun h' => hu (mem_nb.mpr h'), h⟩
      have h1 := sum_link_edges G
      have h2 := single_le_sum (f := fun v => (prsIn G (nb G v)).card)
        (fun _ _ => Nat.zero_le _) (mem_univ u)
      have h3 := card_pos.mpr ⟨e, he⟩
      omega
    · exact R.case_near O h2 hv hzv h0
  -- no independent neighbourhood
  have hne : (S.erase z).Nonempty := card_pos.mp (by rw [card_erase_of_mem R.mem, R.card]; omega)
  obtain ⟨v, hv, hmin⟩ := exists_min_image (S.erase z) (fun v => (prsIn G (nb G v)).card) hne
  obtain ⟨hvz, hvS⟩ := mem_erase.mp hv
  set t := (prsIn G (nb G v)).card with ht
  have ht1 : 1 ≤ t := card_pos.mpr (nonempty_iff_ne_empty.mpr fun h => hB ⟨v, hvS, hvz, h⟩)
  have h1 : (4 * l + 2) * t ≤ 3 * (tri G).card := by
    rw [← sum_link_edges, show 4 * l + 2 = (S.erase z).card by
      rw [card_erase_of_mem R.mem, R.card]; omega, ← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hmin).trans (sum_le_sum_of_subset (subset_univ _))
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases htp : p ≤ t
  · nlinarith [Nat.mul_le_mul_left p htp]
  · obtain ⟨s, rfl⟩ : ∃ s, p = t + 1 + s := ⟨p - (t + 1), by omega⟩
    have h2 := R.far_edges hvS hvz
    rw [← ht] at h2
    set y := (prsIn G (far G S v)).card with hy
    have h3 := R.tri_count hvS hvz ht.symm hy.symm
    have h4 := sum_z_le (G := G) (z := z) (nb G v)
    have h5 := sum_z_le (G := G) (z := z) (far G S v)
    rw [← ht] at h4
    rw [← hy] at h5
    have hdis : z ∈ nb G v → z ∉ far G S v := fun h h' =>
      (Reg.mem_far.mp h').2.2 (mem_nb.mp h)
    have h6 : ∀ T, z ∉ T → ∑ e ∈ prsIn G T, (if z ∈ e then 1 else 0) = 0 := fun T hT =>
      sum_eq_zero fun e he => ite_eq_right fun h => hT ((mem_filter.mp he).2 h)
    clear_value y
    by_cases hz : z ∈ nb G v
    · have hz' := hdis hz
      rw [ite_eq_left hz, ite_eq_right hz'] at h2
      rw [h6 _ hz'] at h3
      obtain rfl : y = t + (t + 1 + s + 1) + 1 := by omega
      rw [show 2 * (t + 1 + s + 1) - 1 - t = t + 3 + 2 * s by omega,
        show 2 * (t + 1 + s + 1) - (t + (t + 1 + s + 1) + 1) = s + 1 by omega] at h3
      nlinarith
    · have hz' : z ∈ far G S v :=
        Reg.mem_far.mpr ⟨hvz.symm, R.mem, fun h => hz (mem_nb.mpr h)⟩
      rw [ite_eq_right hz, ite_eq_left hz'] at h2
      rw [h6 _ hz] at h3
      obtain rfl : y = t + (t + 1 + s + 1) := by omega
      rw [show 2 * (t + 1 + s + 1) - 1 - t = t + 3 + 2 * s by omega,
        show 2 * (t + 1 + s + 1) - (t + (t + 1 + s + 1)) = s + 2 by omega] at h3
      nlinarith

/-- **The case of equality** determines the graph, and `K` contains all edges from one vertex `c`
to the opposite part `P₀`. -/
theorem exists_parts (hl : 1 ≤ l)
    (he : (prs K).card + 2 * (l * (l - 1)) = l + 1 + 2 * (tri G).card) :
    ∃ P₁ P₀ Q₁ Q₀ c, Parts G S l z P₁ P₀ Q₁ Q₀ ∧ c ∈ Q₀ ∧ ∀ u ∈ P₀, K.Adj c u := by
  obtain ⟨v, hv, hvz, hzv, h0, h1, h2, w, hw⟩ := (R.star_le O hl).2 he
  obtain ⟨X, hX⟩ : ∃ X, X = nb G v := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = far G S v := ⟨_, rfl⟩
  rw [← hX] at h0
  rw [← hY] at h1 h2
  have mX : ∀ {x}, x ∈ X ↔ G.Adj v x := fun {x} => by rw [hX, mem_nb]
  have mY : ∀ {y}, y ∈ Y ↔ y ≠ v ∧ y ∈ S ∧ ¬ G.Adj v y := fun {y} => by rw [hY, Reg.mem_far]
  have hzY : z ∈ Y := mY.mpr ⟨hvz.symm, R.mem, fun h => hzv h.symm⟩
  have hXc : X.card = 2 * l + 1 := hX ▸ R.deg v hv hvz
  have hYc : Y.card = 2 * l + 1 := hY ▸ R.far_card hv hvz
  have indX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y := fun x hx y hy h => by
    have : ({x, y} : Finset V) ∈ prsIn G X := mem_filter.mpr ⟨pair_mem_prs.mpr h,
      insert_subset hx (singleton_subset_iff.mpr hy)⟩
    rw [h0] at this; simp at this
  -- all edges of `Y` contain `z`
  have hYz : ∀ x ∈ Y, ∀ y ∈ Y, G.Adj x y → x = z ∨ y = z := by
    intro x hx y hy h
    have hsub : (prsIn G Y).filter (z ∈ ·) = prsIn G Y :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_filter, sum_z Y hzY, h1, h2])
    have : ({x, y} : Finset V) ∈ prsIn G Y := mem_filter.mpr ⟨pair_mem_prs.mpr h,
      insert_subset hx (singleton_subset_iff.mpr hy)⟩
    rw [← hsub] at this
    have := (mem_filter.mp this).2
    simp only [mem_insert, mem_singleton] at this
    exact this.imp Eq.symm Eq.symm
  have hXz : (nbIn G X z).card = l := by
    have := R.far_deg (hY ▸ hzY); rw [← hX, ← hY, R.degz, h1] at this; omega
  have hvX : v ∉ X := fun h => (mX.mp h).ne rfl
  have hvY : v ∉ Y := fun h => (mY.mp h).1 rfl
  have hXS : ∀ {x}, x ∈ X → x ∈ S := fun h => R.sup _ _ (mX.mp h).symm
  have hXY : ∀ {x}, x ∈ X → x ∉ Y := fun h h' => (mY.mp h').2.2 (mX.mp h)
  have hXne : ∀ {x}, x ∈ X → x ≠ z := fun h e => hXY h (e ▸ hzY)
  -- the four parts
  set P₁ := X.filter (G.Adj z) with hP₁
  set P₀ := X.filter (fun x => ¬ G.Adj z x) with hP₀
  set Q₁ := Y.filter (G.Adj z) with hQ₁
  set Q₀ := insert v ((Y.erase z).filter fun y => ¬ G.Adj z y) with hQ₀
  have cP := card_filter_add_card_filter_not (s := X) (G.Adj z)
  have cQ := card_filter_add_card_filter_not (s := Y.erase z) (G.Adj z)
  have eQ₁ : (Y.erase z).filter (G.Adj z) = Q₁ := by
    ext y; simp only [hQ₁, mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  rw [eQ₁, card_erase_of_mem hzY, hYc] at cQ
  have cP₁ : P₁.card = l := hXz
  have cQ₁ : Q₁.card = l := h1
  have cP₀ : P₀.card = l + 1 := by rw [← hP₁, ← hP₀] at cP; omega
  have cQ₀ : Q₀.card = l + 1 := by
    rw [hQ₀, card_insert_of_notMem fun h => hvY (mem_of_mem_erase (mem_filter.mp h).1)]; omega
  have mP : ∀ {x}, x ∈ P₁ ∪ P₀ ↔ x ∈ X := fun {x} => by
    simp only [hP₁, hP₀, mem_union, mem_filter]; tauto
  have mQ : ∀ {y}, y ∈ Q₁ ∪ Q₀ ↔ y = v ∨ (y ≠ z ∧ y ∈ Y) := fun {y} => by
    simp only [hQ₁, hQ₀, mem_union, mem_filter, mem_insert, mem_erase]
    constructor
    · rintro (h | h | h)
      exacts [Or.inr ⟨h.2.ne', h.1⟩, Or.inl h, Or.inr h.1]
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · by_cases hy : G.Adj z y
        exacts [Or.inl ⟨h.2, hy⟩, Or.inr (Or.inr ⟨h, hy⟩)]
  have cQQ : (Q₁ ∪ Q₀).card = 2 * l + 1 := by
    have : Q₁ ∪ Q₀ = insert v (Y.erase z) := by
      ext y; rw [mQ, mem_insert, mem_erase]
    rw [this, card_insert_of_notMem fun h => hvY (mem_of_mem_erase h), card_erase_of_mem hzY]; omega
  have indQ : ∀ u ∈ Q₁ ∪ Q₀, ∀ u' ∈ Q₁ ∪ Q₀, ¬ G.Adj u u' := by
    intro u hu u' hu' h
    rcases mQ.mp hu with rfl | ⟨a1, a2⟩ <;> rcases mQ.mp hu' with rfl | ⟨b1, b2⟩
    · exact h.ne rfl
    · exact (mY.mp b2).2.2 h
    · exact (mY.mp a2).2.2 h.symm
    · rcases hYz _ a2 _ b2 h with h | h
      exacts [a1 h, b1 h]
  have hPnb : ∀ u ∈ X, nb G u ⊆ insert z (Q₁ ∪ Q₀) := fun u hu y hy => by
    rw [mem_insert, mQ]
    have hy := mem_nb.mp hy
    by_cases e1 : y = z
    · exact Or.inl e1
    by_cases e2 : y = v
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr ⟨e1, mY.mpr ⟨e2, R.sup _ _ hy.symm, fun h => indX u hu y (mX.mpr h) hy⟩⟩)
  have hQnb : ∀ u ∈ Q₁ ∪ Q₀, nb G u ⊆ insert z X := fun u hu y hy => by
    rw [mem_insert]
    have hy := mem_nb.mp hy
    by_cases e1 : y = z
    · exact Or.inl e1
    right
    by_contra e2
    refine indQ u hu y (mQ.mpr ?_) hy
    by_cases e3 : y = v
    · exact Or.inl e3
    · exact Or.inr ⟨e1, mY.mpr ⟨e3, R.sup _ _ hy.symm, fun h => e2 (mX.mpr h)⟩⟩
  have hQS : ∀ {u}, u ∈ Q₁ ∪ Q₀ → u ∈ S ∧ u ≠ z := fun h => by
    rcases mQ.mp h with rfl | h
    exacts [⟨hv, hvz⟩, ⟨(mY.mp h.2).2.1, h.1⟩]
  have hzQ₀ : ∀ u ∈ Q₀, ¬ G.Adj z u := fun u hu => by
    rcases mem_insert.mp hu with rfl | h
    exacts [hzv, (mem_filter.mp h).2]
  have comP : ∀ u ∈ P₀, ∀ y ∈ Q₁ ∪ Q₀, G.Adj u y := by
    intro u hu y hy
    obtain ⟨huX, huz⟩ := mem_filter.mp hu
    have h3 : nb G u ⊆ Q₁ ∪ Q₀ := fun y hy => (mem_insert.mp (hPnb u huX hy)).resolve_left
      fun e => huz (e ▸ (mem_nb.mp hy).symm)
    have h4 := eq_of_subset_of_card_le h3 (by rw [cQQ, R.deg u (hXS huX) (hXne huX)])
    exact mem_nb.mp (h4 ▸ hy)
  have comQ : ∀ u ∈ P₁ ∪ P₀, ∀ y ∈ Q₀, G.Adj u y := by
    intro u hu y hy
    have hyQ : y ∈ Q₁ ∪ Q₀ := mem_union_right _ hy
    have h3 : nb G y ⊆ X := fun x hx => (mem_insert.mp (hQnb y hyQ hx)).resolve_left
      fun e => hzQ₀ y hy (e ▸ (mem_nb.mp hx).symm)
    have h4 := eq_of_subset_of_card_le h3 (by rw [hXc, R.deg y (hQS hyQ).1 (hQS hyQ).2])
    exact (mem_nb.mp (h4 ▸ mP.mp hu)).symm
  -- a vertex joined to `z` misses exactly one point of the other side
  have mis : ∀ (u : V) (D : Finset V), u ∈ S → u ≠ z → D.card = 2 * l + 1 → z ∉ D →
      G.Adj z u → nb G u ⊆ insert z D → ∃ x ∈ D, ¬ G.Adj u x ∧ ∀ y ∈ D, ¬ G.Adj u y → y = x := by
    intro u D huS huz hD hzD hzu hsub
    have h3 : (D \ nb G u).card = 1 := by
      have h4 : D ∩ nb G u = (nb G u).erase z := by
        ext y; rw [mem_inter, mem_erase]
        refine ⟨fun h => ⟨fun e => hzD (e ▸ h.1), h.2⟩, fun h =>
          ⟨(mem_insert.mp (hsub h.2)).resolve_left h.1, h.2⟩⟩
      have h5 := card_sdiff_add_card_inter D (nb G u)
      rw [h4, card_erase_of_mem (mem_nb.mpr hzu.symm), R.deg u huS huz] at h5
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp h3
    have hxm : x ∈ D \ nb G u := by rw [hx]; simp
    refine ⟨x, (mem_sdiff.mp hxm).1, fun h => (mem_sdiff.mp hxm).2 (mem_nb.mpr h), fun y hy h => ?_⟩
    have : y ∈ D \ nb G u := mem_sdiff.mpr ⟨hy, fun h' => h (mem_nb.mp h')⟩
    rwa [hx, mem_singleton] at this
  have hzQ : z ∉ Q₁ ∪ Q₀ := fun h => (hQS h).2 rfl
  have hzX : z ∉ X := fun h => hXne h rfl
  have D : Parts G S l z P₁ P₀ Q₁ Q₀ := by
    refine ⟨cP₁, cP₀, cQ₁, cQ₀, fun u => ?_, fun u => ?_, fun u hu u' hu' =>
      indX u (mP.mp hu) u' (mP.mp hu'), indQ, comP, comQ, fun u hu => ?_, fun u hu => ?_, R.sup,
      fun h => hzX (mP.mp h), hzQ, ?_, disjoint_filter_filter_not _ _ _, ?_⟩
    · rw [← mem_union, ← mem_union, mP, mQ]
      constructor
      · intro hu
        by_cases e1 : u = z
        · exact Or.inl e1
        by_cases e2 : u ∈ X
        · exact Or.inr (Or.inl e2)
        by_cases e3 : u = v
        · exact Or.inr (Or.inr (Or.inl e3))
        · exact Or.inr (Or.inr (Or.inr ⟨e1, mY.mpr ⟨e3, hu, fun h => e2 (mX.mpr h)⟩⟩))
      · rintro (rfl | h | rfl | h)
        exacts [R.mem, hXS h, hv, (mY.mp h.2).2.1]
    · constructor
      · intro h
        by_cases e2 : u ∈ X
        · exact Or.inl (mem_filter.mpr ⟨e2, h⟩)
        · exact Or.inr (mem_filter.mpr ⟨mY.mpr ⟨fun e => hzv (e ▸ h), R.sup _ _ h.symm,
            fun h => e2 (mX.mpr h)⟩, h⟩)
      · rintro (h | h)
        exacts [(mem_filter.mp h).2, (mem_filter.mp h).2]
    · obtain ⟨huX, hzu⟩ := mem_filter.mp hu
      obtain ⟨x, a, b, c⟩ := mis u _ (hXS huX) (hXne huX) cQQ hzQ hzu (hPnb u huX)
      refine ⟨x, (mem_union.mp a).resolve_right fun h => b (comQ u (mem_union_left _ hu) x h), b,
        fun y hy => c y (mem_union_left _ hy)⟩
    · have huQ : u ∈ Q₁ ∪ Q₀ := mem_union_left _ hu
      obtain ⟨huY, hzu⟩ := mem_filter.mp hu
      obtain ⟨x, a, b, c⟩ := mis u X (hQS huQ).1 (hQS huQ).2 hXc hzX hzu (hQnb u huQ)
      refine ⟨x, (mem_union.mp (mP.mpr a)).resolve_right fun h => b (comP x h u huQ).symm,
        fun h => b h.symm, fun y hy h => c y (mP.mp (mem_union_left _ hy)) fun h' => h h'.symm⟩
    · rw [disjoint_left]; intro x h h'
      rcases mQ.mp h' with rfl | h'
      exacts [hvX (mP.mp h), hXY (mP.mp h) h'.2]
    · rw [disjoint_left]; intro x h h'
      exact hzQ₀ x h' (mem_filter.mp h).2
  -- the centre of the star
  have hall : ∀ {P Q : Finset V}, w ∈ Q → P.card = l + 1 → nb K w ⊆ P →
      ∀ u ∈ P, K.Adj w u := fun {P Q} _ hP hsub u hu =>
    mem_nb.mp (eq_of_subset_of_card_le hsub (by omega) ▸ hu)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (nb K w).card by omega)
  obtain ⟨g1, g2, g3⟩ := O.adj _ _ (mem_nb.mp hx)
  have hoff : ∀ {y}, K.Adj w y → G.Adj w y ∧ y ≠ z ∧ ¬ G.Adj z y := fun h =>
    ⟨(O.adj _ _ h).1, (O.adj _ _ h.symm).2⟩
  have hc := (D.cover w).mp (R.sup _ _ g1)
  rcases hc with h | (h | h) | (h | h)
  · exact absurd h g2
  · exact absurd ((D.zadj w).mpr (Or.inl h)) g3
  · refine ⟨Q₁, Q₀, P₁, P₀, w, D.swap, h, hall h cQ₀ fun y hy => ?_⟩
    obtain ⟨k1, k2, k3⟩ := hoff (mem_nb.mp hy)
    rcases (D.cover y).mp (R.sup _ _ k1.symm) with e | (e | e) | (e | e)
    · exact absurd e k2
    · exact absurd ((D.zadj y).mpr (Or.inl e)) k3
    · exact absurd k1 (D.indP w (mem_union_right _ h) y (mem_union_right _ e))
    · exact absurd ((D.zadj y).mpr (Or.inr e)) k3
    · exact e
  · exact absurd ((D.zadj w).mpr (Or.inr h)) g3
  · refine ⟨P₁, P₀, Q₁, Q₀, w, D, h, hall h cP₀ fun y hy => ?_⟩
    obtain ⟨k1, k2, k3⟩ := hoff (mem_nb.mp hy)
    rcases (D.cover y).mp (R.sup _ _ k1.symm) with e | (e | e) | (e | e)
    · exact absurd e k2
    · exact absurd ((D.zadj y).mpr (Or.inl e)) k3
    · exact e
    · exact absurd ((D.zadj y).mpr (Or.inr e)) k3
    · exact absurd k1 (D.indQ w (mem_union_right _ h) y (mem_union_right _ e))

end AReg

end

end HouWangEvenLinearStars
