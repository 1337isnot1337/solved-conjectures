import Conjectures.StrongColorability.Search

/-!
# Counting at a state with few moves

Let `E` be the set of parts with a move. At a level `j` the centers and leaves up to this level
dominate the active vertices of the unrepresented parts and of the parts of earlier leaves, apart from
the parts in `E`. A reduction of integer weights by the number of these neighbors can be reversed: the
leaves whose part is dominated are put back into a transversal for the reduced weights.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {s : ℕ} {G : SimpleGraph (ι × Fin s)} {act : ι × Fin s → Prop}
  {h M : ℕ} {S : ι → St s} {C : Type} {col : ι → C}

/-- The parts with an active vertex. -/
def actP (act : ι × Fin s → Prop) : Finset ι := univ.filter fun i => ∃ a, act (i, a)

lemma mem_actP {act : ι × Fin s → Prop} {i : ι} : i ∈ actP act ↔ ∃ a, act (i, a) := by
  unfold actP
  exact mem_filter.trans ⟨And.right, fun h => ⟨mem_univ _, h⟩⟩

/-- The empty state. -/
def st0 (s : ℕ) : ι → St s := fun _ => (none, fun _ => 0)

omit [Fintype ι] in
lemma st0_ok (i : ι) : okS G act h (st0 s) i := fun _ =>
  ⟨fun hc => absurd hc (by simp [Ch, st0]), fun hc => absurd hc (by simp [lev, st0])⟩

omit [Fintype ι] in
lemma co_zero_of {i : ι} (h1 : (S i).1 = none) (h2 : ∀ a, lev S (i, a) = 0) (k : ℕ) :
    co G h S i k = 0 := by
  have c : ∀ a, ¬ Ch S (i, a) := fun a => by simp [Ch, h1]
  unfold co
  split_ifs
  · simp [nT, h1]
  · simp [nZ, h2]
  · rw [nX, filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
    rintro a - ⟨p, -⟩
    rw [h2] at p
    omega
  · rw [nY, filter_eq_empty_iff.2, card_empty, Nat.cast_zero, neg_zero]
    rintro a - ⟨p, -⟩
    exact c a p

omit [Fintype ι] in
lemma pot_zero_of {i : ι} (h1 : (S i).1 = none) (h2 : ∀ a, lev S (i, a) = 0) :
    potS G h S M i = 0 := by
  simp [potS, co_zero_of h1 h2]

/-- A bound for the potential of one part. -/
def potMax (s h M : ℕ) : ℕ := (2 * h + 1 + 1) * ((M + 1) ^ (2 * h + 1) * s)

lemma pot_sum_le (hs : 0 < s) (ok : ∀ i, okS G act h S i) :
    ∑ i, potS G h S M i ≤ potMax s h M * (actP act).card := by
  have h1 : ∀ i, i ∉ actP act → potS G h S M i = 0 := by
    intro i hi
    have hn : ∀ a, ¬ act (i, a) := fun a ha => hi (mem_filter.2 ⟨mem_univ _, a, ha⟩)
    refine pot_zero_of ?_ fun a => ?_
    · by_contra hc
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hc
      exact hn a ((ok i a).1 ha).1
    · by_contra hc
      exact hn a ((ok i a).2 (Nat.pos_of_ne_zero hc)).1
  have h2 : ∀ i, potS G h S M i ≤ potMax s h M := by
    intro i
    unfold potS potMax
    refine (sum_le_card_nsmul _ _ (((M + 1) ^ (2 * h + 1) * s : ℕ) : ℤ) fun k _ => ?_).trans ?_
    · push_cast
      have a1 : co G h S i k ≤ s := (le_abs_self _).trans (co_abs_le hs i k)
      have a2 : ((M : ℤ) + 1) ^ (2 * h + 1 - k) ≤ ((M : ℤ) + 1) ^ (2 * h + 1) :=
        pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
      have a3 : (0 : ℤ) ≤ ((M : ℤ) + 1) ^ (2 * h + 1 - k) := by positivity
      exact (mul_le_mul_of_nonneg_left a1 a3).trans (mul_le_mul_of_nonneg_right a2 (by positivity))
    · rw [card_range, nsmul_eq_mul]
      push_cast
      exact le_rfl
  rw [← sum_subset (subset_univ (actP act)) fun i _ hi => h1 i hi, mul_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => h2 i

/-! ### Consequences of having no move -/

/-- The centers up to level `j`. -/
def ZX (S : ι → St s) (j : ℕ) (a : ι × Fin s) : Prop := 0 < lev S a ∧ lev S a ≤ j

/-- The leaves up to level `j`. -/
def ZY (G : SimpleGraph (ι × Fin s)) (S : ι → St s) (j : ℕ) (a : ι × Fin s) : Prop :=
  Ch S a ∧ ∃ z, G.Adj a z ∧ ZX S j z

section Use
variable (hG : Parted G) (hM : ∀ i, 2 * s * (ballF (pg G) 3 i).card ≤ M)
  (ok : ∀ i, okS G act h S i) {E : Finset ι} (hE : (starOpt G act h M col).enabled S = E)
include hG hM ok hE

lemma center_leaf {x : ι × Fin s} (hx : 0 < lev S x) (hi : x.1 ∉ E) : ∃ b, G.Adj x b ∧ Ch S b := by
  by_contra hc
  push Not at hc
  apply hi
  rw [← hE]
  by_cases hs : Sup G S (lev S x) x.1
  · exact enabled_enter hG hM ok hx hs hc
  · exact enabled_drop hG hM ok hx hs

lemma dominated {x : ι × Fin s} (ax : act x) {j : ℕ} (hj : 0 < j) (hj' : j ≤ h) (hi : x.1 ∉ E)
    (hs : Sup G S j x.1) : ∃ z, G.Adj x z ∧ (ZX S j z ∨ ZY G S j z) := by
  by_contra hc
  push Not at hc
  by_cases h1 : lev S x = 0 ∨ j < lev S x
  · apply hi
    rw [← hE]
    exact enabled_new hG hM ok ax hj hj' h1 hs (fun b e p => (hc b e).1 p)
      fun y e cy z e' p => (hc y e).2 ⟨cy, z, e', p⟩
  · push Not at h1
    have hp := Nat.pos_of_ne_zero h1.1
    obtain ⟨b, e, cb⟩ := center_leaf hG hM ok hE hp hi
    exact (hc b e).2 ⟨cb, x, e.symm, hp, h1.2⟩

omit [Fintype ι] hG hM hE in
lemma center_unique {y z z' : ι × Fin s} (hy : Ch S y) (e : G.Adj y z) (e' : G.Adj y z')
    (p : 0 < lev S z) (p' : 0 < lev S z') : z = z' := ((ok y.1 y.2).1 hy).2.2.2 z z' e e' p p'

lemma card_centers (j : ℕ) : (univ.filter (ZX S j)).card ≤
    (univ.filter (ZY G S j)).card + s * E.card := by
  have h1 : univ.filter (ZX S j) ⊆ ((univ.filter (ZX S j)).filter fun a => a.1 ∉ E) ∪
      (E ×ˢ (univ : Finset (Fin s))) := by
    intro a ha
    by_cases hi : a.1 ∈ E
    · exact mem_union_right _ (mem_product.2 ⟨hi, mem_univ _⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨ha, hi⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_univ, Fintype.card_fin, mul_comm s]
  refine Nat.add_le_add_right ?_ _
  have hc : ∀ x : ι × Fin s, ∃ b, ZX S j x → x.1 ∉ E → G.Adj x b ∧ Ch S b := fun x => by
    by_cases hx : ZX S j x ∧ x.1 ∉ E
    · obtain ⟨b, hb⟩ := center_leaf hG hM ok hE hx.1.1 hx.2
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨x, fun a b => absurd ⟨a, b⟩ hx⟩
  choose g hg using hc
  refine card_le_card_of_injOn g (fun x hx => ?_) fun x hx y hy e => ?_
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨a, b⟩ := hg x hx.1 hx.2
    exact ⟨b, x, a.symm, hx.1⟩
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    obtain ⟨a, b⟩ := hg x hx.1 hx.2
    obtain ⟨a', b'⟩ := hg y hy.1 hy.2
    rw [← e] at a'
    exact center_unique ok b a.symm a'.symm hx.1.1 hy.1.1

lemma card_missing {D : ℕ} (hD : ∀ a, (univ.filter (G.Adj a)).card ≤ D) {j : ℕ} (hj : 0 < j)
    (hj' : j ≤ h) : ((actP act).filter fun i => (S i).1 = none).card ≤
      D * ((univ.filter (ZX S j)).card + (univ.filter (ZY G S j)).card) + E.card := by
  have sub : ((actP act).filter fun i => (S i).1 = none) ⊆
      ((univ.filter (ZX S j) ∪ univ.filter (ZY G S j)).biUnion
        fun z => (univ.filter (G.Adj z)).image Prod.fst) ∪ E := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.1 hi
    obtain ⟨-, a, ha⟩ := mem_filter.1 hi
    by_cases hiE : i ∈ E
    · exact mem_union_right _ hiE
    obtain ⟨z, e, hz⟩ := dominated hG hM ok hE (x := (i, a)) ha hj hj' hiE fun b hb => by
      simp [Ch, hn] at hb
    refine mem_union_left _ (mem_biUnion.2 ⟨z, ?_, mem_image.2 ⟨(i, a), by simpa using e.symm, rfl⟩⟩)
    simpa using hz
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  refine (card_biUnion_le_card_mul _ _ D fun z _ => card_image_le.trans (hD z)).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (card_union_le _ _)

/-- A leaf whose part is dominated. -/
def Good (G : SimpleGraph (ι × Fin s)) (act : ι × Fin s → Prop) (S : ι → St s) (j : ℕ)
    (a : ι × Fin s) : Prop :=
  ZY G S j a ∧ ∀ b, act (a.1, b) → ∃ z, G.Adj (a.1, b) z ∧ (ZX S j z ∨ ZY G S j z)

lemma card_not_good {j : ℕ} (hj : 0 < j) (hj' : j ≤ h) :
    (univ.filter (ZY G S j)).card ≤ (univ.filter (Good G act S j)).card +
      (univ.filter (Lf G S j)).card + E.card := by
  have sub : univ.filter (ZY G S j) ⊆ univ.filter (Good G act S j) ∪ univ.filter (Lf G S j) ∪
      (univ.filter fun a => Ch S a ∧ a.1 ∈ E) := by
    intro a ha
    have ha := (mem_filter.1 ha).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hi : a.1 ∈ E
    · exact .inr ⟨ha.1, hi⟩
    obtain ⟨ca, z, e, p, q⟩ := ha
    by_cases hz : lev S z = j
    · exact .inl (.inr ⟨ca, z, e, hz⟩)
    refine .inl (.inl ⟨⟨ca, z, e, p, q⟩, fun b hb => ?_⟩)
    refine dominated hG hM ok hE (x := (a.1, b)) hb hj hj' hi fun c hc => ?_
    have : c = a.2 := Option.some.inj (hc.symm.trans ca)
    rw [this]
    exact ⟨z, e, p, by omega⟩
  have last : (univ.filter fun a => Ch S a ∧ a.1 ∈ E).card ≤ E.card := by
    refine card_le_card_of_injOn Prod.fst (fun a ha => ?_) fun a ha b hb e => ?_
    · simpa using (by simpa using ha : Ch S a ∧ a.1 ∈ E).2
    · have ha : Ch S a := (by simpa using ha : Ch S a ∧ a.1 ∈ E).1
      have hb : Ch S b := (by simpa using hb : Ch S b ∧ b.1 ∈ E).1
      refine Prod.ext e (Option.some.inj (ha.symm.trans ?_))
      rw [show a.1 = b.1 from e]
      exact hb
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_union_le _ _) last

end Use

omit [Fintype ι] in
lemma ch_part_unique {a b : ι × Fin s} (ha : Ch S a) (hb : Ch S b) (e : a.1 = b.1) : a = b := by
  refine Prod.ext e (Option.some.inj (ha.symm.trans ?_))
  rw [e]
  exact hb

/-- The leaves on all levels together are at most the active parts. -/
lemma sum_levels (ok : ∀ i, okS G act h S i) :
    ∑ j : Fin h, (univ.filter (Lf G S (j + 1))).card ≤ (actP act).card := by
  rw [← card_biUnion]
  · refine card_le_card_of_injOn Prod.fst (fun a ha => ?_) fun a ha b hb e => ?_
    · simp only [coe_biUnion, coe_filter, mem_univ, true_and, Set.mem_iUnion] at ha
      obtain ⟨j, -, hc, -⟩ := ha
      exact mem_filter.2 ⟨mem_univ _, a.2, ((ok a.1 a.2).1 hc).1⟩
    · simp only [coe_biUnion, coe_filter, mem_univ, true_and, Set.mem_iUnion] at ha hb
      obtain ⟨j, -, hc, -⟩ := ha
      obtain ⟨j', -, hc', -⟩ := hb
      exact ch_part_unique hc hc' e
  · intro j _ j' _ hne
    refine disjoint_left.2 fun a ha hb => hne ?_
    obtain ⟨hc, z, e, p⟩ := (mem_filter.1 ha).2
    obtain ⟨-, z', e', p'⟩ := (mem_filter.1 hb).2
    have := center_unique ok hc e e' (by omega) (by omega)
    rw [this, p'] at p
    exact Fin.ext (by omega)

/-! ### Integer weights -/

/-- The positive maxima of a weight in the parts. -/
def top (w : ι × Fin s → ℕ) (a : ι × Fin s) : Prop := 0 < w a ∧ ∀ b, w (a.1, b) ≤ w a

/-- The number of neighbors among the centers and leaves. -/
def nb (G : SimpleGraph (ι × Fin s)) (S : ι → St s) (j : ℕ) (a : ι × Fin s) : ℕ :=
  (univ.filter fun z => G.Adj a z ∧ (ZX S j z ∨ ZY G S j z)).card

/-- The reduced weight. -/
def red (G : SimpleGraph (ι × Fin s)) (S : ι → St s) (j : ℕ) (w : ι × Fin s → ℕ)
    (a : ι × Fin s) : ℕ := w a - nb G S j a

/-- A choice of at most one vertex in every part, all of positive weight and no two adjacent. -/
def Pit {W : Type} [Zero W] [LT W] (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → W)
    (R : ι → Option (Fin s)) : Prop :=
  ∀ a : ι × Fin s, R a.1 = some a.2 → 0 < w a ∧ ∀ b, G.Adj a b → R b.1 ≠ some b.2

/-- The weight of the chosen vertex of a part. -/
def val {W : Type} [Zero W] (w : ι × Fin s → W) (R : ι → Option (Fin s)) (i : ι) : W :=
  match R i with
  | none => 0
  | some a => w (i, a)

omit [Fintype ι] in
lemma val_some {W : Type} [Zero W] {w : ι × Fin s → W} {R : ι → Option (Fin s)} {i : ι} {a : Fin s}
    (e : R i = some a) : val w R i = w (i, a) := by simp [val, e]

omit [Fintype ι] in
lemma val_none {W : Type} [Zero W] {w : ι × Fin s → W} {R : ι → Option (Fin s)} {i : ι}
    (e : R i = none) : val w R i = 0 := by simp [val, e]

lemma val_sum {w : ι × Fin s → ℕ} (R : ι → Option (Fin s)) :
    ∑ i, val w R i = ∑ a ∈ univ.filter (fun a : ι × Fin s => R a.1 = some a.2), w a := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rcases e : R i with _ | a
  · simp [val_none e, e]
  · simp [val_some e, e]

section Weight
variable {w : ι × Fin s → ℕ} (ok : ∀ i, okS G (top w) h S i) {j : ℕ}
include ok

lemma nb_leaf {y : ι × Fin s} (hy : ZY G S j y) : nb G S j y = 1 := by
  obtain ⟨cy, z, e, hz⟩ := hy
  rw [nb, card_eq_one]
  refine ⟨z, ?_⟩
  ext z'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨e', p | p⟩
    · exact center_unique ok cy e' e p.1 hz.1
    · exact absurd p.1 (((ok y.1 y.2).1 cy).2.2.1 z' e')
  · rintro rfl
    exact ⟨e, .inl hz⟩

lemma leaves_le_loss :
    (univ.filter (ZY G S j)).card + ∑ a, red G S j w a ≤ ∑ a, w a := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  split_ifs with ha
  · have h1 := nb_leaf ok ha
    have h2 := ((ok a.1 a.2).1 ha.1).1.1
    unfold red
    rw [h1]
    have h2 : 0 < w a := h2
    omega
  · rw [zero_add]
    exact Nat.sub_le _ _

omit ok in
lemma loss_le {D : ℕ} (hD : ∀ a, (univ.filter (G.Adj a)).card ≤ D) :
    ∑ a, w a ≤ ∑ a, red G S j w a +
      D * ((univ.filter (ZX S j)).card + (univ.filter (ZY G S j)).card) := by
  have h1 : ∑ a, w a ≤ ∑ a, red G S j w a + ∑ a, nb G S j a := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => by unfold red; omega
  refine h1.trans (Nat.add_le_add_left ?_ _)
  have h2 : ∑ a, nb G S j a = ∑ z ∈ univ.filter (ZX S j) ∪ univ.filter (ZY G S j),
      (univ.filter (G.Adj z)).card := by
    simp only [nb, card_filter]
    rw [sum_comm, ← filter_or, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · simp [hz, G.adj_comm]
    · simp [hz]
  rw [h2]
  refine (sum_le_card_nsmul _ _ D fun z _ => hD z).trans ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (card_union_le _ _)

/-- **Reversal of a reduction.** `R` arises from a transversal `I` for the reduced weight by putting
back good leaves. All good leaves are then chosen or have a chosen neighbor, except in the parts of a
set `F`. -/
lemma reverse {I R : ι → Option (Fin s)} (hI : Pit G (red G S j w) I)
    (hR : ∀ i, R i = I i ∨ ∃ a, Good G (top w) S j (i, a) ∧ R i = some a)
    (ind : ∀ a b : ι × Fin s, G.Adj a b → R a.1 = some a.2 → R b.1 ≠ some b.2) {F : Finset ι}
    (hF : ∀ y, Good G (top w) S j y → y.1 ∉ F → R y.1 ≠ some y.2 →
      ∃ b, G.Adj y b ∧ R b.1 = some b.2) :
    Pit G w R ∧ ∑ i, val (red G S j w) I i + (univ.filter (Good G (top w) S j)).card ≤
      ∑ i, val w R i + F.card := by
  have pos : ∀ a : ι × Fin s, R a.1 = some a.2 → 0 < w a ∧ w a = red G S j w a + nb G S j a := by
    intro a ha
    rcases hR a.1 with e | ⟨b, hb, e⟩
    · have := (hI a (e ▸ ha)).1
      unfold red at this ⊢
      omega
    · have hba : (a.1, b) = a := Prod.ext rfl (Option.some.inj (e.symm.trans ha))
      rw [hba] at hb
      have h1 := nb_leaf ok hb.1
      have h2 : 0 < w a := ((ok a.1 a.2).1 hb.1.1).1.1
      unfold red
      omega
  refine ⟨fun a ha => ⟨(pos a ha).1, fun b e => ind a b e ha⟩, ?_⟩
  have h1 : ∑ i, val (red G S j w) I i ≤ ∑ i, val (red G S j w) R i := by
    refine sum_le_sum fun i _ => ?_
    rcases hR i with e | ⟨y, hy, e⟩
    · simp only [val, e]; exact le_rfl
    · rw [val_some e]
      rcases e' : I i with _ | v
      · rw [val_none e']; exact Nat.zero_le _
      · rw [val_some e']
        have h2 := nb_leaf ok hy.1
        have ty : top w (i, y) := ((ok i y).1 hy.1.1).1
        have h3 := ty.2 v
        unfold red
        rw [h2]
        by_cases hv : top w (i, v)
        · obtain ⟨z, ez, hz⟩ := hy.2 v hv
          have : 0 < nb G S j (i, v) := card_pos.2 ⟨z, by simpa using ⟨ez, hz⟩⟩
          have h3 : w (i, v) ≤ w (i, y) := h3
          omega
        · have h3 : w (i, v) ≤ w (i, y) := h3
          have : w (i, v) ≠ w (i, y) := fun e => hv ⟨e ▸ ty.1, fun b => e ▸ ty.2 b⟩
          omega
  have h2 : ∑ i, val w R i = ∑ i, val (red G S j w) R i +
      ∑ a ∈ univ.filter (fun a : ι × Fin s => R a.1 = some a.2), nb G S j a := by
    rw [val_sum, val_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => (pos a (mem_filter.1 ha).2).2
  have h3 : (univ.filter (Good G (top w) S j)).card ≤
      ∑ a ∈ univ.filter (fun a : ι × Fin s => R a.1 = some a.2), nb G S j a + F.card := by
    have sub : univ.filter (Good G (top w) S j) ⊆
        ((univ.filter (Good G (top w) S j)).filter fun y => y.1 ∉ F) ∪
        ((univ.filter (Good G (top w) S j)).filter fun y => y.1 ∈ F) := by
      intro y hy
      by_cases hi : y.1 ∈ F
      · exact mem_union_right _ (mem_filter.2 ⟨hy, hi⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hy, hi⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · simp only [nb]
      rw [← card_sigma]
      have hc : ∀ y : ι × Fin s, ∃ p : (_ : ι × Fin s) × (ι × Fin s),
          Good G (top w) S j y → y.1 ∉ F → (R p.1.1 = some p.1.2 ∧ G.Adj p.1 p.2) ∧
            ((p.1 = y ∧ ZX S j p.2) ∨ p.2 = y) := by
        intro y
        by_cases hy : Good G (top w) S j y ∧ y.1 ∉ F
        · by_cases hc : R y.1 = some y.2
          · obtain ⟨-, z, e, hz⟩ := hy.1.1
            exact ⟨⟨y, z⟩, fun _ _ => ⟨⟨hc, e⟩, .inl ⟨rfl, hz⟩⟩⟩
          · obtain ⟨b, e, hb⟩ := hF y hy.1 hy.2 hc
            exact ⟨⟨b, y⟩, fun _ _ => ⟨⟨hb, e.symm⟩, .inr rfl⟩⟩
        · exact ⟨⟨y, y⟩, fun a b => absurd ⟨a, b⟩ hy⟩
      choose g hg using hc
      have nXY : ∀ z, ZX S j z → ¬ ZY G S j z := fun z hz hz' => by
        have h5 := ((ok z.1 z.2).1 hz'.1).2.1
        have h6 : 0 < lev S z := hz.1
        rw [show lev S z = 0 from h5] at h6
        exact absurd h6 (lt_irrefl _)
      refine card_le_card_of_injOn g (fun y hy => ?_) fun y hy y' hy' e => ?_
      · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
        obtain ⟨⟨a, b⟩, c⟩ := hg y hy.1 hy.2
        refine mem_coe.2 (mem_sigma.2 ⟨by simpa using a, ?_⟩)
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨b, ?_⟩
        rcases c with c | c
        · exact .inl c.2
        · rw [c]; exact .inr hy.1.1
      · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
        obtain ⟨-, c⟩ := hg y hy.1 hy.2
        obtain ⟨-, c'⟩ := hg y' hy'.1 hy'.2
        rw [← e] at c'
        rcases c with c | c <;> rcases c' with c' | c'
        · exact c.1.symm.trans c'.1
        · exact absurd (by rw [c']; exact hy'.1.1) (nXY _ c.2)
        · exact absurd (by rw [c]; exact hy.1.1) (nXY _ c'.2)
        · exact c.symm.trans c'
    · refine card_le_card_of_injOn Prod.fst (fun a ha => ?_) fun a ha b hb e => ?_
      · simpa using (mem_filter.1 (mem_coe.1 ha)).2
      · have ha := (mem_filter.1 (mem_filter.1 (mem_coe.1 ha)).1).2
        have hb := (mem_filter.1 (mem_filter.1 (mem_coe.1 hb)).1).2
        exact ch_part_unique ha.1.1 hb.1.1 e
  omega

/-- The transversal of the search itself, when few active parts are not represented. -/
lemma terminal {K : ℕ} (hK : ∀ a, w a ≤ K) :
    Pit G w (fun i => (S i).1) ∧ ∑ a, w a ≤ s * (∑ i, val w (fun i => (S i).1) i +
      K * ((actP (top w)).filter fun i => (S i).1 = none).card) := by
  constructor
  · intro a ha
    obtain ⟨o1, -, o3, -⟩ := (ok a.1 a.2).1 ha
    exact ⟨o1.1, o3⟩
  have e0 : (actP (top w)).filter (fun i => (S i).1 = none) =
      univ.filter fun i => i ∈ actP (top w) ∧ (S i).1 = none := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
  rw [e0, Fintype.sum_prod_type, card_filter, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (sum_le_card_nsmul univ (fun a => w (i, a)) _ ?_).trans 
    (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  intro a _
  rcases e : (S i).1 with _ | b
  · by_cases hw : ∃ a, 0 < w (i, a)
    · obtain ⟨a', ha'⟩ := hw
      have hs : (univ : Finset (Fin s)).Nonempty := ⟨a', mem_univ _⟩
      obtain ⟨m, -, hm⟩ := exists_max_image univ (fun a => w (i, a)) hs
      have : i ∈ actP (top w) := mem_filter.2 ⟨mem_univ _, m, ha'.trans_le (hm a' (mem_univ _)),
        fun b => hm b (mem_univ _)⟩
      rw [ite_eq_left ⟨this, rfl⟩]
      simpa using (hK (i, a)).trans (Nat.le_add_left _ _)
    · push Not at hw
      exact (hw a).trans (Nat.zero_le _)
  · have tb : top w (i, b) := ((ok i b).1 e).1
    have : val w (fun i => (S i).1) i = w (i, b) := val_some e
    rw [this]
    exact (tb.2 a).trans (Nat.le_add_right _ _)

end Weight
end
end StrongColorability
