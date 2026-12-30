/-
The link system on the outside vertices: heavy pairs, the shadow graph `Γ`, active supports,
Lemmas 3 and 4, and the counting lemmas used later.
-/
import Conjectures.GtzExpansionMatching.Lower
import Conjectures.GtzExpansionMatching.Cliques

namespace GtzExpansionMatching

open Finset

variable {W : Type} [Fintype W] [DecidableEq W] {s : ℕ}

/-! ### Counting lemmas -/

omit [Fintype W] in
lemma sum_card_filter_mem (D : Finset W) (F : Finset (Finset W)) (j : ℕ)
    (hF : ∀ e ∈ F, e.card = j) :
    ∑ v ∈ D, (F.filter fun e => v ∈ e).card ≤ j * F.card := by
  have h : ∑ v ∈ D, (F.filter fun e => v ∈ e).card = ∑ e ∈ F, (D.filter fun v => v ∈ e).card := by
    simp only [card_filter]
    exact sum_comm
  rw [h, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun e he => ?_
  rw [← hF e he]
  exact card_le_card fun v hv => (mem_filter.1 hv).2

/-- Sets each containing one of the ordered pairs in `P`. -/
lemma card_le_pairs (F : Finset (Finset W)) (j : ℕ) (hF : ∀ e ∈ F, e.card = j)
    (P : Finset (W × W)) (h : ∀ e ∈ F, ∃ p ∈ P, p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2) :
    F.card ≤ P.card * Fintype.card W ^ (j - 2) := by
  have h1 : F ⊆ P.biUnion fun p => F.filter fun e => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset W) ⊆ e := by
    intro e he
    obtain ⟨p, hp, h1, h2, h3⟩ := h e he
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨he, h3, by simp [insert_subset_iff, h1, h2]⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun p _ => ?_)
  by_cases hp : p.1 = p.2
  · simp [hp]
  have := card_superset_le (F := F) (S := univ) (T := {p.1, p.2}) (j := j)
    (n := Fintype.card W) (fun f _ => subset_univ f) hF le_rfl
  rw [card_pair hp] at this
  exact (card_le_card fun e he => by
    rw [mem_filter] at he ⊢
    exact ⟨he.1, he.2.2⟩).trans this

omit [Fintype W] in
/-- Transversal sets are counted by products over index sets. -/
lemma card_transversal_le (D : Finset W) {q : ℕ} (f : W → Fin q) (j : ℕ) :
    ((D.powersetCard j).filter fun e : Finset W => Set.InjOn f (e : Set W)).card
      ≤ ∑ J ∈ (univ : Finset (Fin q)).powersetCard j,
          ∏ i ∈ J, (D.filter fun v => f v = i).card := by
  classical
  have h1 : ((D.powersetCard j).filter fun e : Finset W => Set.InjOn f (e : Set W))
      ⊆ ((univ : Finset (Fin q)).powersetCard j).biUnion fun J =>
        (J.pi fun i => D.filter fun v => f v = i).image fun g =>
          J.attach.image fun i => g i.1 i.2 := by
    intro e he
    rw [mem_filter, mem_powersetCard] at he
    obtain ⟨⟨heD, hec⟩, hinj⟩ := he
    refine mem_biUnion.2 ⟨e.image f, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_image_of_injOn hinj, hec]
    have hg : ∀ i ∈ e.image f, ∃ v ∈ e, f v = i := fun i hi => mem_image.1 hi
    choose g hg1 hg2 using hg
    refine mem_image.2 ⟨g, mem_pi.2 fun i hi => mem_filter.2 ⟨heD (hg1 i hi), hg2 i hi⟩, ?_⟩
    ext v
    rw [mem_image]
    constructor
    · rintro ⟨⟨i, hi⟩, -, rfl⟩
      exact hg1 i hi
    · intro hv
      have hi : f v ∈ e.image f := mem_image_of_mem _ hv
      exact ⟨⟨f v, hi⟩, mem_attach _ _, hinj (hg1 _ hi) hv (hg2 _ hi)⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun J _ => ?_))
  exact card_image_le.trans (card_pi _ _).le

omit [Fintype W] in
lemma card_transversal_le_maclaurin (D : Finset W) {q : ℕ} (f : W → Fin q) (j : ℕ) :
    (((D.powersetCard j).filter fun e : Finset W => Set.InjOn f (e : Set W)).card : ℝ)
      ≤ q.choose j * ((D.card : ℝ) / q) ^ j := by
  have h1 := (Nat.cast_le (α := ℝ)).2 (card_transversal_le D f j)
  push_cast at h1
  refine h1.trans ?_
  have h2 := maclaurin (fun i : Fin q => ((D.filter fun v => f v = i).card : ℝ))
    (fun _ => by positivity) j
  have h3 : ∑ i : Fin q, ((D.filter fun v => f v = i).card : ℝ) = D.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := f) (s := D) (t := univ)
      fun _ _ => mem_univ _).symm
  rwa [Fintype.card_fin, h3] at h2

/-! ### The link system -/

variable (r : ℕ) (L : Fin s → Finset (Finset W))

/-- `d(e)`, the number of links containing `e`. -/
def dg (e : Finset W) : ℕ := (univ.filter fun a => e ∈ L a).card

/-- The degree of `v` in the link `L a`. -/
def dv (a : Fin s) (v : W) : ℕ := ((L a).filter fun e => v ∈ e).card

/-- The weighted degree `w(v)`. -/
def wd (v : W) : ℕ := ∑ e ∈ (univ.powersetCard (r - 1)).filter (fun e => v ∈ e), dg L e

/-- The hyperedges `{a} ∪ e` with `e` in the link of `a`. -/
def hyper : Finset (Finset (Fin s ⊕ W)) :=
  univ.biUnion fun a => (L a).image fun e => insert (Sum.inl a) (e.map Function.Embedding.inr)

/-- The link `(r-2)`-graph of `v` in `L a`. -/
def lk1 (a : Fin s) (v : W) : Finset (Finset W) :=
  ((univ.erase v).powersetCard (r - 2)).filter fun T => insert v T ∈ L a

/-- The link `(r-3)`-graph of `{x, y}` in `L a`. -/
def lk2 (a : Fin s) (x y : W) : Finset (Finset W) :=
  ((univ \ {x, y}).powersetCard (r - 3)).filter fun T => insert x (insert y T) ∈ L a

/-- `{x, y}` is `a`-heavy (`M` is the number of vertices of `G^r`). -/
def Heavy (M : ℕ) (a : Fin s) (x y : W) : Prop :=
  if r = 3 then {x, y} ∈ L a else HasMatching (lk2 r L a x y) M

open scoped Classical in
/-- The `a` for which `{x, y}` is `a`-heavy. -/
noncomputable def heavySet (M : ℕ) (x y : W) : Finset (Fin s) :=
  univ.filter fun a => Heavy r L M a x y

lemma Heavy.symm {M : ℕ} {a : Fin s} {x y : W} (h : Heavy r L M a x y) : Heavy r L M a y x := by
  unfold Heavy at h ⊢
  split_ifs at h ⊢
  · rwa [pair_comm]
  · have : lk2 r L a y x = lk2 r L a x y := by
      unfold lk2
      rw [pair_comm]
      exact filter_congr fun T _ => by rw [insert_comm]
    rwa [this]

/-- The heavy 2-shadow `Γ`. -/
noncomputable def Γ (M K : ℕ) : SimpleGraph W where
  Adj x y := x ≠ y ∧ K ≤ (heavySet r L M x y).card
  symm.symm x y h := by
    refine ⟨h.1.symm, h.2.trans (card_le_card fun a ha => ?_)⟩
    classical
    rw [heavySet, mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- `E₂*`. -/
def E2 (K : ℕ) : Finset (Finset W) := (univ.powersetCard (r - 1)).filter fun e => K ≤ dg L e

open scoped Classical in
/-- `E₂'`: the members of `E₂*` that are cliques of `Γ`. -/
noncomputable def E2' (M K : ℕ) : Finset (Finset W) :=
  (E2 r L K).filter fun e => (Γ r L M K).IsClique (e : Set W)

open scoped Classical in
/-- The active support `C_a`. -/
noncomputable def supp (M : ℕ) (a : Fin s) : Finset W :=
  univ.filter fun v => HasMatching (lk1 r L a v) M

/-- The reduced link `L_a°`. -/
noncomputable def Lo (M : ℕ) (a : Fin s) : Finset (Finset W) :=
  (L a).filter fun e => e ⊆ supp r L M a

variable {r L}

lemma sum_dg (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) :
    ∑ e ∈ univ.powersetCard (r - 1), dg L e = ∑ a, (L a).card := by
  simp only [dg, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨hL a e h, h⟩⟩

lemma wd_eq (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) (v : W) : wd r L v = ∑ a, dv L a v := by
  simp only [wd, dg, card_filter, dv]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter, ← card_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hL a e h.1, h.2⟩, h.1⟩⟩

lemma dv_le (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) (a : Fin s) (v : W) :
    dv L a v ≤ (Fintype.card W - 1).choose (r - 2) := by
  have h1 : dv L a v ≤ ((univ.erase v).powersetCard (r - 2)).card := by
    refine card_le_card_of_injOn (fun e => e.erase v) (fun e he => ?_) fun e he f hf h => ?_
    · rw [mem_coe, mem_filter] at he
      rw [mem_coe, mem_powersetCard, card_erase_of_mem he.2, hL a e he.1]
      exact ⟨erase_subset_erase _ (subset_univ _), by omega⟩
    · rw [mem_coe, mem_filter] at he hf
      rw [← insert_erase he.2, ← insert_erase hf.2]
      exact congrArg _ h
  rwa [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ] at h1

/-- Few members of `L a` contain a pair which is not `a`-heavy. -/
lemma card_nonheavy (hr : 3 ≤ r) (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) (M : ℕ) (a : Fin s)
    (F : Finset (Finset W)) (hF : ∀ e ∈ F, e ∈ L a ∧
      ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ ¬Heavy r L M a x y) :
    F.card ≤ (r - 3) * M * Fintype.card W ^ (r - 2) := by
  classical
  set N := Fintype.card W with hN
  let B : W × W → Finset (Finset W) := fun p =>
    (L a).filter fun e => p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2 ∧ ¬Heavy r L M a p.1 p.2
  have h1 : F ⊆ univ.biUnion B := by
    intro e he
    obtain ⟨hae, x, hx, y, hy, hxy, hnh⟩ := hF e he
    exact mem_biUnion.2 ⟨(x, y), mem_univ _, mem_filter.2 ⟨hae, hx, hy, hxy, hnh⟩⟩
  have h2 : ∀ p : W × W, (B p).card ≤ (r - 3) * M * N ^ (r - 4) := by
    intro p
    rcases (B p).eq_empty_or_nonempty with h | ⟨e0, he0⟩
    · simp [h]
    obtain ⟨-, hx0, hy0, hxy, hnh⟩ := mem_filter.1 he0
    have hr3 : r ≠ 3 := by
      intro h
      obtain ⟨he, hx, hy, hxy, -⟩ := mem_filter.1 he0
      have : ({p.1, p.2} : Finset W) = e0 := by
        refine eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy]) ?_
        rw [hL a e0 he, card_pair hxy, h]
      exact hnh (by rw [Heavy, ite_eq_left h, this]; exact he)
    rw [Heavy, ite_eq_right hr3] at hnh
    obtain ⟨X, hX, hcov⟩ := exists_cover (F := lk2 r L a p.1 p.2) (j := r - 3) (m := M)
      (fun f hf => (mem_powersetCard.1 (mem_filter.1 hf).1).2.le) hnh
    have h3 : B p ⊆ (X.filter fun z => z ≠ p.1 ∧ z ≠ p.2).biUnion fun z =>
        (L a).filter fun e => ({p.1, p.2, z} : Finset W) ⊆ e := by
      intro e he
      obtain ⟨he1, hx, hy, -, -⟩ := mem_filter.1 he
      have hT : e \ {p.1, p.2} ∈ lk2 r L a p.1 p.2 := by
        have hsub : ({p.1, p.2} : Finset W) ⊆ e := by simp [insert_subset_iff, hx, hy]
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
          ?_⟩, ?_⟩
        · rw [card_sdiff_of_subset hsub, hL a e he1, card_pair hxy]; omega
        · have : insert p.1 (insert p.2 (e \ {p.1, p.2})) = e := by
            ext z
            simp only [mem_insert, mem_sdiff, mem_singleton]
            constructor
            · rintro (rfl | rfl | h)
              exacts [hx, hy, h.1]
            · intro hz
              by_cases h1 : z = p.1
              · exact Or.inl h1
              by_cases h2 : z = p.2
              · exact Or.inr (Or.inl h2)
              exact Or.inr (Or.inr ⟨hz, by simp [h1, h2]⟩)
          rw [this]; exact he1
      have hne : (e \ {p.1, p.2}).Nonempty := by
        rw [← card_pos, (mem_powersetCard.1 (mem_filter.1 hT).1).2]; omega
      obtain ⟨z, hz, hzX⟩ := not_disjoint_iff.1 (hcov _ hT hne)
      rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hz
      refine mem_biUnion.2 ⟨z, mem_filter.2 ⟨hzX, hz.2⟩, mem_filter.2 ⟨he1, ?_⟩⟩
      simp [insert_subset_iff, hx, hy, hz.1]
    refine (card_le_card h3).trans ((card_biUnion_le_card_mul _ _ (N ^ (r - 4))
      fun z hz => ?_).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hX)))
    have hz' := (mem_filter.1 hz).2
    have h4 := card_superset_le (F := L a) (S := univ) (T := {p.1, p.2, z}) (j := r - 1) (n := N)
      (fun f _ => subset_univ f) (hL a) le_rfl
    have h5 : ({p.1, p.2, z} : Finset W).card = 3 := by
      rw [card_insert_of_notMem, card_pair hz'.2.symm]
      simp [hxy, hz'.1.symm]
    rwa [h5, show r - 1 - 3 = r - 4 by omega] at h4
  have h3 : F.card ≤ N * N * ((r - 3) * M * N ^ (r - 4)) := by
    have := card_biUnion_le_card_mul univ B _ fun p _ => h2 p
    rw [card_univ, Fintype.card_prod] at this
    exact (card_le_card h1).trans this
  refine h3.trans ?_
  rcases Nat.lt_or_ge r 4 with h | h
  · have : r - 3 = 0 := by omega
    simp [this]
  have : N * N * N ^ (r - 4) = N ^ (r - 2) := by
    rw [show r - 2 = r - 4 + 1 + 1 by omega, pow_succ, pow_succ]; ring
  rw [← this]; exact le_of_eq (by ring)

/-- **Lemma 3 (1).** -/
theorem lemma3_shadow (hr : 3 ≤ r) (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) (M K : ℕ) :
    ((E2 r L K) \ (E2' r L M K)).card ≤ s * (r - 3) * M * Fintype.card W ^ (r - 2) := by
  classical
  let B : Fin s → Finset (Finset W) := fun a =>
    (L a).filter fun e => ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ ¬Heavy r L M a x y
  have h1 : E2 r L K \ E2' r L M K ⊆ univ.biUnion B := by
    intro e he
    rw [mem_sdiff, E2', mem_filter, not_and] at he
    have h2 := he.2 he.1
    rw [SimpleGraph.isClique_iff, Set.Pairwise] at h2
    push Not at h2
    obtain ⟨x, hx, y, hy, hxy, hn⟩ := h2
    have h3 : (heavySet r L M x y).card < K := not_le.1 fun h => hn ⟨hxy, h⟩
    have h4 := (mem_filter.1 he.1).2
    obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card (h3.trans_le h4)
    have hae : e ∈ L a := (mem_filter.1 ha).2
    have hnh : ¬Heavy r L M a x y := fun h => ha' (mem_filter.2 ⟨mem_univ _, h⟩)
    exact mem_biUnion.2 ⟨a, mem_univ _, mem_filter.2 ⟨hae, x, hx, y, hy, hxy, hnh⟩⟩
  have h2 := card_biUnion_le_card_mul univ B _ fun a _ =>
    card_nonheavy (r := r) (L := L) hr hL M a (B a) fun e he => mem_filter.1 he
  rw [card_univ, Fintype.card_fin] at h2
  exact (card_le_card h1).trans (h2.trans (le_of_eq (by ring)))

/-- A vertex outside the active support has small degree. -/
lemma dv_le_of_notMem_supp (hr : 3 ≤ r) (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) {M : ℕ}
    {a : Fin s} {v : W} (hv : v ∉ supp r L M a) :
    dv L a v ≤ (r - 2) * M * Fintype.card W ^ (r - 3) := by
  classical
  set N := Fintype.card W with hN
  have hm : ¬HasMatching (lk1 r L a v) M := fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)
  obtain ⟨X, hX, hcov⟩ := exists_cover (F := lk1 r L a v) (j := r - 2) (m := M)
    (fun f hf => (mem_powersetCard.1 (mem_filter.1 hf).1).2.le) hm
  have h3 : (L a).filter (fun e => v ∈ e) ⊆ (X.filter fun z => z ≠ v).biUnion fun z =>
      (L a).filter fun e => ({v, z} : Finset W) ⊆ e := by
    intro e he
    obtain ⟨he1, hve⟩ := mem_filter.1 he
    have hT : e.erase v ∈ lk1 r L a v := by
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), ?_⟩, ?_⟩
      · rw [card_erase_of_mem hve, hL a e he1]; omega
      · rw [insert_erase hve]; exact he1
    have hne : (e.erase v).Nonempty := by
      rw [← card_pos, (mem_powersetCard.1 (mem_filter.1 hT).1).2]; omega
    obtain ⟨z, hz, hzX⟩ := not_disjoint_iff.1 (hcov _ hT hne)
    rw [mem_erase] at hz
    refine mem_biUnion.2 ⟨z, mem_filter.2 ⟨hzX, hz.1⟩, mem_filter.2 ⟨he1, ?_⟩⟩
    simp [insert_subset_iff, hve, hz.2]
  refine (card_le_card h3).trans ((card_biUnion_le_card_mul _ _ (N ^ (r - 3))
    fun z hz => ?_).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hX)))
  have h4 := card_superset_le (F := L a) (S := univ) (T := {v, z}) (j := r - 1) (n := N)
    (fun f _ => subset_univ f) (hL a) le_rfl
  rwa [card_pair (mem_filter.1 hz).2.symm, show r - 1 - 2 = r - 3 by omega] at h4

/-- **Lemma 3 (2).** -/
theorem lemma3_support (hr : 3 ≤ r) (hL : ∀ a, ∀ e ∈ L a, e.card = r - 1) (M : ℕ) (a : Fin s) :
    (L a \ Lo r L M a).card ≤ (r - 2) * M * Fintype.card W ^ (r - 2) := by
  set N := Fintype.card W with hN
  have h1 : L a \ Lo r L M a ⊆ (univ.filter fun v => v ∉ supp r L M a).biUnion fun v =>
      (L a).filter fun e => v ∈ e := by
    intro e he
    rw [mem_sdiff, Lo, mem_filter, not_and] at he
    obtain ⟨v, hv, hn⟩ := not_subset.1 (he.2 he.1)
    exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hn⟩, mem_filter.2 ⟨he.1, hv⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ ((r - 2) * M * N ^ (r - 3))
    fun v hv => dv_le_of_notMem_supp hr hL (mem_filter.1 hv).2).trans ?_)
  refine (Nat.mul_le_mul_right _ (card_le_univ _)).trans (le_of_eq ?_)
  rw [← hN, show r - 2 = r - 3 + 1 by omega, pow_succ]; ring

/-! ### Embedding the expansion -/

/-- A heavy pair can be extended to a hyperedge avoiding a small set. -/
lemma Heavy.extend (hr : 3 ≤ r) {M : ℕ} {a : Fin s} {x y : W}
    (h : Heavy r L M a x y) (R : Finset (Fin s ⊕ W)) (hR : R.card + (r - 3) ≤ M) :
    ∃ T : Finset W, T.card = r - 3 ∧ Disjoint (T.map Function.Embedding.inr) R ∧
      insert x (insert y T) ∈ L a := by
  unfold Heavy at h
  split_ifs at h with h3
  · exact ⟨∅, by simp [h3], by simp, h⟩
  · have hRM : R.toRight.card < M := by
      have := R.card_toLeft_add_card_toRight
      omega
    obtain ⟨T, hT, hd⟩ := h.exists_disjoint hRM
    rw [lk2, mem_filter, mem_powersetCard] at hT
    refine ⟨T, hT.1.2, ?_, hT.2⟩
    rw [disjoint_left]
    intro z hz hzR
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    exact disjoint_left.1 hd hw (mem_toRight.2 hzR)

/-- A vertex of the active support can be extended to a member of the link avoiding a small
set. -/
lemma supp_extend (hr : 3 ≤ r) {M : ℕ} {a : Fin s} {v : W}
    (h : v ∈ supp r L M a) (R : Finset (Fin s ⊕ W)) (hR : R.card + (r - 2) ≤ M) :
    ∃ T : Finset W, T.card = r - 2 ∧ Disjoint (T.map Function.Embedding.inr) R ∧
      insert v T ∈ L a := by
  classical
  have hRM : R.toRight.card < M := by
    have := R.card_toLeft_add_card_toRight
    omega
  obtain ⟨T, hT, hd⟩ := (mem_filter.1 h).2.exists_disjoint hRM
  rw [lk1, mem_filter, mem_powersetCard] at hT
  refine ⟨T, hT.1.2, ?_, hT.2⟩
  rw [disjoint_left]
  intro z hz hzR
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
  exact disjoint_left.1 hd hw (mem_toRight.2 hzR)

omit [Fintype W] in
lemma mem_hyper {a : Fin s} {e : Finset W} (h : e ∈ L a) :
    insert (Sum.inl a) (e.map Function.Embedding.inr) ∈ hyper L :=
  mem_biUnion.2 ⟨a, mem_univ _, mem_image_of_mem _ h⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The common embedding step of Lemma 4 and of the end of the proof. The vertices of `U` go to
the link indices `α x`, the other vertices `x` to `β x`, and the edges in `Z` use the reserved
indices `az e`. -/
lemma embed (hr : 3 ≤ r) {K : ℕ} {U : Finset V} (hU : G.IsIndepSet U) (α : V → Fin s) (β : V → W)
    (hα : Set.InjOn α U) (hβ : ∀ x y, x ∉ U → y ∉ U → β x = β y → x = y)
    (Z : Finset G.edgeSet) (az : G.edgeSet → Fin s) (haz : Set.InjOn az Z)
    (hazα : ∀ e ∈ Z, ∀ x ∈ U, az e ≠ α x)
    (hUlink : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → β y ∈ supp r L (vexp G r) (α x))
    (hZ : ∀ e ∈ Z, ∀ x y, e.1 = s(x, y) → x ∉ U ∧ y ∉ U ∧ Heavy r L (vexp G r) (az e) (β x) (β y))
    (hrest : ∀ e ∉ Z, ∀ x y, e.1 = s(x, y) → x ∉ U → y ∉ U →
      K ≤ (heavySet r L (vexp G r) (β x) (β y)).card)
    (hK : U.card + Z.card + G.edgeFinset.card ≤ K) :
    HasExpansion G r (hyper L) := by
  classical
  set M := vexp G r with hM
  let φ : V ↪ Fin s ⊕ W := ⟨fun x => if x ∈ U then Sum.inl (α x) else Sum.inr (β x), by
    intro x y h
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp only [hx, hy, ite_true, ite_false] at h
    · exact hα hx hy (Sum.inl_injective h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact hβ x y hx hy (Sum.inr_injective h)⟩
  have hφU : ∀ x ∈ U, φ x = Sum.inl (α x) := fun x hx => ite_eq_left hx
  have hφn : ∀ x ∉ U, φ x = Sum.inr (β x) := fun x hx => ite_eq_right hx
  set A : Finset (Fin s ⊕ W) := univ.map Function.Embedding.inl with hA
  set P : G.edgeSet → Finset (Fin s ⊕ W) := fun e => if e ∈ Z then {Sum.inl (az e)} else ∅ with hP
  have hPZ : ∀ e ∈ Z, P e = {Sum.inl (az e)} := fun e he => ite_eq_left he
  have hPn : ∀ e ∉ Z, P e = ∅ := fun e he => ite_eq_right he
  have hAmem : ∀ a : Fin s, Sum.inl a ∈ A := fun a => mem_map_of_mem _ (mem_univ a)
  have hAr : ∀ (T : Finset W), (T.map Function.Embedding.inr) ∩ A = (∅ : Finset (Fin s ⊕ W)) := by
    intro T
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    intro z hz hzA
    obtain ⟨w, -, rfl⟩ := mem_map.1 hz
    obtain ⟨a, -, h⟩ := mem_map.1 hzA
    exact Sum.inl_ne_inr h
  refine greedy_expansion G hr φ A P ?_ ?_ ?_ ?_
  · intro e
    by_cases he : e ∈ Z
    · rw [hPZ e he, card_singleton]
    · rw [hPn e he]; simp
  · intro e e' h
    by_cases he : e ∈ Z
    · by_cases he' : e' ∈ Z
      · rw [hPZ e he, hPZ e' he', disjoint_singleton]
        exact fun h' => h (haz he he' (Sum.inl_injective h'))
      · rw [hPn e' he']; exact disjoint_empty_right _
    · rw [hPn e he]; exact disjoint_empty_left _
  · intro e x h
    by_cases he : e ∈ Z
    · rw [hPZ e he, mem_singleton] at h
      by_cases hx : x ∈ U
      · rw [hφU x hx] at h
        exact hazα e he x hx (Sum.inl_injective h).symm
      · rw [hφn x hx] at h
        exact Sum.inr_ne_inl h
    · rw [hPn e he] at h
      exact notMem_empty _ h
  intro e R _ _ hRc hRA
  have hcount : (R ∩ A).card < K := by
    have h1 : (univ.map φ ∩ A).card ≤ U.card := by
      refine (card_le_card (t := U.image fun x => Sum.inl (α x)) fun z hz => ?_).trans card_image_le
      rw [mem_inter, mem_map] at hz
      obtain ⟨⟨x, -, rfl⟩, hzA⟩ := hz
      by_cases hx : x ∈ U
      · exact mem_image.2 ⟨x, hx, (hφU x hx).symm⟩
      · obtain ⟨a, -, h⟩ := mem_map.1 hzA
        rw [hφn x hx] at h
        exact absurd h Sum.inl_ne_inr
    have h2 : (univ.biUnion P).card ≤ Z.card := by
      refine (card_le_card (t := Z.image fun e => Sum.inl (az e)) fun z hz => ?_).trans
        card_image_le
      obtain ⟨e', -, hz⟩ := mem_biUnion.1 hz
      by_cases he : e' ∈ Z
      · rw [hPZ e' he, mem_singleton] at hz
        exact mem_image.2 ⟨e', he, hz.symm⟩
      · rw [hPn e' he] at hz
        exact absurd hz (notMem_empty _)
    omega
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    have hxy : G.Adj x y := he
    have hmap : (s(x, y) : Sym2 V).toFinset.map φ = {φ x, φ y} := by
      rw [Sym2.toFinset_mk_eq, map_insert, map_singleton]
    by_cases heZ : (⟨s(x, y), he⟩ : G.edgeSet) ∈ Z
    · obtain ⟨hx, hy, hh⟩ := hZ _ heZ x y rfl
      have hPc : (P ⟨s(x, y), he⟩).card = 1 := by rw [hPZ _ heZ, card_singleton]
      rw [hPc] at hRc ⊢
      obtain ⟨T, hTc, hTd, hTL⟩ := hh.extend hr R (by omega)
      refine ⟨T.map Function.Embedding.inr, hTd, by rw [card_map, hTc]; omega,
        by rw [hAr]; simp, ?_⟩
      have : ({φ x, φ y} : Finset (Fin s ⊕ W)) ∪ P ⟨s(x, y), he⟩ ∪ T.map Function.Embedding.inr
          = insert (Sum.inl (az ⟨s(x, y), he⟩))
            ((insert (β x) (insert (β y) T)).map Function.Embedding.inr) := by
        rw [hPZ _ heZ, hφn x hx, hφn y hy, map_insert, map_insert]
        ext z
        simp only [mem_union, mem_insert, mem_singleton, Function.Embedding.inr_apply]
        tauto
      rw [hmap, this]
      exact mem_hyper hTL
    have hP0 : P ⟨s(x, y), he⟩ = ∅ := hPn _ heZ
    rw [hP0, card_empty] at hRc ⊢
    simp only [Nat.sub_zero, union_empty] at hRc ⊢
    -- the case of an edge meeting `U`
    have side : ∀ x y : V, G.Adj x y → x ∈ U → ∃ T : Finset (Fin s ⊕ W), Disjoint T R ∧
        T.card = r - 2 ∧ (T ∩ A).card ≤ 1 ∧ {φ x, φ y} ∪ T ∈ hyper L := by
      intro x y hxy hx
      have hy : y ∉ U := fun hy => hU hx hy hxy.ne hxy
      obtain ⟨T, hTc, hTd, hTL⟩ := supp_extend hr (hUlink x hx y hy hxy) R hRc
      refine ⟨T.map Function.Embedding.inr, hTd, by rw [card_map, hTc], by rw [hAr]; simp, ?_⟩
      have : ({φ x, φ y} : Finset (Fin s ⊕ W)) ∪ T.map Function.Embedding.inr
          = insert (Sum.inl (α x)) ((insert (β y) T).map Function.Embedding.inr) := by
        rw [hφU x hx, hφn y hy, map_insert]
        ext z
        simp only [mem_union, mem_insert, mem_singleton, Function.Embedding.inr_apply]
        tauto
      rw [this]
      exact mem_hyper hTL
    rw [hmap]
    by_cases hx : x ∈ U
    · exact side x y hxy hx
    by_cases hy : y ∈ U
    · rw [pair_comm]; exact side y x hxy.symm hy
    have hK' := hrest _ heZ x y rfl hx hy
    obtain ⟨a, ha, haR⟩ : ∃ a ∈ heavySet r L M (β x) (β y), Sum.inl a ∉ R := by
      by_contra h
      push Not at h
      have : (heavySet r L M (β x) (β y)).map Function.Embedding.inl ⊆ R ∩ A := fun z hz => by
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hz
        exact mem_inter.2 ⟨h a ha, hAmem a⟩
      have := card_le_card this
      rw [card_map] at this
      omega
    obtain ⟨T, hTc, hTd, hTL⟩ := (mem_filter.1 ha).2.extend hr R (by omega)
    have haT : (Sum.inl a : Fin s ⊕ W) ∉ T.map Function.Embedding.inr := by simp
    refine ⟨insert (Sum.inl a) (T.map Function.Embedding.inr),
      disjoint_insert_left.2 ⟨haR, hTd⟩, by rw [card_insert_of_notMem haT, card_map, hTc]; omega,
      by rw [insert_inter_of_mem (hAmem a), hAr]; simp, ?_⟩
    have : ({φ x, φ y} : Finset (Fin s ⊕ W)) ∪ insert (Sum.inl a) (T.map Function.Embedding.inr)
        = insert (Sum.inl a)
          ((insert (β x) (insert (β y) T)).map Function.Embedding.inr) := by
      rw [hφn x hx, hφn y hy, map_insert, map_insert]
      ext z
      simp only [mem_union, mem_insert, mem_singleton, Function.Embedding.inr_apply]
      tauto
    rw [this]
    exact mem_hyper hTL

/-- **Lemma 4** (key embedding criterion): for every `u`-set `A_U` of link indices the graph
`Γ`, restricted to the common active support of `A_U`, has no complete `(k-1)`-partite subgraph
with parts of size `|V(G)|`. -/
theorem lemma4 (hr : 3 ≤ r) {k K : ℕ} {U : Finset V} (hU : G.IsIndepSet U)
    (col : V → Fin (k - 1)) (hcol : ProperOff G U col)
    (hfree : ¬HasExpansion G r (hyper L)) (hK : Fintype.card V + G.edgeFinset.card ≤ K)
    (A_U : Finset (Fin s)) (hA : A_U.card = U.card) (Wp : Fin (k - 1) → Finset W)
    (hW : ∀ i, (Wp i).card = Fintype.card V)
    (hS : ∀ i, ∀ x ∈ Wp i, ∀ a ∈ A_U, x ∈ supp r L (vexp G r) a)
    (hadj : ∀ i j, i ≠ j → ∀ x ∈ Wp i, ∀ y ∈ Wp j, (Γ r L (vexp G r) K).Adj x y)
    (hUne : U.Nonempty) : False := by
  classical
  have enum : ∀ i, Fin (Fintype.card V) ≃ Wp i := fun i => (equivFinOfCardEq (hW i)).symm
  let ι := Fintype.equivFin V
  have eU : U ≃ A_U := equivOfCardEq hA.symm
  have hsne : Nonempty (Fin s) := by
    obtain ⟨u, hu⟩ := hUne
    exact ⟨eU ⟨u, hu⟩⟩
  obtain ⟨a0⟩ := hsne
  let α : V → Fin s := fun x => if h : x ∈ U then eU ⟨x, h⟩ else a0
  let β : V → W := fun x => enum (col x) (ι x)
  have hαA : ∀ x ∈ U, α x ∈ A_U := fun x hx => by
    simp only [α, dite_eq_left hx]; exact (eU _).2
  have hβW : ∀ x, β x ∈ Wp (col x) := fun x => (enum (col x) (ι x)).2
  have hadjβ : ∀ x y, x ∉ U → y ∉ U → G.Adj x y → (Γ r L (vexp G r) K).Adj (β x) (β y) :=
    fun x y hx hy h => hadj _ _ (hcol x y hx hy h) _ (hβW x) _ (hβW y)
  apply hfree
  refine embed (K := K) (β := β) hr hU α (hα := ?_) (hβ := ?_) (Z := ∅) (az := fun _ => a0)
    (by simp) (by simp) (fun x hx y _ _ => hS _ _ (hβW y) _ (hαA x hx)) (by simp) ?_ ?_
  · intro x hx y hy h
    simp only [α, dite_eq_left (mem_coe.1 hx), dite_eq_left (mem_coe.1 hy)] at h
    exact congrArg Subtype.val (eU.injective (Subtype.ext h))
  · intro x y _ _ h
    have key : ∀ i j (h : i = j) (p q : Fin (Fintype.card V)),
        (enum i p : W) = enum j q → p = q := by
      intro i j h p q e
      subst h
      exact (enum i).injective (Subtype.ext e)
    by_cases hc : col x = col y
    · exact ι.injective (key _ _ hc _ _ h)
    · exact absurd h (hadj _ _ hc _ (hβW x) _ (hβW y)).ne
  · intro e _ x y hxy hx hy
    have h : G.Adj x y := by
      have := e.2
      rwa [hxy] at this
    exact (hadjβ x y hx hy h).2
  · have h1 := card_le_univ U
    rw [card_empty]
    omega

end GtzExpansionMatching
