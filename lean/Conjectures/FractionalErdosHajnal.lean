import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Tactic

/-!
# The fractional Erdős–Hajnal conjecture of Mohar and Wu is false

For all `s, t ≥ 1` and every `q` there is a finite graph `G` with fractional chromatic number
greater than `q` in which every `K_{s,t}`-free subgraph is `(s + 8)`-colourable
(`exists_graph_kst_free_colorable`).  The case `s = t = 2` gives ten colours for subgraphs
without a four-cycle (`exists_graph_c4_free_colorable`), so Conjecture 4 of Mohar and Wu fails
for every girth `g ≥ 5` (`not_moharWuConjecture`).  The case `g = 3` holds
(`moharWuConjecture_three`); `g = 4` is a theorem of Mohar and Wu that is not formalized here.

For a finite graph `F`, the statement "large fractional chromatic number forces an `F`-free
subgraph of large fractional chromatic number" implies that `F` is not bipartite
(`not_isBipartite_of_keepsFracChromatic`).  The converse is proved here only from the
hypothesis `SteinerOddGirth`, a qualitative consequence of Theorems 1.5 and 1.6 of
R. Steiner, arXiv:2608.02522 (an unrefereed preprint), which is **not** proved in this file.
-/

namespace FractionalErdosHajnal

open Finset SimpleGraph

/-! ### The fractional chromatic number -/

section Frac

variable {V : Type*}

open Classical in
/-- A fractional colouring: nonnegative weights on independent sets that give every vertex total
weight at least one. -/
def IsFracColoring [Fintype V] (G : SimpleGraph V) (w : Finset V → ℝ) : Prop :=
  (∀ I, 0 ≤ w I) ∧ (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
    ∀ v, 1 ≤ ∑ I with v ∈ I, w I

/-- The fractional chromatic number: the infimum of the total weight of a fractional
colouring. -/
noncomputable def fracChromaticNumber [Finite V] (G : SimpleGraph V) : ℝ :=
  letI := Fintype.ofFinite V
  sInf {r | ∃ w : Finset V → ℝ, IsFracColoring G w ∧ ∑ I, w I = r}

lemma fracChromaticNumber_eq [Fintype V] (G : SimpleGraph V) :
    fracChromaticNumber G = sInf {r | ∃ w : Finset V → ℝ, IsFracColoring G w ∧ ∑ I, w I = r} := by
  unfold fracChromaticNumber
  congr!

lemma exists_fracColoring_of_colorable [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (h : G.Colorable n) : ∃ w : Finset V → ℝ, IsFracColoring G w ∧ ∑ I, w I = n := by
  classical
  obtain ⟨c⟩ := h
  let cls : Fin n → Finset V := fun a => univ.filter fun v => c v = a
  let w : Finset V → ℝ := fun I => ∑ a, if cls a = I then 1 else 0
  have hw0 : ∀ I, 0 ≤ w I := fun I => sum_nonneg fun a _ => by split_ifs <;> norm_num
  refine ⟨w, ⟨hw0, fun I hI => ?_, fun v => ?_⟩, ?_⟩
  · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hI
    have haI : cls a = I := by
      by_contra hne
      exact ha (ite_eq_right hne)
    subst haI
    intro x hx y hy _ hadj
    simp only [cls, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact c.valid hadj (hx.trans hy.symm)
  · have hv : v ∈ cls (c v) := by simp [cls]
    have h1 : (1 : ℝ) ≤ w (cls (c v)) := by
      refine le_trans ?_ (single_le_sum (fun a _ => ?_) (mem_univ (c v)))
      · simp
      · split_ifs <;> norm_num
    exact h1.trans (single_le_sum (fun I _ => hw0 I) (by simpa using hv))
  · simp only [w]
    rw [sum_comm]
    simp

lemma bddBelow_weights [Fintype V] (G : SimpleGraph V) :
    BddBelow {r | ∃ w : Finset V → ℝ, IsFracColoring G w ∧ ∑ I, w I = r} :=
  ⟨0, fun _ ⟨_, hw, h⟩ => h ▸ sum_nonneg fun I _ => hw.1 I⟩

lemma fracChromaticNumber_le_of_colorable [Finite V] {G : SimpleGraph V} {n : ℕ}
    (h : G.Colorable n) : fracChromaticNumber G ≤ n := by
  have := Fintype.ofFinite V
  rw [fracChromaticNumber_eq]
  exact csInf_le (bddBelow_weights G) (exists_fracColoring_of_colorable h)

/-- Weighting bound: if every independent set has `μ`-weight at most `M`, then the fractional
chromatic number is at least the total weight divided by `M`. -/
lemma le_fracChromaticNumber [Fintype V] (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (M : ℝ) (hM : 0 < M) (h : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, μ v ≤ M) :
    (∑ v, μ v) / M ≤ fracChromaticNumber G := by
  classical
  rw [fracChromaticNumber_eq]
  have hcol : G.Colorable (Fintype.card V) := G.colorable_of_fintype
  have hne : {r | ∃ w : Finset V → ℝ, IsFracColoring G w ∧ ∑ I, w I = r}.Nonempty :=
    ⟨_, exists_fracColoring_of_colorable hcol⟩
  have key : ∀ w : Finset V → ℝ, IsFracColoring G w → (∑ v, μ v) / M ≤ ∑ I, w I := by
    intro w hw
    rw [div_le_iff₀ hM]
    calc ∑ v, μ v ≤ ∑ v, μ v * ∑ I with v ∈ I, w I :=
          sum_le_sum fun v _ => le_mul_of_one_le_right (hμ v) (hw.2.2 v)
      _ = ∑ I, w I * ∑ v ∈ I, μ v := by
          simp_rw [mul_sum, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun I _ => ?_
          rw [sum_ite_mem, univ_inter]
          exact sum_congr rfl fun v _ => mul_comm _ _
      _ ≤ ∑ I, w I * M := by
          refine sum_le_sum fun I _ => ?_
          rcases eq_or_ne (w I) 0 with h0 | h0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (h I (hw.2.1 I h0)) (hw.1 I)
      _ = (∑ I, w I) * M := by rw [sum_mul]
  refine le_csInf hne ?_
  rintro r ⟨w, hw, rfl⟩
  exact key w hw

/-- Sanity check of the definition: the complete graph on `n` vertices has fractional chromatic
number `n`. -/
theorem fracChromaticNumber_top (n : ℕ) : fracChromaticNumber (⊤ : SimpleGraph (Fin n)) = n := by
  refine le_antisymm (fracChromaticNumber_le_of_colorable ?_) ?_
  · exact (⊤ : SimpleGraph (Fin n)).colorable_of_fintype.mono (by simp)
  · have h := le_fracChromaticNumber (⊤ : SimpleGraph (Fin n)) (fun _ => 1)
      (fun _ => zero_le_one) 1 one_pos (fun I hI => ?_)
    · simpa using h
    · have hle : I.card ≤ 1 := by
        refine card_le_one.2 fun x hx y hy => ?_
        by_contra hxy
        exact hI hx hy hxy hxy
      simpa using hle

end Frac

/-! ### Degenerate graphs -/

lemma colorable_of_degenerate {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (h : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (G.Adj v)).card < k) :
    G.Colorable k := by
  classical
  have main : ∀ W : Finset V, ∃ c : V → ℕ,
      (∀ v ∈ W, c v < k) ∧ ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y := by
    intro W
    induction W using Finset.strongInduction with
    | _ W ih =>
      rcases W.eq_empty_or_nonempty with rfl | hW
      · exact ⟨fun _ => 0, by simp, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h W hW
      obtain ⟨c, hc, hc'⟩ := ih _ (erase_ssubset hv)
      have hfree : ((range k) \ (W.filter (G.Adj v)).image c).Nonempty := by
        rw [← card_pos]
        have h1 := le_card_sdiff ((W.filter (G.Adj v)).image c) (range k)
        have h2 := card_image_le (s := W.filter (G.Adj v)) (f := c)
        rw [card_range] at h1
        omega
      obtain ⟨a, ha⟩ := hfree
      rw [mem_sdiff, mem_range] at ha
      have hav : ∀ y ∈ W, G.Adj v y → c y ≠ a := fun y hy hadj hca =>
        ha.2 (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hadj⟩, hca⟩)
      refine ⟨Function.update c v a, fun x hx => ?_, fun x hx y hy hadj => ?_⟩
      · rcases eq_or_ne x v with rfl | hxv
        · simpa using ha.1
        · rw [Function.update_of_ne hxv]
          exact hc x (mem_erase.2 ⟨hxv, hx⟩)
      · rcases eq_or_ne x v with hxv | hxv <;> rcases eq_or_ne y v with hyv | hyv
        · subst hxv hyv
          exact absurd hadj (G.loopless.irrefl _)
        · subst hxv
          rw [Function.update_self, Function.update_of_ne hyv]
          exact (hav y hy hadj).symm
        · subst hyv
          rw [Function.update_self, Function.update_of_ne hxv]
          exact hav x hx hadj.symm
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc' x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hadj
  obtain ⟨c, hc, hc'⟩ := main univ
  exact ⟨Coloring.mk (fun v => ⟨c v, hc v (mem_univ v)⟩) fun {x y} hadj he =>
    hc' x (mem_univ x) y (mem_univ y) hadj (Fin.val_eq_of_eq he)⟩

/-! ### The random graph -/

/-- The number of parts, `16 p²`. -/
abbrev C (p : ℕ) : ℕ := 16 * p ^ 2

/-- The exponent of the size of part `j` (parts are numbered from `0`). -/
def ex (p : ℕ) (j : Fin (C p)) : ℕ := (3 ^ (C p - 1) - 3 ^ j.val) / 2

/-- The size of part `j`. -/
def nn (p B : ℕ) (j : Fin (C p)) : ℕ := B ^ ex p j

/-- The size of a fibre in part `j`. -/
def tt (p B : ℕ) (j : Fin (C p)) : ℕ := if j.val = 0 then 1 else B ^ 3 ^ (j.val - 1) / 2

/-- Vertices of the base graph. -/
abbrev Vx (p B : ℕ) := Σ i : Fin (C p), Fin (nn p B i)

/-- The fibre coordinates in part `j`. -/
abbrev Cell (p B : ℕ) (j : Fin (C p)) := Fin (nn p B j) × Fin (tt p B j)

/-- Vertices of the blown-up graph. -/
abbrev Ux (p B : ℕ) := Σ j : Fin (C p), Cell p B j

/-- A slot is a base vertex together with a later part. -/
abbrev Slot (p B : ℕ) := {s : Vx p B × Fin (C p) // s.1.1 < s.2}

/-- The sample space: every slot chooses a vertex of its part. -/
abbrev Om (p B : ℕ) := ∀ s : Slot p B, Cell p B s.1.2

variable {p B : ℕ}

/-- The base vertex whose fibre contains a vertex. -/
def fib (u : Ux p B) : Vx p B := ⟨u.1, u.2.1⟩

/-- The vertex chosen at a slot. -/
def tgt (ω : Om p B) (s : Slot p B) : Ux p B := ⟨s.1.2, ω s⟩

/-- The base vertex whose fibre contains the chosen vertex. -/
def hd (ω : Om p B) (s : Slot p B) : Vx p B := fib (tgt ω s)

/-- `w` is an out-neighbour of `u`. -/
def Out (ω : Om p B) (u w : Ux p B) : Prop := ∃ s : Slot p B, s.1.1 = fib u ∧ tgt ω s = w

/-- The random graph. -/
def Gr (ω : Om p B) : SimpleGraph (Ux p B) := SimpleGraph.fromRel (Out ω)

lemma Out.lt {ω : Om p B} {u w : Ux p B} (h : Out ω u w) : u.1 < w.1 := by
  obtain ⟨s, hs, rfl⟩ := h
  have := s.2
  rw [hs] at this
  exact this

lemma Gr_adj {ω : Om p B} {u w : Ux p B} : (Gr ω).Adj u w ↔ Out ω u w ∨ Out ω w u := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact lt_irrefl _ h.lt

/-! ### Sizes of the parts -/

lemma two_ex (j : Fin (C p)) : 2 * ex p j + 3 ^ j.val = 3 ^ (C p - 1) := by
  have h1 : 3 ^ j.val ≤ 3 ^ (C p - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := j.isLt; omega)
  have h2 : Odd (3 ^ (C p - 1)) := Odd.pow (by decide)
  have h3 : Odd (3 ^ j.val) := Odd.pow (by decide)
  have h4 := Nat.Odd.sub_odd h2 h3
  have h5 := Nat.two_mul_div_two_of_even h4
  unfold ex
  omega

lemma nn_pos (hB : 2 ≤ B) (j : Fin (C p)) : 0 < nn p B j := Nat.pow_pos (by omega)

lemma nn_mono (hB : 2 ≤ B) {i j : Fin (C p)} (h : i < j) : B * nn p B j ≤ nn p B i := by
  have h1 := two_ex i
  have h2 := two_ex j
  have h3 : 3 ^ i.val < 3 ^ j.val := Nat.pow_lt_pow_right (by norm_num) h
  unfold nn
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma nn_anti (hB : 2 ≤ B) {i j : Fin (C p)} (h : i ≤ j) : nn p B j ≤ nn p B i := by
  rcases h.lt_or_eq with h | rfl
  · exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (nn_mono hB h)
  · exact le_rfl

section Even

variable {b : ℕ}

lemma two_tt {j : Fin (C p)} (hj : j.val ≠ 0) : 2 * tt p (2 * b) j = (2 * b) ^ 3 ^ (j.val - 1) := by
  unfold tt
  rw [ite_eq_right hj]
  exact Nat.two_mul_div_two_of_even ((even_two_mul b).pow_of_ne_zero (by positivity))

lemma le_tt {j : Fin (C p)} (hj : j.val ≠ 0) : b ≤ tt p (2 * b) j := by
  have h := two_tt (b := b) hj
  have h' : 2 * b ≤ (2 * b) ^ 3 ^ (j.val - 1) := Nat.le_self_pow (by positivity) _
  omega

lemma tt_pos (hb : 1 ≤ b) (j : Fin (C p)) : 0 < tt p (2 * b) j := by
  by_cases hj : j.val = 0
  · simp [tt, hj]
  · exact lt_of_lt_of_le hb (le_tt hj)

lemma nn_mul_tt {i j : Fin (C p)} (h : j.val = i.val + 1) :
    2 * (nn p (2 * b) j * tt p (2 * b) j) = nn p (2 * b) i := by
  have hj : j.val ≠ 0 := by omega
  rw [mul_left_comm, two_tt hj, nn, nn, ← pow_add]
  congr 1
  have h1 := two_ex i
  have h2 := two_ex j
  have h3 : 3 ^ j.val = 3 * 3 ^ i.val := by rw [h, pow_succ']
  have h4 : j.val - 1 = i.val := by omega
  rw [h4]
  omega

/-- The parts from `i` on have at most twice as many vertices as part `i`. -/
lemma sum_nn_Ici (hb : 1 ≤ b) (i : Fin (C p)) :
    ∑ j ∈ Ici i, nn p (2 * b) j ≤ 2 * nn p (2 * b) i := by
  have key : ∀ d (i : Fin (C p)), C p - i.val = d →
      ∑ j ∈ Ici i, nn p (2 * b) j ≤ 2 * nn p (2 * b) i := by
    intro d
    induction d with
    | zero => intro i hi; have := i.isLt; omega
    | succ d ih =>
      intro i hi
      rw [← Ioi_insert, sum_insert (by simp)]
      by_cases h : i.val + 1 < C p
      · set k : Fin (C p) := ⟨i.val + 1, h⟩ with hk
        have hIoi : Ioi i = Ici k := by
          ext x
          simp only [mem_Ioi, mem_Ici, Fin.lt_def, Fin.le_def, hk]
          omega
        have h1 := ih k (by simp only [hk]; omega)
        have h2 := nn_mono (p := p) (B := 2 * b) (by omega) (i := i) (j := k)
          (Fin.lt_def.2 (by simp [hk]))
        have h3 : 2 * nn p (2 * b) k ≤ 2 * b * nn p (2 * b) k :=
          Nat.mul_le_mul_right _ (by omega)
        rw [hIoi]
        omega
      · have hIoi : Ioi i = ∅ := by
          ext x
          have := x.isLt
          simp only [mem_Ioi, Fin.lt_def, notMem_empty, iff_false]
          omega
        rw [hIoi, sum_empty]
        omega
  exact key _ i rfl

/-- The blown-up parts after `i` have at most `n i` vertices. -/
lemma sum_U_Ioi (hb : 1 ≤ b) (i : Fin (C p)) :
    ∑ j ∈ Ioi i, nn p (2 * b) j * tt p (2 * b) j ≤ nn p (2 * b) i := by
  have key : ∀ d (i : Fin (C p)), C p - i.val = d →
      ∑ j ∈ Ioi i, nn p (2 * b) j * tt p (2 * b) j ≤ nn p (2 * b) i := by
    intro d
    induction d with
    | zero => intro i hi; have := i.isLt; omega
    | succ d ih =>
      intro i hi
      by_cases h : i.val + 1 < C p
      · set k : Fin (C p) := ⟨i.val + 1, h⟩ with hk
        have hIoi : Ioi i = insert k (Ioi k) := by
          rw [Ioi_insert]
          ext x
          simp only [mem_Ioi, mem_Ici, Fin.lt_def, Fin.le_def, hk]
          omega
        have h1 := ih k (by simp only [hk]; omega)
        have h2 := nn_mono (p := p) (B := 2 * b) (by omega) (i := i) (j := k)
          (Fin.lt_def.2 (by simp [hk]))
        have h3 : 2 * nn p (2 * b) k ≤ 2 * b * nn p (2 * b) k :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 := nn_mul_tt (b := b) (i := i) (j := k) (by simp [hk])
        rw [hIoi, sum_insert (by simp)]
        omega
      · have hIoi : Ioi i = ∅ := by
          ext x
          have := x.isLt
          simp only [mem_Ioi, Fin.lt_def, notMem_empty, iff_false]
          omega
        simp [hIoi]
  exact key _ i rfl

lemma sq_nn_zero_le (hb : 1 ≤ b) {z j : Fin (C p)} (hz : z.val = 0) (hj : j.val ≠ 0) :
    nn p (2 * b) z ^ 2 ≤ nn p (2 * b) j ^ 2 * (2 * tt p (2 * b) j) ^ 3 := by
  rw [two_tt hj, nn, nn, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have h1 := two_ex z
  have h2 := two_ex j
  have h3 : 3 ^ j.val = 3 * 3 ^ (j.val - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hz, pow_zero] at h1
  omega

lemma nn_cube {z i k : Fin (C p)} (hz : z.val = 0) (h : k.val = i.val + 1) :
    nn p B i ^ 3 = B * nn p B z ^ 2 * nn p B k := by
  rw [nn, nn, nn, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  congr 1
  have h0 := two_ex z
  have h1 := two_ex i
  have h2 := two_ex k
  have h3 : 3 ^ k.val = 3 * 3 ^ i.val := by rw [h, pow_succ']
  rw [hz, pow_zero] at h0
  omega

end Even

/-! ### Counting -/

/-- The probability of an event. -/
noncomputable def pr (E : Om p B → Prop) : ℝ :=
  letI := Classical.decPred E
  ((univ.filter E).card : ℝ) / Fintype.card (Om p B)

lemma pr_eq_zero (E : Om p B → Prop) (h : ∀ ω, ¬E ω) : pr E = 0 := by
  classical
  unfold pr
  rw [filter_false_of_mem fun ω _ => h ω, card_empty, Nat.cast_zero, zero_div]

lemma pr_le_sum {ι : Type*} (s : Finset ι) (E : ι → Om p B → Prop) (F : Om p B → Prop)
    (h : ∀ ω, F ω → ∃ x ∈ s, E x ω) : pr F ≤ ∑ x ∈ s, pr (E x) := by
  classical
  unfold pr
  rw [← sum_div]
  gcongr
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card (t := s.biUnion fun x => univ.filter (E x)) ?_) card_biUnion_le
  intro ω hω
  simpa using h ω (mem_filter.1 hω).2

lemma exists_not_of_pr [Nonempty (Om p B)] (E₁ E₂ E₃ : Om p B → Prop) (h : pr E₁ + pr E₂ + pr E₃ < 1) :
    ∃ ω, ¬E₁ ω ∧ ¬E₂ ω ∧ ¬E₃ ω := by
  classical
  by_contra hc
  push Not at hc
  have hall : ∀ ω : Om p B, E₁ ω ∨ E₂ ω ∨ E₃ ω := fun ω => by
    by_cases h1 : E₁ ω
    · exact Or.inl h1
    by_cases h2 : E₂ ω
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hc ω h1 h2))
  unfold pr at h
  rw [← add_div, ← add_div] at h
  have hle : Fintype.card (Om p B) ≤
      (univ.filter E₁).card + (univ.filter E₂).card + (univ.filter E₃).card := by
    refine le_trans (card_le_card (s := univ)
      (t := univ.filter E₁ ∪ univ.filter E₂ ∪ univ.filter E₃) ?_) ?_
    · intro ω _
      simpa [or_assoc] using hall ω
    · exact le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _)
  have h0 : 0 < Fintype.card (Om p B) := Fintype.card_pos
  rw [div_lt_one (by exact_mod_cast h0)] at h
  exact absurd h (not_lt.2 (by exact_mod_cast hle))

lemma card_Cell (j : Fin (C p)) : Fintype.card (Cell p B j) = nn p B j * tt p B j := by simp

lemma pr_prod (hpos : ∀ j : Fin (C p), 0 < nn p B j * tt p B j) (D : Finset (Slot p B))
    (A : ∀ s : Slot p B, Finset (Cell p B s.1.2)) (E : Om p B → Prop)
    (hE : ∀ ω, E ω ↔ ∀ s ∈ D, ω s ∈ A s) :
    pr E = ∏ s ∈ D, ((A s).card : ℝ) / (nn p B s.1.2 * tt p B s.1.2 : ℕ) := by
  classical
  unfold pr
  have h1 : univ.filter E = Fintype.piFinset fun s => if s ∈ D then A s else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, hE, Fintype.mem_piFinset]
    refine ⟨fun h s => ?_, fun h s hs => by simpa [hs] using h s⟩
    split_ifs with hs
    · exact h s hs
    · exact mem_univ _
  rw [h1, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib, ← prod_subset (subset_univ D)]
  · refine prod_congr rfl fun s hs => ?_
    rw [ite_eq_left hs, card_Cell]
  · intro s _ hs
    rw [ite_eq_right hs, card_univ, card_Cell, div_self]
    exact_mod_cast (hpos _).ne'

/-- Products over the slots selected by `D`. -/
lemma prod_slots (D : Vx p B → Finset (Fin (C p))) (hD : ∀ v, ∀ j ∈ D v, v.1 < j)
    (f : Vx p B → Fin (C p) → ℝ) :
    ∏ s ∈ (univ.filter fun s : Slot p B => s.1.2 ∈ D s.1.1), f s.1.1 s.1.2
      = ∏ v, ∏ j ∈ D v, f v j := by
  rw [prod_sigma']
  refine prod_bij (fun s _ => ⟨s.1.1, s.1.2⟩) (fun s hs => ?_) (fun s _ s' _ h => ?_)
    (fun x hx => ?_) (fun _ _ => rfl)
  · simpa using hs
  · exact Subtype.ext (Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2))
  · have h2 : x.2 ∈ D x.1 := (mem_sigma.1 hx).2
    exact ⟨⟨(x.1, x.2), hD _ _ h2⟩, by simpa using h2, rfl⟩

/-! ### Lemma 1: independent sets are small -/

/-- The weight of part `j` carried by a family of cells. -/
noncomputable def wt {j : Fin (C p)} (I : Finset (Cell p B j)) : ℝ :=
  (I.card : ℝ) / (nn p B j * tt p B j : ℕ)

lemma lemma1 {b : ℕ} (hp : 1 ≤ p) (hb : 8 * C p ≤ b) :
    pr (p := p) (B := 2 * b) (fun ω => ∃ I : Finset (Ux p (2 * b)),
      (Gr ω).IsIndepSet (I : Set (Ux p (2 * b))) ∧
      16 * (p : ℝ) < ∑ j, wt (univ.filter fun z => (⟨j, z⟩ : Ux p (2 * b)) ∈ I)) ≤ 1 / 8 := by
  classical
  have hC : 1 ≤ C p := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
    simp only [C]
    omega
  have hb1 : 1 ≤ b := by omega
  have hpos : ∀ j : Fin (C p), 0 < nn p (2 * b) j * tt p (2 * b) j := fun j =>
    Nat.mul_pos (nn_pos (by omega) j) (tt_pos hb1 j)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  -- the data of the union bound
  let Ifam : Fin (C p) → Finset (∀ j, Finset (Cell p (2 * b) j)) := fun i =>
    Fintype.piFinset fun j => if i < j then univ else {∅}
  let good : ∀ i : Fin (C p), Finset (Finset (Fin (nn p (2 * b) i)) × (∀ j, Finset (Cell p (2 * b) j))) :=
    fun i => (univ ×ˢ Ifam i).filter fun d =>
      (nn p (2 * b) i : ℝ) ≤ 2 * p * d.1.card ∧ 7 * (p : ℝ) ≤ ∑ j ∈ Ioi i, wt (d.2 j)
  let ids : Finset (Fin (C p)) := univ.filter fun i => i.val + 1 < C p
  let data := ids.sigma good
  let Ev : (Σ i : Fin (C p), Finset (Fin (nn p (2 * b) i)) × (∀ j, Finset (Cell p (2 * b) j))) →
      Om p (2 * b) → Prop := fun d ω =>
    ∀ s : Slot p (2 * b), (∃ x ∈ d.2.1, s.1.1 = ⟨d.1, x⟩) → ω s ∉ d.2.2 s.1.2
  -- every bad outcome lies in one of the events
  have hcover : ∀ ω : Om p (2 * b), (∃ I : Finset (Ux p (2 * b)),
      (Gr ω).IsIndepSet (I : Set (Ux p (2 * b))) ∧
      16 * (p : ℝ) < ∑ j, wt (univ.filter fun z => (⟨j, z⟩ : Ux p (2 * b)) ∈ I)) →
      ∃ d ∈ data, Ev d ω := by
    rintro ω ⟨I, hI, hw⟩
    set Ic : ∀ j, Finset (Cell p (2 * b) j) :=
      fun j => univ.filter fun z => (⟨j, z⟩ : Ux p (2 * b)) ∈ I with hIc
    have hw0 : ∀ j, 0 ≤ wt (Ic j) := fun j => by unfold wt; positivity
    have hw1 : ∀ j, wt (Ic j) ≤ 1 := fun j => by
      unfold wt
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast le_trans (card_le_univ _) (card_Cell j).le
    set J := univ.filter fun j => 1 / (2 * (p : ℝ)) ≤ wt (Ic j) with hJ
    have hJsum : 8 * (p : ℝ) ≤ ∑ j ∈ J, wt (Ic j) := by
      have h1 := sum_filter_add_sum_filter_not univ (fun j => 1 / (2 * (p : ℝ)) ≤ wt (Ic j))
        (fun j => wt (Ic j))
      have h2 : ∑ j ∈ univ.filter (fun j => ¬1 / (2 * (p : ℝ)) ≤ wt (Ic j)), wt (Ic j)
          ≤ (C p : ℝ) * (1 / (2 * p)) := by
        refine le_trans (sum_le_card_nsmul _ _ (1 / (2 * (p : ℝ))) fun j hj => ?_) ?_
        · exact (not_le.1 (mem_filter.1 hj).2).le
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast le_trans (card_le_univ _) (by simp)
      have h3 : (C p : ℝ) * (1 / (2 * p)) = 8 * p := by
        simp only [C]
        push_cast
        field_simp
        ring
      rw [← hJ] at h1
      linarith
    have hJne : J.Nonempty := by
      refine nonempty_of_sum_ne_zero (f := fun j => wt (Ic j)) (ne_of_gt ?_)
      linarith
    set i := J.min' hJne with hi
    have hiJ : i ∈ J := J.min'_mem hJne
    have hiw : 1 / (2 * (p : ℝ)) ≤ wt (Ic i) := (mem_filter.1 hiJ).2
    have hrest : 7 * (p : ℝ) ≤ ∑ j ∈ Ioi i, wt (Ic j) := by
      have h1 : ∑ j ∈ J.erase i, wt (Ic j) ≤ ∑ j ∈ Ioi i, wt (Ic j) := by
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => hw0 j)
        rw [mem_erase] at hj
        exact mem_Ioi.2 (lt_of_le_of_ne (J.min'_le j hj.2) (Ne.symm hj.1))
      have h2 := sum_erase_add J (fun j => wt (Ic j)) hiJ
      have := hw1 i
      linarith
    have hilast : i.val + 1 < C p := by
      have hne : (Ioi i).Nonempty := by
        refine nonempty_of_sum_ne_zero (f := fun j => wt (Ic j)) (ne_of_gt ?_)
        linarith
      obtain ⟨j, hj⟩ := hne
      have := j.isLt
      rw [mem_Ioi, Fin.lt_def] at hj
      omega
    set K : Finset (Fin (nn p (2 * b) i)) := (Ic i).image Prod.fst with hK
    have hKcard : (nn p (2 * b) i : ℝ) ≤ 2 * p * K.card := by
      have h1 : (Ic i).card ≤ K.card * tt p (2 * b) i := by
        have : Ic i ⊆ K ×ˢ univ := fun z hz => by
          simp only [mem_product, mem_univ, and_true, hK]
          exact mem_image_of_mem _ hz
        refine le_trans (card_le_card this) ?_
        simp
      have h2 : ((Ic i).card : ℝ) ≤ K.card * tt p (2 * b) i := by exact_mod_cast h1
      have h3 := hiw
      unfold wt at h3
      have hN : (0 : ℝ) < (nn p (2 * b) i * tt p (2 * b) i : ℕ) := by exact_mod_cast hpos i
      rw [div_le_div_iff₀ (by positivity) hN, one_mul] at h3
      push_cast at h3
      have ht : (0 : ℝ) < tt p (2 * b) i := by exact_mod_cast tt_pos hb1 i
      have h4 : (nn p (2 * b) i : ℝ) * tt p (2 * b) i ≤ (2 * p * K.card) * tt p (2 * b) i := by
        refine h3.trans ?_
        have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * p)
        linarith
      exact le_of_mul_le_mul_right h4 ht
    refine ⟨⟨i, K, fun j => if i < j then Ic j else ∅⟩, ?_, ?_⟩
    · simp only [data, mem_sigma, ids, good, mem_filter, mem_univ, true_and, mem_product, Ifam,
        Fintype.mem_piFinset]
      refine ⟨hilast, fun j => ?_, hKcard, ?_⟩
      · split_ifs <;> simp
      · refine hrest.trans_eq (sum_congr rfl fun j hj => ?_)
        rw [ite_eq_left (mem_Ioi.1 hj)]
    · rintro s ⟨x, hx, hs⟩ hmem
      have hlt : i < s.1.2 := by
        have := s.2
        rw [hs] at this
        exact this
      change ω s ∈ (if i < s.1.2 then Ic s.1.2 else ∅) at hmem
      rw [ite_eq_left hlt] at hmem
      obtain ⟨z, hz, hzx⟩ := mem_image.1 hx
      have huI : (⟨i, z⟩ : Ux p (2 * b)) ∈ I := (mem_filter.1 hz).2
      have hwI : tgt ω s ∈ I := (mem_filter.1 hmem).2
      have hout : Out ω ⟨i, z⟩ (tgt ω s) := ⟨s, by rw [hs, ← hzx]; rfl, rfl⟩
      have hadj : (Gr ω).Adj ⟨i, z⟩ (tgt ω s) := Gr_adj.2 (Or.inl hout)
      exact hI huI hwI hadj.ne hadj
  -- the probability of one event
  have hprob : ∀ d ∈ data, pr (Ev d) ≤ Real.exp (-3) ^ nn p (2 * b) d.1 := by
    rintro ⟨i, K, I⟩ hd
    simp only [data, mem_sigma, good, mem_filter] at hd
    obtain ⟨-, -, hKc, hsum⟩ := hd
    set D : Vx p (2 * b) → Finset (Fin (C p)) :=
      fun v => if v ∈ K.image (Sigma.mk i) then Ioi i else ∅ with hDdef
    have hD : ∀ v, ∀ j ∈ D v, v.1 < j := by
      intro v j hj
      simp only [hDdef] at hj
      split_ifs at hj with hv
      · obtain ⟨x, -, rfl⟩ := mem_image.1 hv
        exact mem_Ioi.1 hj
      · simp at hj
    have hmemD : ∀ s : Slot p (2 * b), s.1.2 ∈ D s.1.1 ↔ ∃ x ∈ K, s.1.1 = ⟨i, x⟩ := by
      intro s
      simp only [hDdef]
      split_ifs with hv
      · obtain ⟨x, hx, hxs⟩ := mem_image.1 hv
        refine iff_of_true (mem_Ioi.2 ?_) ⟨x, hx, hxs.symm⟩
        have := s.2
        rw [← hxs] at this
        exact this
      · refine iff_of_false (notMem_empty _) fun ⟨x, hx, hxs⟩ => hv ?_
        exact mem_image.2 ⟨x, hx, hxs.symm⟩
    have h1 := pr_prod hpos (univ.filter fun s : Slot p (2 * b) => s.1.2 ∈ D s.1.1)
      (fun s => (I s.1.2)ᶜ) (Ev ⟨i, K, I⟩) (fun ω => by
        simp only [Ev, mem_filter, mem_univ, true_and, mem_compl, hmemD])
    have h2 : ∀ s : Slot p (2 * b), (((I s.1.2)ᶜ).card : ℝ) /
        (nn p (2 * b) s.1.2 * tt p (2 * b) s.1.2 : ℕ) = 1 - wt (I s.1.2) := by
      intro s
      have hN : ((nn p (2 * b) s.1.2 * tt p (2 * b) s.1.2 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (hpos _).ne'
      unfold wt
      rw [card_compl, Nat.cast_sub (card_le_univ _), card_Cell, sub_div, div_self hN]
    rw [h1, prod_congr rfl fun s _ => h2 s,
      prod_slots D hD (fun _ j => 1 - wt (I j))]
    have h3 : ∀ v : Vx p (2 * b), ∏ j ∈ D v, (1 - wt (I j))
        = if v ∈ K.image (Sigma.mk i) then ∏ j ∈ Ioi i, (1 - wt (I j)) else 1 := by
      intro v
      simp only [hDdef]
      split_ifs <;> simp
    rw [prod_congr rfl fun v _ => h3 v, prod_ite_mem, univ_inter, prod_const,
      card_image_of_injective _ sigma_mk_injective]
    have h4 : ∏ j ∈ Ioi i, (1 - wt (I j)) ≤ Real.exp (-(7 * p)) := by
      refine le_trans (prod_le_prod₀ (g := fun j => Real.exp (-wt (I j))) (fun j _ => ?_)
        fun j _ => Real.one_sub_le_exp_neg _) ?_
      · rw [sub_nonneg]
        unfold wt
        refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
        exact_mod_cast le_trans (card_le_univ _) (card_Cell j).le
      · rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib]
        linarith
    have h5 : 0 ≤ ∏ j ∈ Ioi i, (1 - wt (I j)) := by
      refine prod_nonneg fun j _ => ?_
      rw [sub_nonneg]
      unfold wt
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast le_trans (card_le_univ _) (card_Cell j).le
    refine le_trans (pow_le_pow_left₀ h5 h4 _) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
    have hKc' : (nn p (2 * b) i : ℝ) ≤ 2 * p * K.card := hKc
    nlinarith
  -- the number of events
  have hcount : ∀ i : Fin (C p), (good i).card ≤ 4 ^ nn p (2 * b) i := by
    intro i
    refine le_trans (card_filter_le _ _) ?_
    rw [card_product, card_univ, Fintype.card_finset, Fintype.card_fin]
    have hI : (Ifam i).card ≤ 2 ^ nn p (2 * b) i := by
      have h1 : (Ifam i).card = 2 ^ ∑ j ∈ Ioi i, nn p (2 * b) j * tt p (2 * b) j := by
        simp only [Ifam]
        rw [Fintype.card_piFinset, ← prod_pow_eq_pow_sum, ← filter_lt_eq_Ioi, prod_filter]
        refine prod_congr rfl fun j _ => ?_
        split_ifs
        · rw [card_univ, Fintype.card_finset, card_Cell]
        · rw [card_singleton]
      rw [h1]
      exact Nat.pow_le_pow_right (by norm_num) (sum_U_Ioi hb1 i)
    refine le_trans (Nat.mul_le_mul_left _ hI) (le_of_eq ?_)
    norm_num [← mul_pow]
  have hhalf : 4 * Real.exp (-3) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h
      norm_num at h
      exact h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  calc _ ≤ ∑ d ∈ data, pr (Ev d) := pr_le_sum data Ev _ hcover
    _ ≤ ∑ d ∈ data, Real.exp (-3) ^ nn p (2 * b) d.1 := sum_le_sum hprob
    _ = ∑ i ∈ ids, ((good i).card : ℝ) * Real.exp (-3) ^ nn p (2 * b) i := by
        rw [sum_sigma]
        simp
    _ ≤ ∑ _i ∈ ids, (1 / 2 : ℝ) ^ (2 * b) := by
        refine sum_le_sum fun i hi => ?_
        have h1 : ((good i).card : ℝ) ≤ 4 ^ nn p (2 * b) i := by exact_mod_cast hcount i
        refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
        rw [← mul_pow]
        refine le_trans (pow_le_pow_left₀ (by positivity) hhalf _) ?_
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have hi' : i.val + 1 < C p := (mem_filter.1 hi).2
        have h2 := nn_mono (p := p) (B := 2 * b) (by omega) (i := i) (j := ⟨i.val + 1, hi'⟩)
          (Fin.lt_def.2 (by simp))
        exact le_trans (Nat.le_mul_of_pos_right _ (nn_pos (by omega) _)) h2
    _ ≤ (C p : ℝ) * (1 / (2 * b : ℕ)) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul (by exact_mod_cast le_trans (card_le_univ _) (by simp)) ?_
          (by positivity) (by positivity)
        rw [div_pow, one_pow]
        refine one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 2 * b)) ?_
        exact_mod_cast (Nat.lt_two_pow_self (n := 2 * b)).le
    _ ≤ 1 / 8 := by
        have h1 : (8 : ℝ) * C p ≤ b := by exact_mod_cast hb
        have h2 : (0 : ℝ) < (2 * b : ℕ) := by exact_mod_cast (by omega : 0 < 2 * b)
        rw [mul_one_div, div_le_iff₀ h2]
        push_cast at h1 ⊢
        linarith

/-! ### Lemma 2: few repeated choices -/

/-- A nonempty set of slots whose chosen vertices meet each fibre at most `m` times, each
chosen at least eight times, and in which each base vertex that has a slot has at least two. -/
def HasCore (ω : Om p B) (m : ℕ) : Prop :=
  ∃ R : Finset (Slot p B), R.Nonempty ∧
    (∀ w : Vx p B, ((R.image (tgt ω)).filter fun u => fib u = w).card ≤ m) ∧
    (∀ s ∈ R, 8 ≤ (R.filter fun s' => tgt ω s' = tgt ω s).card) ∧
    ∀ s ∈ R, 2 ≤ (R.filter fun s' => s'.1.1 = s.1.1).card

lemma choose_le_exp (n k : ℕ) : (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  have h3 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [h3, div_le_iff₀ hf] at h2
  refine h1.trans ?_
  rw [div_pow, mul_pow, div_le_div_iff₀ hf (pow_pos hk' k)]
  calc (n : ℝ) ^ k * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * (Real.exp 1 ^ k * k.factorial) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Real.exp 1 ^ k * (n : ℝ) ^ k * k.factorial := by ring

/-- The constant of Lemma 2. -/
noncomputable def cA (p m : ℕ) : ℝ :=
  Real.exp 1 ^ (C p + 1) * 3 * Real.sqrt m * Real.exp 1 ^ C p * 2 ^ C p

set_option maxHeartbeats 2000000 in
-- one long union bound with many local definitions
lemma lemma2 {b m : ℕ} (hp : 1 ≤ p) (hb1 : 1 ≤ b) (hmb : m ≤ b)
    (hbig : (m : ℝ) * (16 * 4 ^ C p * cA p m) ^ 4 ≤ b) :
    pr (p := p) (B := 2 * b) (fun ω => HasCore ω m) ≤ 1 / 8 := by
  classical
  have hC : 0 < C p := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
    simp only [C]
    omega
  have hpos : ∀ j : Fin (C p), 0 < nn p (2 * b) j * tt p (2 * b) j := fun j =>
    Nat.mul_pos (nn_pos (by omega) j) (tt_pos hb1 j)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set θ : ℝ := Real.sqrt (Real.sqrt (m / b)) with hθ
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ4 : θ ^ 4 = m / b := by
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, hθ, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hA0 : 0 ≤ cA p m := by unfold cA; positivity
  set x : ℝ := cA p m * θ with hx
  have hx0 : 0 ≤ x := mul_nonneg hA0 hθ0
  have hy : 4 ^ C p * x ≤ 1 / 16 := by
    have h1 : (16 * 4 ^ C p * cA p m * θ) ^ 4 ≤ 1 ^ 4 := by
      rw [mul_pow, hθ4, one_pow, ← mul_div_assoc, div_le_one hbR, mul_comm]
      exact hbig
    have h2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le_one h1
    rw [hx]
    nlinarith
  -- the data of the union bound
  let Data := (∀ i, Finset (Fin (nn p (2 * b) i))) × (∀ j, Finset (Cell p (2 * b) j)) ×
    (Vx p (2 * b) → Finset (Fin (C p)))
  let Valid : Data → Prop := fun d =>
    (∃ v : Vx p (2 * b), v.2 ∈ d.1 v.1) ∧
    (∀ j y, ((d.2.1 j).filter fun z => z.1 = y).card ≤ m) ∧
    (∀ v : Vx p (2 * b), v.2 ∉ d.1 v.1 → d.2.2 v = ∅) ∧
    (∀ v : Vx p (2 * b), v.2 ∈ d.1 v.1 → 2 ≤ (d.2.2 v).card) ∧
    (∀ v, ∀ j ∈ d.2.2 v, v.1 < j ∧ (d.2.1 j).Nonempty) ∧
    ∀ j, 8 * (d.2.1 j).card ≤ (univ.filter fun v => j ∈ d.2.2 v).card
  let data : Finset Data := univ.filter Valid
  let Ev : Data → Om p (2 * b) → Prop := fun d ω =>
    ∀ s : Slot p (2 * b), s.1.2 ∈ d.2.2 s.1.1 → ω s ∈ d.2.1 s.1.2
  have hcover : ∀ ω : Om p (2 * b), HasCore ω m → ∃ d ∈ data, Ev d ω := by
    rintro ω ⟨R, hRne, hfib, h8, h2⟩
    set S : ∀ i, Finset (Fin (nn p (2 * b) i)) :=
      fun i => univ.filter fun y => ∃ s ∈ R, s.1.1 = ⟨i, y⟩ with hS
    set T : ∀ j, Finset (Cell p (2 * b) j) :=
      fun j => univ.filter fun z => ∃ s ∈ R, tgt ω s = ⟨j, z⟩ with hT
    set D : Vx p (2 * b) → Finset (Fin (C p)) :=
      fun v => univ.filter fun j => ∃ s ∈ R, s.1.1 = v ∧ s.1.2 = j with hD
    have hmemS : ∀ v : Vx p (2 * b), v.2 ∈ S v.1 ↔ ∃ s ∈ R, s.1.1 = v := fun v => by
      simp only [hS, mem_filter, mem_univ, true_and, Sigma.eta]
    have hmemD : ∀ s ∈ R, s.1.2 ∈ D s.1.1 := fun s hs => by
      simp only [hD, mem_filter, mem_univ, true_and]
      exact ⟨s, hs, rfl, rfl⟩
    have hmemT : ∀ s ∈ R, ω s ∈ T s.1.2 := fun s hs => by
      simp only [hT, mem_filter, mem_univ, true_and]
      exact ⟨s, hs, rfl⟩
    refine ⟨(S, T, D), ?_, ?_⟩
    · simp only [data, mem_filter, mem_univ, true_and]
      refine ⟨?_, fun j y => ?_, fun v hv => ?_, fun v hv => ?_, fun v j hj => ?_, fun j => ?_⟩
      · obtain ⟨s, hs⟩ := hRne
        exact ⟨s.1.1, (hmemS _).2 ⟨s, hs, rfl⟩⟩
      · refine le_trans (card_le_card_of_injOn (fun z => (⟨j, z⟩ : Ux p (2 * b)))
          (fun z hz => ?_) sigma_mk_injective.injOn) (hfib ⟨j, y⟩)
        simp only [hT, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
        obtain ⟨⟨s, hs, hsz⟩, hzy⟩ := hz
        rw [coe_filter]
        refine ⟨mem_image.2 ⟨s, hs, hsz⟩, ?_⟩
        rw [← hzy]
        rfl
      · refine filter_eq_empty_iff.2 fun j _ ⟨s, hs, hsv, _⟩ => hv ?_
        exact (hmemS v).2 ⟨s, hs, hsv⟩
      · obtain ⟨s, hs, rfl⟩ := (hmemS v).1 hv
        refine (h2 s hs).trans (card_le_card_of_injOn (fun s' => s'.1.2) (fun s' hs' => ?_) ?_)
        · rw [coe_filter] at hs'
          have := hmemD s' hs'.1
          rwa [hs'.2] at this
        · intro a ha c hc hac
          rw [coe_filter] at ha hc
          exact Subtype.ext (Prod.ext (ha.2.trans hc.2.symm) hac)
      · simp only [hD, mem_filter, mem_univ, true_and] at hj
        obtain ⟨s, hs, rfl, rfl⟩ := hj
        exact ⟨s.2, ⟨_, hmemT s hs⟩⟩
      · have hdisj : (T j : Set (Cell p (2 * b) j)).PairwiseDisjoint
            fun z => R.filter fun s => tgt ω s = ⟨j, z⟩ := by
          intro a _ c _ hac
          refine disjoint_filter.2 fun s _ h1 h2 => hac ?_
          exact sigma_mk_injective (h1.symm.trans h2)
        have h1 : 8 * (T j).card ≤ (R.filter fun s => s.1.2 = j).card := by
          rw [mul_comm, ← smul_eq_mul]
          refine le_trans (card_nsmul_le_sum (T j)
            (fun z => (R.filter fun s => tgt ω s = ⟨j, z⟩).card) 8 fun z hz => ?_) ?_
          · simp only [hT, mem_filter, mem_univ, true_and] at hz
            obtain ⟨s, hs, hsz⟩ := hz
            rw [← hsz]
            exact h8 s hs
          · rw [← card_biUnion hdisj]
            refine card_le_card fun s hs => ?_
            obtain ⟨z, -, hz⟩ := mem_biUnion.1 hs
            rw [mem_filter] at hz ⊢
            exact ⟨hz.1, congrArg Sigma.fst hz.2⟩
        refine h1.trans (card_le_card_of_injOn (fun s => s.1.1) (fun s hs => ?_) ?_)
        · rw [coe_filter] at hs ⊢
          refine ⟨mem_univ _, ?_⟩
          have := hmemD s hs.1
          rwa [hs.2] at this
        · intro a ha c hc hac
          rw [coe_filter] at ha hc
          exact Subtype.ext (Prod.ext hac (ha.2.trans hc.2.symm))
    · intro s hs
      simp only [hD, mem_filter, mem_univ, true_and] at hs
      obtain ⟨s', hs', h1, h2⟩ := hs
      have : s' = s := Subtype.ext (Prod.ext h1 h2)
      exact hmemT s (this ▸ hs')
  let key : Data → (Fin (C p) → ℕ) × (Fin (C p) → ℕ) :=
    fun d => (fun i => (d.1 i).card, fun j => (d.2.1 j).card)
  let σ : (Fin (C p) → ℕ) × (Fin (C p) → ℕ) → ℕ := fun k => ∑ i, k.1 i
  let r : (Fin (C p) → ℕ) → Fin (C p) → ℝ :=
    fun μ j => (μ j : ℝ) / (nn p (2 * b) j * tt p (2 * b) j : ℕ)
  have hpr : ∀ d ∈ data, pr (Ev d) = ∏ v, ∏ j ∈ d.2.2 v, r (key d).2 j := by
    intro d hd
    obtain ⟨-, -, -, -, hlt, -⟩ := (mem_filter.1 hd).2
    rw [pr_prod hpos (univ.filter fun s : Slot p (2 * b) => s.1.2 ∈ d.2.2 s.1.1)
      (fun s => d.2.1 s.1.2) (Ev d) (fun ω => by simp only [Ev, mem_filter, mem_univ, true_and])]
    exact prod_slots d.2.2 (fun v j hj => (hlt v j hj).1) (fun _ j => r (key d).2 j)
  -- the bound for one family of sizes
  have hfiber : ∀ k ∈ data.image key, ∑ d ∈ data with key d = k, pr (Ev d) ≤ x ^ σ k := by
    intro k hk
    set Sfam : Finset (∀ i, Finset (Fin (nn p (2 * b) i))) :=
      Fintype.piFinset fun i => powersetCard (k.1 i) univ with hSfam
    set Tfam : Finset (∀ j, Finset (Cell p (2 * b) j)) :=
      Fintype.piFinset fun j => powersetCard (k.2 j) univ with hTfam
    let Dfam : (∀ i, Finset (Fin (nn p (2 * b) i))) → Finset (Vx p (2 * b) → Finset (Fin (C p))) :=
      fun S => Fintype.piFinset fun v => if v.2 ∈ S v.1 then univ else {∅}
    have hSk : ∀ d ∈ data.filter (fun d => key d = k),
        d.1 ∈ Sfam ∧ d.2.1 ∈ Tfam ∧ d.2.2 ∈ Dfam d.1 := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.1 hd
      obtain ⟨-, -, hout, -, -, -⟩ := (mem_filter.1 hd1).2
      subst hd2
      refine ⟨?_, ?_, ?_⟩
      · simp [hSfam, key]
      · simp [hTfam, key]
      · simp only [Dfam, Fintype.mem_piFinset]
        intro v
        split_ifs with h
        · exact mem_univ _
        · exact mem_singleton.2 (hout v h)
    have hcardS : ∀ S ∈ Sfam, (univ.sigma S).card = σ k := by
      intro S hS
      rw [card_sigma]
      exact sum_congr rfl fun i _ => (mem_powersetCard.1 (Fintype.mem_piFinset.1 hS i)).2
    have hDcard : ∀ S ∈ Sfam, (Dfam S).card = (2 ^ C p) ^ σ k := by
      intro S hS
      have h1 : ∀ v : Vx p (2 * b),
          (if v.2 ∈ S v.1 then (univ : Finset (Finset (Fin (C p)))) else {∅}).card
            = if v ∈ univ.sigma S then 2 ^ C p else 1 := by
        intro v
        simp only [mem_sigma, mem_univ, true_and]
        split_ifs <;> simp
      simp only [Dfam]
      rw [Fintype.card_piFinset, prod_congr rfl fun v _ => h1 v, prod_ite_mem, univ_inter,
        prod_const, hcardS S hS]
    set N : ℕ := Sfam.card * Tfam.card * (2 ^ C p) ^ σ k with hN
    have hcard : (data.filter fun d => key d = k).card ≤ N := by
      refine le_trans (card_le_card (t := Sfam.biUnion fun S =>
        (Tfam ×ˢ Dfam S).image fun y => ((S, y) : Data)) fun d hd => ?_) ?_
      · obtain ⟨h1, h2, h3⟩ := hSk d hd
        exact mem_biUnion.2 ⟨d.1, h1, mem_image.2 ⟨d.2, mem_product.2 ⟨h2, h3⟩, rfl⟩⟩
      · refine card_biUnion_le.trans (le_of_eq_of_le (b := ∑ _S ∈ Sfam,
          Tfam.card * (2 ^ C p) ^ σ k) (sum_congr rfl fun S hS => ?_) ?_)
        · rw [card_image_of_injective _ (Prod.mk_right_injective S), card_product, hDcard S hS]
        · rw [sum_const, smul_eq_mul, hN, mul_assoc]
    have hbound : ∀ d ∈ data.filter (fun d => key d = k), (N : ℝ) * pr (Ev d) ≤ x ^ σ k := by
      intro d hd
      have hd1 := (mem_filter.1 hd).1
      have hdk := (mem_filter.1 hd).2
      obtain ⟨hdS, -, -⟩ := hSk d hd
      rw [hpr d hd1, hdk]
      obtain ⟨S, T, D⟩ := d
      obtain ⟨-, hfib, hout, h2, hlt, h8⟩ := (mem_filter.1 hd1).2
      simp only [key, Prod.ext_iff] at hdk
      have hk1 : ∀ i, (S i).card = k.1 i := fun i => congrFun hdk.1 i
      have hk2 : ∀ j, (T j).card = k.2 j := fun j => congrFun hdk.2 j
      set Sv : Finset (Vx p (2 * b)) := univ.sigma S with hSv
      have hSvc : Sv.card = σ k := hcardS S hdS
      have hmemSv : ∀ v : Vx p (2 * b), v ∈ Sv ↔ v.2 ∈ S v.1 := fun v => by simp [hSv]
      set e : ℝ := Real.exp 1 with he
      have he1 : 1 ≤ e := Real.one_le_exp zero_le_one
      have he0 : 0 < e := Real.exp_pos 1
      have hNpos : ∀ j : Fin (C p), (0 : ℝ) < (nn p (2 * b) j * tt p (2 * b) j : ℕ) :=
        fun j => by exact_mod_cast hpos j
      have hμm : ∀ j, k.2 j ≤ m * nn p (2 * b) j := by
        intro j
        rw [← hk2 j]
        have := card_le_mul_card_image_of_maps_to (s := T j) (t := univ) (f := Prod.fst)
          (fun _ _ => mem_univ _) m (fun y _ => hfib j y)
        simpa using this
      have hDmem : ∀ v, ∀ j ∈ D v, v.1 < j ∧ 0 < k.2 j := fun v j hj =>
        ⟨(hlt v j hj).1, hk2 j ▸ card_pos.2 (hlt v j hj).2⟩
      have hr0 : ∀ j, 0 ≤ r k.2 j := fun j => by simp only [r]; positivity
      have hrpos : ∀ v, ∀ j ∈ D v, 0 < r k.2 j := fun v j hj => by
        have h1 : (0 : ℝ) < k.2 j := by exact_mod_cast (hDmem v j hj).2
        exact div_pos h1 (hNpos j)
      have hrt : ∀ v, ∀ j ∈ D v, r k.2 j * tt p (2 * b) j ≤ m := by
        intro v j _
        have h1 : (k.2 j : ℝ) ≤ m * nn p (2 * b) j := by exact_mod_cast hμm j
        simp only [r]
        rw [div_mul_eq_mul_div, div_le_iff₀ (hNpos j)]
        push_cast
        have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (tt p (2 * b) j))
        linarith
      have hrmb : ∀ v, ∀ j ∈ D v, r k.2 j ≤ m / b := by
        intro v j hj
        have hj0 : j.val ≠ 0 := by
          have := (hDmem v j hj).1
          rw [Fin.lt_def] at this
          omega
        have h1 : (b : ℝ) ≤ tt p (2 * b) j := by exact_mod_cast le_tt hj0
        rw [le_div_iff₀ hbR]
        exact le_trans (mul_le_mul_of_nonneg_left h1 (hr0 j)) (hrt v j hj)
      have hr1 : ∀ v, ∀ j ∈ D v, r k.2 j ≤ 1 := fun v j hj => by
        refine (hrmb v j hj).trans ?_
        rw [div_le_one hbR]
        exact_mod_cast hmb
      -- choosing `T`
      set PT : ℝ := ∏ j, (e / r k.2 j) ^ k.2 j with hPT
      have hPT0 : 0 ≤ PT := prod_nonneg fun j _ => pow_nonneg (div_nonneg he0.le (hr0 j)) _
      have hTle : (Tfam.card : ℝ) ≤ PT := by
        rw [hTfam, Fintype.card_piFinset, Nat.cast_prod]
        refine prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
        rw [card_powersetCard, card_univ, card_Cell]
        refine (choose_le_exp _ _).trans (le_of_eq ?_)
        simp only [r, ← he]
        rw [div_div_eq_mul_div]
      have hPT8 : PT ^ 8 ≤ ∏ v, ∏ j ∈ D v, (e / r k.2 j) := by
        have hswap : ∏ v, ∏ j ∈ D v, (e / r k.2 j)
            = ∏ j, (e / r k.2 j) ^ (univ.filter fun v => j ∈ D v).card := by
          rw [prod_comm' (s := univ) (t := D) (t' := univ)
            (s' := fun j => univ.filter fun v => j ∈ D v) (f := fun _ j => e / r k.2 j)
            (by simp)]
          exact prod_congr rfl fun j _ => prod_const _
        rw [hswap, hPT, ← prod_pow]
        refine prod_le_prod₀ (fun j _ => pow_nonneg (pow_nonneg (div_nonneg he0.le (hr0 j)) _) _)
          fun j _ => ?_
        rw [← pow_mul]
        rcases Nat.eq_zero_or_pos (k.2 j) with h0 | h0
        · have : (univ.filter fun v => j ∈ D v) = ∅ := filter_eq_empty_iff.2 fun v _ hv => by
            have := (hDmem v j hv).2
            omega
          simp [h0, this]
        · have h8j : 8 * k.2 j ≤ (univ.filter fun v => j ∈ D v).card := hk2 j ▸ h8 j
          have hne : (univ.filter fun v => j ∈ D v).Nonempty := card_pos.1 (by omega)
          obtain ⟨v, hv⟩ := hne
          have hv' := (mem_filter.1 hv).2
          refine pow_le_pow_right₀ ?_ (by omega)
          rw [le_div_iff₀ (hrpos v j hv'), one_mul]
          exact (hr1 v j hv').trans he1
      set PD : ℝ := ∏ v, ∏ j ∈ D v, r k.2 j with hPD
      have hPD0 : 0 ≤ PD := prod_nonneg fun v _ => prod_nonneg fun j _ => hr0 j
      have hrestrict : ∀ f : Vx p (2 * b) → ℝ, (∀ v, D v = ∅ → f v = 1) →
          ∏ v, f v = ∏ v ∈ Sv, f v := fun f hf =>
        (prod_subset (subset_univ Sv) fun v _ hv =>
          hf v (hout v fun h => hv ((hmemSv v).2 h))).symm
      -- the best edge at each vertex
      have hbest : ∀ v, ∃ j : Fin (C p), v ∈ Sv → j ∈ D v ∧ ∀ i ∈ D v, r k.2 i ≤ r k.2 j := by
        intro v
        by_cases hv : v ∈ Sv
        · obtain ⟨j, hj⟩ := exists_max_image (D v) (r k.2)
            (card_pos.1 (lt_of_lt_of_le two_pos (h2 v ((hmemSv v).1 hv))))
          exact ⟨j, fun _ => hj⟩
        · exact ⟨⟨0, hC⟩, fun h => absurd h hv⟩
      choose J hJ using hbest
      have hJD : ∀ v ∈ Sv, J v ∈ D v := fun v hv => (hJ v hv).1
      have hJmax : ∀ v ∈ Sv, ∀ i ∈ D v, r k.2 i ≤ r k.2 (J v) := fun v hv => (hJ v hv).2
      set Q : Vx p (2 * b) → ℝ := fun v => Real.sqrt (Real.sqrt (r k.2 (J v))) with hQ
      have hQ0 : ∀ v, 0 ≤ Q v := fun v => Real.sqrt_nonneg _
      have hQ4 : ∀ v, Q v ^ 4 = r k.2 (J v) := fun v => by
        rw [show Q v ^ 4 = (Q v ^ 2) ^ 2 by ring, hQ]
        dsimp only
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hr0 _)]
      have hTP : PT * PD ≤ ∏ v ∈ Sv, e ^ C p * Q v ^ 7 := by
        have hR0 : 0 ≤ ∏ v ∈ Sv, e ^ C p * Q v ^ 7 :=
          prod_nonneg fun v _ => mul_nonneg (pow_nonneg he0.le _) (pow_nonneg (hQ0 v) _)
        refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hR0 ?_
        have h1 : (PT * PD) ^ 8 ≤ ∏ v, ∏ j ∈ D v, (e * r k.2 j ^ 7) := by
          rw [mul_pow]
          refine le_trans (mul_le_mul_of_nonneg_right hPT8 (pow_nonneg hPD0 _)) (le_of_eq ?_)
          rw [hPD, ← prod_pow, ← prod_mul_distrib]
          refine prod_congr rfl fun v _ => ?_
          rw [← prod_pow, ← prod_mul_distrib]
          refine prod_congr rfl fun j hj => ?_
          have := (hrpos v j hj).ne'
          field_simp
        refine h1.trans ?_
        rw [hrestrict _ (fun v hv => by rw [hv, prod_empty]), ← prod_pow]
        refine prod_le_prod₀ (fun v _ => prod_nonneg fun j _ =>
          mul_nonneg he0.le (pow_nonneg (hr0 j) _)) fun v hv => ?_
        have htwo : ∏ j ∈ D v, r k.2 j ≤ r k.2 (J v) ^ 2 := by
          have hcard2 := h2 v ((hmemSv v).1 hv)
          have hne : ((D v).erase (J v)).Nonempty := by
            refine card_pos.1 ?_
            rw [card_erase_of_mem (hJD v hv)]
            change 2 ≤ (D v).card at hcard2
            omega
          obtain ⟨i, hi⟩ := hne
          have hiD := mem_of_mem_erase hi
          rw [← mul_prod_erase _ _ (hJD v hv), ← mul_prod_erase _ _ hi, sq]
          refine mul_le_mul_of_nonneg_left ?_ (hr0 _)
          refine le_trans (mul_le_of_le_one_right (hr0 _) ?_) (hJmax v hv i hiD)
          exact prod_le_one₀ (fun j _ => hr0 j) fun j hj =>
            hr1 v j (mem_of_mem_erase (mem_of_mem_erase hj))
        rw [prod_mul_distrib, prod_const, prod_pow]
        have h3 : e ^ (D v).card ≤ (e ^ C p) ^ 8 := by
          rw [← pow_mul]
          refine pow_le_pow_right₀ he1 (le_trans (card_le_univ _) ?_)
          rw [Fintype.card_fin]
          omega
        have h4 : (∏ j ∈ D v, r k.2 j) ^ 7 ≤ (Q v ^ 7) ^ 8 := by
          refine le_trans (pow_le_pow_left₀ (prod_nonneg fun j _ => hr0 j) htwo 7) (le_of_eq ?_)
          rw [← hQ4 v]
          ring
        rw [mul_pow]
        exact mul_le_mul h3 h4 (pow_nonneg (prod_nonneg fun j _ => hr0 j) _)
          (pow_nonneg (pow_nonneg he0.le _) _)
      -- choosing `S`
      have hSle : (Sfam.card : ℝ) ≤ ∏ v ∈ Sv, e * nn p (2 * b) v.1 / k.1 v.1 := by
        rw [hSfam, Fintype.card_piFinset, Nat.cast_prod, hSv, prod_sigma]
        refine prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun i _ => ?_
        dsimp only
        rw [card_powersetCard, card_univ, Fintype.card_fin, prod_const, hk1]
        exact choose_le_exp _ _
      -- the factor of one vertex
      set K : ℝ := e ^ (C p + 1) * 3 * Real.sqrt m * θ with hK
      have hK0 : 0 ≤ K := by rw [hK]; positivity
      have hvert : ∀ v ∈ Sv, (e * nn p (2 * b) v.1 / k.1 v.1) * (e ^ C p * Q v ^ 7)
          ≤ K * ((σ k : ℝ) / k.1 v.1) := by
        intro v hv
        set j := J v with hj
        have hjD : j ∈ D v := hJD v hv
        have hvj := (hDmem v j hjD).1
        have hj0 : j.val ≠ 0 := by
          rw [Fin.lt_def] at hvj
          omega
        have hki : (0 : ℝ) < k.1 v.1 := by
          rw [← hk1]
          exact_mod_cast card_pos.2 ⟨v.2, (hmemSv v).1 hv⟩
        have hμσ : (k.2 j : ℝ) ≤ σ k := by
          have h1 : (univ.filter fun w => j ∈ D w).card ≤ Sv.card := by
            refine card_le_card fun w hw => (hmemSv w).2 ?_
            by_contra h
            have h' : D w = ∅ := hout w h
            simp [h'] at hw
          have h3 : 8 * k.2 j ≤ (univ.filter fun w => j ∈ D w).card := hk2 j ▸ h8 j
          exact_mod_cast (by omega : k.2 j ≤ σ k)
        have hQθ : Q v ≤ θ := by
          refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hθ0 ?_
          rw [hQ4, hθ4]
          exact hrmb v j hjD
        have hn : (nn p (2 * b) v.1 : ℝ) * Q v ^ 6 ≤ 3 * Real.sqrt m * k.2 j := by
          set z : Fin (C p) := ⟨0, hC⟩ with hz
          have h1 : (nn p (2 * b) v.1 : ℝ) ≤ nn p (2 * b) z := by
            exact_mod_cast nn_anti (p := p) (B := 2 * b) (by omega) (i := z) (j := v.1)
              (Fin.le_def.2 (Nat.zero_le _))
          have h2 : (nn p (2 * b) z : ℝ) ^ 2
              ≤ (nn p (2 * b) j : ℝ) ^ 2 * (2 * tt p (2 * b) j) ^ 3 := by
            exact_mod_cast sq_nn_zero_le (p := p) hb1 (z := z) (j := j) rfl hj0
          have hμ : r k.2 j * (nn p (2 * b) j * tt p (2 * b) j) = k.2 j := by
            have := (hNpos j).ne'
            simp only [r]
            push_cast at this ⊢
            rw [div_mul_cancel₀ _ this]
          have ht := hrt v j hjD
          have hq : Q v ^ 4 = r k.2 j := hQ4 v
          have hsq : ((nn p (2 * b) v.1 : ℝ) * Q v ^ 6) ^ 2
              ≤ (3 * Real.sqrt m * k.2 j) ^ 2 := by
            have h3 : (nn p (2 * b) v.1 : ℝ) ^ 2
                ≤ (nn p (2 * b) j : ℝ) ^ 2 * (2 * tt p (2 * b) j) ^ 3 :=
              le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2) h2
            calc ((nn p (2 * b) v.1 : ℝ) * Q v ^ 6) ^ 2
                = (nn p (2 * b) v.1 : ℝ) ^ 2 * (Q v ^ 4) ^ 3 := by ring
              _ ≤ ((nn p (2 * b) j : ℝ) ^ 2 * (2 * tt p (2 * b) j) ^ 3) * (Q v ^ 4) ^ 3 :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = 8 * (r k.2 j * (nn p (2 * b) j * tt p (2 * b) j)) ^ 2
                    * (r k.2 j * tt p (2 * b) j) := by rw [hq]; ring
              _ ≤ 9 * (k.2 j : ℝ) ^ 2 * m := by
                  rw [hμ]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) ht
                    (mul_nonneg (hr0 j) (Nat.cast_nonneg _)) (by positivity)
              _ = (3 * Real.sqrt m * k.2 j) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
                  ring
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
        have h4 : (nn p (2 * b) v.1 : ℝ) * Q v ^ 7 ≤ 3 * Real.sqrt m * σ k * θ := by
          rw [show Q v ^ 7 = Q v ^ 6 * Q v by ring, ← mul_assoc]
          exact mul_le_mul (hn.trans (mul_le_mul_of_nonneg_left hμσ (by positivity))) hQθ
            (hQ0 v) (by positivity)
        have h5 := mul_le_mul_of_nonneg_left h4
          (show 0 ≤ e ^ (C p + 1) / k.1 v.1 by positivity)
        calc (e * nn p (2 * b) v.1 / k.1 v.1) * (e ^ C p * Q v ^ 7)
            = e ^ (C p + 1) / k.1 v.1 * (nn p (2 * b) v.1 * Q v ^ 7) := by ring
          _ ≤ e ^ (C p + 1) / k.1 v.1 * (3 * Real.sqrt m * σ k * θ) := h5
          _ = K * ((σ k : ℝ) / k.1 v.1) := by rw [hK]; ring
      have hratio : ∏ v ∈ Sv, ((σ k : ℝ) / k.1 v.1) ≤ (e ^ C p) ^ σ k := by
        rw [hSv, prod_sigma]
        have h1 : ∀ i : Fin (C p), ∏ _y ∈ S i, ((σ k : ℝ) / k.1 i) ≤ e ^ σ k := by
          intro i
          rw [prod_const, hk1]
          rcases Nat.eq_zero_or_pos (k.1 i) with h0 | h0
          · rw [h0, pow_zero]
            exact one_le_pow₀ he1
          have h0' : (k.1 i : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
          have h2 : (σ k : ℝ) / k.1 i ≤ Real.exp ((σ k : ℝ) / k.1 i) := by
            have := Real.add_one_le_exp ((σ k : ℝ) / k.1 i)
            linarith
          refine le_trans (pow_le_pow_left₀ (by positivity) h2 _) (le_of_eq ?_)
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h0', he, ← Real.exp_nat_mul, mul_one]
        refine le_trans (prod_le_prod₀ (fun i _ => prod_nonneg fun _ _ => by positivity)
          fun i _ => h1 i) (le_of_eq ?_)
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm]
      have hmain : (Sfam.card : ℝ) * (PT * PD) ≤ K ^ σ k * (e ^ C p) ^ σ k := by
        refine le_trans (mul_le_mul hSle hTP (mul_nonneg hPT0 hPD0)
          (prod_nonneg fun v _ => by positivity)) ?_
        rw [← prod_mul_distrib]
        refine le_trans (prod_le_prod₀ (g := fun v => K * ((σ k : ℝ) / k.1 v.1))
          (fun v _ => mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg he0.le _) (pow_nonneg (hQ0 v) _))) hvert) ?_
        rw [prod_mul_distrib, prod_const, hSvc]
        exact mul_le_mul_of_nonneg_left hratio (pow_nonneg hK0 _)
      have hx' : x = K * e ^ C p * 2 ^ C p := by
        rw [hx, hK, cA, ← he]
        ring
      have h2C : (((2 ^ C p) ^ σ k : ℕ) : ℝ) = (2 ^ C p) ^ σ k := by push_cast; rfl
      rw [hN, Nat.cast_mul, Nat.cast_mul, h2C, hx', mul_pow, mul_pow]
      calc (Sfam.card : ℝ) * Tfam.card * (2 ^ C p) ^ σ k * PD
          = (Sfam.card : ℝ) * (Tfam.card * PD) * (2 ^ C p) ^ σ k := by ring
        _ ≤ (Sfam.card : ℝ) * (PT * PD) * (2 ^ C p) ^ σ k := by
            gcongr
        _ ≤ K ^ σ k * (e ^ C p) ^ σ k * (2 ^ C p) ^ σ k :=
            mul_le_mul_of_nonneg_right hmain (by positivity)
    have hNpos : 0 < N := by
      obtain ⟨d, hd, hdk⟩ := mem_image.1 hk
      have hd' : d ∈ data.filter (fun d => key d = k) := mem_filter.2 ⟨hd, hdk⟩
      exact lt_of_lt_of_le (card_pos.2 ⟨d, hd'⟩) hcard
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    calc ∑ d ∈ data with key d = k, pr (Ev d)
        ≤ ∑ d ∈ data with key d = k, x ^ σ k / N := by
          refine sum_le_sum fun d hd => ?_
          rw [le_div_iff₀ hNR, mul_comm]
          exact hbound d hd
      _ = (data.filter fun d => key d = k).card * (x ^ σ k / N) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ N * (x ^ σ k / N) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (div_nonneg (pow_nonneg hx0 _) hNR.le)
      _ = x ^ σ k := mul_div_cancel₀ _ hNR.ne'
  -- summing over the sizes
  set M : ℕ := Fintype.card (Vx p (2 * b)) with hM
  have hσ : ∀ k ∈ data.image key, σ k ∈ Ico 1 (M + 1) ∧ (∀ i, k.1 i ≤ σ k) ∧
      ∀ j, k.2 j ≤ σ k := by
    intro k hk
    obtain ⟨⟨S, T, D⟩, hd, rfl⟩ := mem_image.1 hk
    obtain ⟨⟨v, hv⟩, -, hout, -, -, h8⟩ := (mem_filter.1 hd).2
    have hsum : σ (key (S, T, D)) = (univ.sigma S).card := by
      rw [card_sigma]
    refine ⟨mem_Ico.2 ⟨?_, Nat.lt_succ_of_le ?_⟩, fun i => ?_, fun j => ?_⟩
    · rw [hsum]
      exact card_pos.2 ⟨v, mem_sigma.2 ⟨mem_univ _, hv⟩⟩
    · rw [hsum]
      exact card_le_univ _
    · exact single_le_sum (f := fun i => (S i).card) (fun _ _ => Nat.zero_le _) (mem_univ i)
    · have h1 : (univ.filter fun w => j ∈ D w).card ≤ (univ.sigma S).card := by
        refine card_le_card fun w hw => mem_sigma.2 ⟨mem_univ _, ?_⟩
        by_contra h
        have h' : D w = ∅ := hout w h
        simp [h'] at hw
      have h3 : 8 * (T j).card ≤ (univ.filter fun w => j ∈ D w).card := h8 j
      change (T j).card ≤ σ (key (S, T, D))
      omega
  have hsizes : ∀ a : ℕ, ((data.image key).filter fun k => σ k = a).card ≤ (4 ^ C p) ^ a := by
    intro a
    let box : Finset (Fin (C p) → ℕ) := Fintype.piFinset fun _ => range (a + 1)
    have h1 : ((data.image key).filter fun k => σ k = a) ⊆ box ×ˢ box := by
      intro k hk
      obtain ⟨hk1, rfl⟩ := mem_filter.1 hk
      obtain ⟨-, h2, h3⟩ := hσ k hk1
      simp only [box, mem_product, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
      exact ⟨h2, h3⟩
    refine (card_le_card h1).trans ?_
    have h2 : box.card ≤ (2 ^ a) ^ C p := by
      simp only [box, Fintype.card_piFinset, card_range, prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left a.lt_two_pow_self _
    rw [card_product]
    refine le_trans (Nat.mul_le_mul h2 h2) (le_of_eq ?_)
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm a]
  calc _ ≤ ∑ d ∈ data, pr (Ev d) := pr_le_sum data Ev _ hcover
    _ = ∑ k ∈ data.image key, ∑ d ∈ data with key d = k, pr (Ev d) :=
        (sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem _ hd) _).symm
    _ ≤ ∑ k ∈ data.image key, x ^ σ k := sum_le_sum hfiber
    _ = ∑ a ∈ Ico 1 (M + 1), ∑ k ∈ data.image key with σ k = a, x ^ σ k :=
        (sum_fiberwise_of_maps_to (fun k hk => (hσ k hk).1) _).symm
    _ ≤ ∑ a ∈ Ico 1 (M + 1), (4 ^ C p * x) ^ a := by
        refine sum_le_sum fun a _ => ?_
        rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], sum_const, nsmul_eq_mul,
          mul_pow (4 ^ C p : ℝ) x]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
        exact_mod_cast hsizes a
    _ ≤ (4 ^ C p * x) ^ 1 / (1 - 4 ^ C p * x) :=
        geom_sum_Ico_le_of_lt_one (mul_nonneg (by positivity) hx0) (by linarith)
    _ ≤ 1 / 8 := by
        rw [pow_one, div_le_iff₀ (by linarith)]
        linarith

/-! ### Lemma 3: sparse sets of the projection -/

/-- The slots of `E` whose two base vertices lie in `W`. -/
def spanned (ω : Om p B) (E : Finset (Slot p B)) (W : Finset (Vx p B)) : Finset (Slot p B) :=
  E.filter fun s => s.1.1 ∈ W ∧ hd ω s ∈ W

/-- Some small set of vertices before part `k` spans many edges of the projection. -/
def Dense (ω : Om p B) (m : ℕ) : Prop :=
  ∃ k : Fin (C p), ∃ W : Finset (Vx p B), (∀ v ∈ W, v.1 < k) ∧ W.card ≤ 28 * m * nn p B k ∧
    3 * W.card < 2 * (spanned ω univ W).card

lemma lemma3 {b m : ℕ} (hp : 1 ≤ p) (hb1 : 1 ≤ b) (hmb : 28 * m ≤ b)
    (hbig : 448 * Real.exp 1 ^ 2 * m * (16 * C p) ^ 2 ≤ b) :
    pr (p := p) (B := 2 * b) (fun ω => Dense ω m) ≤ 1 / 8 := by
  classical
  have hC : 0 < C p := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
    simp only [C]
    omega
  have hCR : (0 : ℝ) < C p := by exact_mod_cast hC
  have hpos : ∀ j : Fin (C p), 0 < nn p (2 * b) j * tt p (2 * b) j := fun j =>
    Nat.mul_pos (nn_pos (by omega) j) (tt_pos hb1 j)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set e : ℝ := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  have he3 : e < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  set ρ : ℝ := Real.sqrt (448 * e ^ 2 * m / b) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 448 * e ^ 2 * m / b := Real.sq_sqrt (by positivity)
  have hρC : ρ * (16 * C p) ≤ 1 := by
    have h1 : (ρ * (16 * C p)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, hρ2, one_pow, div_mul_eq_mul_div, div_le_one hbR]
      exact hbig
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one h1
  let Pair := {z : Vx p (2 * b) × Vx p (2 * b) // z.1.1 < z.2.1}
  let slot : Pair → Slot p (2 * b) := fun z => ⟨(z.1.1, z.1.2.1), z.2⟩
  let Ev : Finset Pair → Om p (2 * b) → Prop := fun F ω => ∀ z ∈ F, hd ω (slot z) = z.1.2
  let low : Fin (C p) → Finset (Vx p (2 * b)) := fun k => univ.filter fun v => v.1 < k
  let pairs : Finset (Vx p (2 * b)) → Finset Pair :=
    fun W => univ.filter fun z => z.1.1 ∈ W ∧ z.1.2 ∈ W
  let R : Fin (C p) → Finset ℕ := fun k => Icc 1 (28 * m * nn p (2 * b) k)
  let data := (univ : Finset (Fin (C p))).sigma fun k => (R k).sigma fun r =>
    (powersetCard r (low k)).sigma fun W => powersetCard (3 * r / 2 + 1) (pairs W)
  have hcover : ∀ ω : Om p (2 * b), Dense ω m → ∃ d ∈ data, Ev d.2.2.2 ω := by
    rintro ω ⟨k, W, hW, hWc, hbad⟩
    have hWne : W.Nonempty := by
      rcases W.eq_empty_or_nonempty with rfl | h
      · simp [spanned] at hbad
      · exact h
    let g : Slot p (2 * b) → Pair := fun s =>
      ⟨(s.1.1, hd ω s), s.2⟩
    have hg : Function.Injective g := by
      intro s s' h
      have h1 : (s.1.1, hd ω s) = (s'.1.1, hd ω s') := congrArg Subtype.val h
      rw [Prod.ext_iff] at h1
      exact Subtype.ext (Prod.ext h1.1 (congrArg Sigma.fst h1.2))
    have hsub : (spanned ω univ W).image g ⊆ pairs W := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩
    have hcard : 3 * W.card / 2 + 1 ≤ ((spanned ω univ W).image g).card := by
      rw [card_image_of_injective _ hg]
      omega
    obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq hcard
    refine ⟨⟨k, W.card, W, F⟩, ?_, ?_⟩
    · refine mem_sigma.2 ⟨mem_univ _, mem_sigma.2 ⟨mem_Icc.2 ⟨card_pos.2 hWne, hWc⟩,
        mem_sigma.2 ⟨mem_powersetCard.2 ⟨fun v hv => ?_, rfl⟩,
          mem_powersetCard.2 ⟨hF.trans hsub, hFc⟩⟩⟩⟩
      exact mem_filter.2 ⟨mem_univ _, hW v hv⟩
    · intro z hz
      obtain ⟨s, -, rfl⟩ := mem_image.1 (hF hz)
      rfl
  have hprob : ∀ (i : Fin (C p)) (F : Finset Pair), (∀ z ∈ F, z.1.2.1 ≤ i) →
      pr (Ev F) ≤ (1 / (nn p (2 * b) i : ℝ)) ^ F.card := by
    intro i F hF
    by_cases hinj : Set.InjOn slot F
    · set A : ∀ s : Slot p (2 * b), Finset (Cell p (2 * b) s.1.2) := fun s =>
        univ.filter fun y => ∀ z ∈ F, slot z = s → (⟨s.1.2, y.1⟩ : Vx p (2 * b)) = z.1.2 with hA
      rw [pr_prod hpos (F.image slot) A (Ev F) (fun ω => ?_), prod_image hinj, ← prod_const]
      · refine prod_le_prod₀ (fun z _ => by positivity) fun z hz => ?_
        have hn : (0 : ℝ) < nn p (2 * b) i := by exact_mod_cast nn_pos (p := p) (by omega) i
        have hN : (0 : ℝ) < (nn p (2 * b) z.1.2.1 * tt p (2 * b) z.1.2.1 : ℕ) := by
          exact_mod_cast hpos z.1.2.1
        have h1 : (A (slot z)).card ≤ tt p (2 * b) z.1.2.1 := by
          have hsub : A (slot z) ⊆ ({z.1.2.2} : Finset _) ×ˢ
              (univ : Finset (Fin (tt p (2 * b) z.1.2.1))) := by
            intro y hy
            have h := (mem_filter.1 hy).2 z hz rfl
            refine mem_product.2 ⟨mem_singleton.2 ?_, mem_univ _⟩
            exact eq_of_heq (Sigma.mk.inj h).2
          refine (card_le_card hsub).trans (le_of_eq ?_)
          rw [card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
        have h2 : nn p (2 * b) i ≤ nn p (2 * b) z.1.2.1 :=
          nn_anti (by omega) (hF z hz)
        change ((A (slot z)).card : ℝ) / (nn p (2 * b) z.1.2.1 * tt p (2 * b) z.1.2.1 : ℕ) ≤ _
        rw [div_le_div_iff₀ hN hn, one_mul]
        refine Nat.cast_mul (α := ℝ) _ _ ▸ Nat.cast_le.2 ?_
        rw [mul_comm (nn p (2 * b) z.1.2.1)]
        exact Nat.mul_le_mul h1 h2
      · refine ⟨fun h s hs => ?_, fun h z hz => ?_⟩
        · refine mem_filter.2 ⟨mem_univ _, fun z hz hzs => ?_⟩
          subst hzs
          exact h z hz
        · exact (mem_filter.1 (h _ (mem_image_of_mem _ hz))).2 z hz rfl
    · have h0 : ∀ ω, ¬Ev F ω := by
        refine fun ω h => hinj fun z hz z' hz' hzz => ?_
        have h1 : hd ω (slot z) = hd ω (slot z') := by rw [hzz]
        rw [h z hz, h z' hz'] at h1
        have h2 : z.1.1 = z'.1.1 := congrArg (fun s => s.1.1) hzz
        exact Subtype.ext (Prod.ext h2 h1)
      rw [pr_eq_zero _ h0]
      positivity
  have hterm : ∀ k : Fin (C p), ∀ r ∈ R k,
      ∑ W ∈ powersetCard r (low k), ∑ F ∈ powersetCard (3 * r / 2 + 1) (pairs W), pr (Ev F)
        ≤ ρ ^ r := by
    intro k r hr
    rw [mem_Icc] at hr
    rcases (low k).eq_empty_or_nonempty with h0 | ⟨v0, hv0⟩
    · rw [h0, powersetCard_eq_empty.2 (by rw [card_empty]; omega), sum_empty]
      exact pow_nonneg hρ0 _
    have hk : k.val ≠ 0 := by
      have := (mem_filter.1 hv0).2
      rw [Fin.lt_def] at this
      omega
    have hk' := k.isLt
    set i : Fin (C p) := ⟨k.val - 1, by omega⟩ with hi
    set z0 : Fin (C p) := ⟨0, hC⟩ with hz0
    set P := 3 * r / 2 + 1 with hP
    have hni : (0 : ℝ) < nn p (2 * b) i := by exact_mod_cast nn_pos (p := p) (by omega) i
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr.1
    have hPR : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hlow : (low k).card ≤ 2 * nn p (2 * b) z0 := by
      have h1 : low k ⊆ (Ici z0).sigma fun _ => univ := fun v _ =>
        mem_sigma.2 ⟨mem_Ici.2 (Fin.le_def.2 (Nat.zero_le _)), mem_univ _⟩
      refine (card_le_card h1).trans ?_
      rw [card_sigma]
      simpa using sum_nn_Ici (p := p) hb1 z0
    have hpairs : ∀ W ∈ powersetCard r (low k), (pairs W).card ≤ r ^ 2 := by
      intro W hW
      have hWc := (mem_powersetCard.1 hW).2
      refine le_trans (card_le_card_of_injOn (t := W ×ˢ W) Subtype.val (fun z hz => ?_)
        Subtype.val_injective.injOn) (le_of_eq (by rw [card_product, hWc, sq]))
      exact mem_product.2 (mem_filter.1 (mem_coe.1 hz)).2
    have h1 : ∀ W ∈ powersetCard r (low k),
        ∑ F ∈ powersetCard P (pairs W), pr (Ev F)
          ≤ ((r ^ 2).choose P : ℝ) * (1 / (nn p (2 * b) i : ℝ)) ^ P := by
      intro W hW
      have h2 : ∀ F ∈ powersetCard P (pairs W), pr (Ev F) ≤ (1 / (nn p (2 * b) i : ℝ)) ^ P := by
        intro F hF
        obtain ⟨hFs, hFc⟩ := mem_powersetCard.1 hF
        rw [← hFc]
        refine hprob i F fun z hz => ?_
        have h3 := (mem_powersetCard.1 hW).1 (mem_filter.1 (hFs hz)).2.2
        have h4 := (mem_filter.1 h3).2
        rw [Fin.lt_def] at h4
        rw [Fin.le_def]
        simp only [hi]
        omega
      refine (sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul, card_powersetCard]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose P (hpairs W hW)) (by positivity)
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul, card_powersetCard]
    have hA : (((low k).card.choose r : ℕ) : ℝ) ≤ (e * (2 * nn p (2 * b) z0) / r) ^ r := by
      refine le_trans ?_ (choose_le_exp (2 * nn p (2 * b) z0) r |>.trans (le_of_eq ?_))
      · exact_mod_cast Nat.choose_le_choose r hlow
      · rw [← he]
        push_cast
        rfl
    have hBB : (((r ^ 2).choose P : ℕ) : ℝ) ≤ (2 * r) ^ P := by
      refine (choose_le_exp (r ^ 2) P).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [← he, div_le_iff₀ hPR]
      have h2 : 3 * (r : ℝ) ≤ 2 * P := by exact_mod_cast (by omega : 3 * r ≤ 2 * P)
      have h3 := mul_le_mul_of_nonneg_left (show e * r ≤ 2 * P by nlinarith) hrR.le
      push_cast
      nlinarith
    have hsmall : 2 * (r : ℝ) / nn p (2 * b) i ≤ 1 := by
      rw [div_le_one hni]
      have h2 := nn_mono (p := p) (B := 2 * b) (by omega) (i := i) (j := k)
        (Fin.lt_def.2 (by simp only [hi]; omega))
      have h3 : 2 * r ≤ nn p (2 * b) i := by
        refine le_trans ?_ h2
        calc 2 * r ≤ 2 * (28 * m * nn p (2 * b) k) := Nat.mul_le_mul_left _ hr.2
          _ = 2 * (28 * m) * nn p (2 * b) k := by ring
          _ ≤ 2 * b * nn p (2 * b) k := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast h3
    refine le_trans (mul_le_mul hA (mul_le_mul_of_nonneg_right hBB (by positivity))
      (by positivity) (by positivity)) ?_
    rw [← mul_pow, mul_one_div]
    refine le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg hρ0 _) ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 2, pow_mul (ρ) 2 r, hρ2]
    have h2 : (2 * (r : ℝ) / nn p (2 * b) i) ^ (P * 2) ≤ (2 * (r : ℝ) / nn p (2 * b) i) ^ (3 * r) :=
      pow_le_pow_of_le_one (by positivity) hsmall (by omega)
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
    rw [pow_mul, pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hcube : (nn p (2 * b) i : ℝ) ^ 3
        = (2 * b) * (nn p (2 * b) z0) ^ 2 * nn p (2 * b) k := by
      exact_mod_cast nn_cube (p := p) (B := 2 * b) (z := z0) (i := i) (k := k) rfl
        (by simp only [hi]; omega)
    have hrk : (r : ℝ) ≤ 28 * m * nn p (2 * b) k := by exact_mod_cast hr.2
    have hn0 : (0 : ℝ) < nn p (2 * b) z0 := by exact_mod_cast nn_pos (p := p) (by omega) z0
    have hnk : (0 : ℝ) < nn p (2 * b) k := by exact_mod_cast nn_pos (p := p) (by omega) k
    have h3 : (e * (2 * nn p (2 * b) z0) / r) ^ 2 * (2 * (r : ℝ) / nn p (2 * b) i) ^ 3
        = 32 * e ^ 2 * (nn p (2 * b) z0) ^ 2 * r / (nn p (2 * b) i : ℝ) ^ 3 := by
      have := hrR.ne'
      have := hni.ne'
      field_simp
      ring
    rw [h3, hcube, div_le_div_iff₀ (by positivity) hbR]
    have h4 := mul_le_mul_of_nonneg_left hrk
      (show 0 ≤ 32 * e ^ 2 * (nn p (2 * b) z0 : ℝ) ^ 2 * b by positivity)
    nlinarith [h4]
  have h16 : ρ ≤ 1 / 16 := by
    have h1 : (1 : ℝ) ≤ C p := by exact_mod_cast hC
    nlinarith
  calc _ ≤ ∑ d ∈ data, pr (Ev d.2.2.2) := pr_le_sum data (fun d => Ev d.2.2.2) _ hcover
    _ = ∑ k, ∑ r ∈ R k, ∑ W ∈ powersetCard r (low k),
          ∑ F ∈ powersetCard (3 * r / 2 + 1) (pairs W), pr (Ev F) := by
        simp only [data, sum_sigma]
    _ ≤ ∑ k, ∑ r ∈ R k, ρ ^ r := sum_le_sum fun k _ => sum_le_sum fun r hr => hterm k r hr
    _ ≤ ∑ _k : Fin (C p), 2 * ρ := by
        refine sum_le_sum fun k _ => ?_
        have h1 : R k = Ico 1 (28 * m * nn p (2 * b) k + 1) := by
          ext a
          simp only [R, mem_Icc, mem_Ico]
          omega
        rw [h1]
        refine (geom_sum_Ico_le_of_lt_one hρ0 (by linarith)).trans ?_
        rw [pow_one, div_le_iff₀ (by linarith)]
        nlinarith
    _ ≤ 1 / 8 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

/-! ### The subgraphs of the random graph -/

/-- A set of slots without a core splits into a part in which every vertex is chosen at most
seven times and a part with at most one slot at every base vertex. -/
lemma peel (ω : Om p B) (P : Finset (Slot p B))
    (h : ∀ R ⊆ P, R.Nonempty →
      (∀ s ∈ R, 8 ≤ (R.filter fun s' => tgt ω s' = tgt ω s).card) →
      (∀ s ∈ R, 2 ≤ (R.filter fun s' => s'.1.1 = s.1.1).card) → False) :
    ∃ P₁ P₂ : Finset (Slot p B), P ⊆ P₁ ∪ P₂ ∧
      (∀ u, (P₁.filter fun s => tgt ω s = u).card ≤ 7) ∧
      ∀ v, (P₂.filter fun s => s.1.1 = v).card ≤ 1 := by
  classical
  induction P using Finset.strongInduction with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, ∅, by simp, by simp, by simp⟩
    have step : ∀ E : Finset (Slot p B), E.Nonempty → E ⊆ P →
        ∃ P₁ P₂ : Finset (Slot p B), P \ E ⊆ P₁ ∪ P₂ ∧
          (∀ u, (P₁.filter fun s => tgt ω s = u).card ≤ 7) ∧
          ∀ v, (P₂.filter fun s => s.1.1 = v).card ≤ 1 := fun E hE hEP =>
      ih _ (sdiff_ssubset hEP hE) fun R hR => h R (hR.trans sdiff_subset)
    by_cases h1 : ∃ s ∈ P, (P.filter fun s' => tgt ω s' = tgt ω s).card < 8
    · obtain ⟨s, hs, hc⟩ := h1
      obtain ⟨P₁, P₂, hsub, h7, h1⟩ := step (P.filter fun s' => tgt ω s' = tgt ω s)
        ⟨s, mem_filter.2 ⟨hs, rfl⟩⟩ (filter_subset _ _)
      -- the removed vertex does not occur among the others
      refine ⟨(P₁.filter fun s' => tgt ω s' ≠ tgt ω s) ∪
        (P.filter fun s' => tgt ω s' = tgt ω s), P₂, fun x hx => ?_, fun u => ?_, h1⟩
      · by_cases hxs : tgt ω x = tgt ω s
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, hxs⟩))
        · have : x ∈ P \ P.filter fun s' => tgt ω s' = tgt ω s :=
            mem_sdiff.2 ⟨hx, fun h => hxs (mem_filter.1 h).2⟩
          rcases mem_union.1 (hsub this) with h' | h'
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h', hxs⟩))
          · exact mem_union_right _ h'
      · by_cases hu : u = tgt ω s
        · refine le_trans (card_le_card (t := P.filter fun s' => tgt ω s' = tgt ω s)
            fun x hx => ?_) (by omega)
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          rcases mem_union.1 hx1 with h' | h'
          · exact absurd (hx2.trans hu) (mem_filter.1 h').2
          · exact h'
        · refine le_trans (card_le_card (t := P₁.filter fun s' => tgt ω s' = u)
            fun x hx => ?_) (h7 u)
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          rcases mem_union.1 hx1 with h' | h'
          · exact mem_filter.2 ⟨(mem_filter.1 h').1, hx2⟩
          · exact absurd (hx2.symm.trans (mem_filter.1 h').2) hu
    by_cases h2 : ∃ s ∈ P, (P.filter fun s' => s'.1.1 = s.1.1).card < 2
    · obtain ⟨s, hs, hc⟩ := h2
      obtain ⟨P₁, P₂, hsub, h7, h1⟩ := step (P.filter fun s' => s'.1.1 = s.1.1)
        ⟨s, mem_filter.2 ⟨hs, rfl⟩⟩ (filter_subset _ _)
      refine ⟨P₁, (P₂.filter fun s' => s'.1.1 ≠ s.1.1) ∪
        (P.filter fun s' => s'.1.1 = s.1.1), fun x hx => ?_, h7, fun v => ?_⟩
      · by_cases hxs : x.1.1 = s.1.1
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hx, hxs⟩))
        · have : x ∈ P \ P.filter fun s' => s'.1.1 = s.1.1 :=
            mem_sdiff.2 ⟨hx, fun h => hxs (mem_filter.1 h).2⟩
          rcases mem_union.1 (hsub this) with h' | h'
          · exact mem_union_left _ h'
          · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨h', hxs⟩))
      · by_cases hv : v = s.1.1
        · refine le_trans (card_le_card (t := P.filter fun s' => s'.1.1 = s.1.1)
            fun x hx => ?_) (by omega)
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          rcases mem_union.1 hx1 with h' | h'
          · exact absurd (hx2.trans hv) (mem_filter.1 h').2
          · exact h'
        · refine le_trans (card_le_card (t := P₂.filter fun s' => s'.1.1 = v)
            fun x hx => ?_) (h1 v)
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          rcases mem_union.1 hx1 with h' | h'
          · exact mem_filter.2 ⟨(mem_filter.1 h').1, hx2⟩
          · exact absurd (hx2.symm.trans (mem_filter.1 h').2) hv
    push Not at h1 h2
    exact (h P Subset.rfl hne h1 h2).elim

/-- The deterministic part: without cores and dense sets, `K_{s,t}`-free subgraphs are
`(s + 8)`-colourable. -/
lemma colorable_of_good {b s t : ℕ} (hb1 : 1 ≤ b) (hs : 1 ≤ s) (ω : Om p (2 * b))
    (hcore : ¬HasCore ω ((t - 1) * (C p - 1).choose s + 1))
    (hdense : ¬Dense ω ((t - 1) * (C p - 1).choose s + 1))
    (H : SimpleGraph (Ux p (2 * b))) (hH : H ≤ Gr ω)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free H) : H.Colorable (s + 8) := by
  classical
  set m := (t - 1) * (C p - 1).choose s + 1 with hm
  let outs : Ux p (2 * b) → Finset (Ux p (2 * b)) :=
    fun u => univ.filter fun w => H.Adj u w ∧ u.1 < w.1
  set X : Finset (Ux p (2 * b)) := univ.filter fun u => s ≤ (outs u).card with hX
  have hstep : ∀ u w, H.Adj u w → u.1 < w.1 → Out ω u w := by
    intro u w h hlt
    rcases Gr_adj.1 (hH h) with h' | h'
    · exact h'
    · exact absurd h'.lt (not_lt.2 hlt.le)
  have hpart : ∀ u w, H.Adj u w → u.1 ≠ w.1 := by
    intro u w h he
    rcases Gr_adj.1 (hH h) with h' | h'
    · exact h'.lt.ne he
    · exact h'.lt.ne he.symm
  -- few vertices of a fibre keep `s` out-neighbours
  have hfibX : ∀ v : Vx p (2 * b), (X.filter fun u => fib u = v).card ≤ m := by
    intro v
    set Y := X.filter fun u => fib u = v with hY
    set Ov : Finset (Ux p (2 * b)) :=
      (univ.filter fun sl : Slot p (2 * b) => sl.1.1 = v).image (tgt ω) with hOv
    have hOvc : Ov.card ≤ C p - 1 := by
      refine card_image_le.trans ?_
      refine le_trans (card_le_card_of_injOn (t := univ.erase v.1) (fun sl => sl.1.2)
        (fun sl hsl => ?_) ?_) (by simp)
      · have h1 := (mem_filter.1 (mem_coe.1 hsl)).2
        have h2 := sl.2
        rw [h1] at h2
        exact mem_coe.2 (mem_erase.2 ⟨h2.ne', mem_univ _⟩)
      · intro a ha c hc hac
        have h1 := (mem_filter.1 (mem_coe.1 ha)).2
        have h2 := (mem_filter.1 (mem_coe.1 hc)).2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) hac)
    have hN : ∀ u ∈ Y, ∃ A, A ⊆ outs u ∧ A.card = s := fun u hu =>
      exists_subset_card_eq (mem_filter.1 (mem_filter.1 hu).1).2
    choose! N hNsub hNcard using hN
    have houts : ∀ u ∈ Y, outs u ⊆ Ov := by
      intro u hu w hw
      obtain ⟨sl, h1, h2⟩ := hstep u w (mem_filter.1 hw).2.1 (mem_filter.1 hw).2.2
      exact mem_image.2 ⟨sl, mem_filter.2 ⟨mem_univ _, h1.trans (mem_filter.1 hu).2⟩, h2⟩
    have hmaps : ∀ u ∈ Y, N u ∈ powersetCard s Ov := fun u hu =>
      mem_powersetCard.2 ⟨(hNsub u hu).trans (houts u hu), hNcard u hu⟩
    have hfib : ∀ A ∈ powersetCard s Ov, (Y.filter fun u => N u = A).card ≤ t - 1 := by
      intro A hA
      by_contra hcon
      obtain ⟨Z, hZ, hZc⟩ := exists_subset_card_eq
        (show t ≤ (Y.filter fun u => N u = A).card by omega)
      have hAc := (mem_powersetCard.1 hA).2
      let fa : Fin s ≃ A := (A.equivFinOfCardEq hAc).symm
      let fz : Fin t ≃ Z := (Z.equivFinOfCardEq hZc).symm
      have hadj : ∀ (i : Fin s) (j : Fin t), H.Adj (fz j).1 (fa i).1 ∧ (fz j).1.1 < (fa i).1.1 := by
        intro i j
        obtain ⟨hzY, hzA⟩ := mem_filter.1 (hZ (fz j).2)
        have : (fa i).1 ∈ outs (fz j).1 := hNsub _ hzY (hzA ▸ (fa i).2)
        exact (mem_filter.1 this).2
      refine hfree ⟨⟨⟨Sum.elim (fun i => (fa i).1) (fun j => (fz j).1), ?_⟩, ?_⟩⟩
      · rintro (i | j) (i' | j') h
        · simp at h
        · exact (hadj i j').1.symm
        · exact (hadj i' j).1
        · simp at h
      · rintro (i | j) (i' | j') h
        · exact congrArg _ (fa.injective (Subtype.ext h))
        · have h' : (fa i).1 = (fz j').1 := h
          have := (hadj i j').2
          rw [h'] at this
          exact absurd this (lt_irrefl _)
        · have h' : (fz j).1 = (fa i').1 := h
          have := (hadj i' j).2
          rw [h'] at this
          exact absurd this (lt_irrefl _)
        · exact congrArg _ (fz.injective (Subtype.ext h))
    have h1 := card_le_mul_card_image_of_maps_to hmaps (t - 1) hfib
    rw [card_powersetCard] at h1
    have h2 := Nat.mul_le_mul_left (t - 1) (Nat.choose_le_choose s hOvc)
    omega
  -- splitting the pairs
  set P : Finset (Slot p (2 * b)) := univ.filter fun sl => tgt ω sl ∈ X with hP
  have hnocore : ∀ R ⊆ P, R.Nonempty →
      (∀ sl ∈ R, 8 ≤ (R.filter fun s' => tgt ω s' = tgt ω sl).card) →
      (∀ sl ∈ R, 2 ≤ (R.filter fun s' => s'.1.1 = sl.1.1).card) → False := by
    intro R hR hne h8 h2
    refine hcore ⟨R, hne, fun w => ?_, h8, h2⟩
    refine le_trans (card_le_card fun u hu => ?_) (hfibX w)
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    obtain ⟨sl, hsl, rfl⟩ := mem_image.1 hu1
    exact mem_filter.2 ⟨(mem_filter.1 (hR hsl)).2, hu2⟩
  obtain ⟨P₁, P₂, hsub, h7, h1⟩ := peel ω P hnocore
  set Q₁ := P ∩ P₁ with hQ₁
  have hindeg : ∀ w : Vx p (2 * b), (Q₁.filter fun sl => hd ω sl = w).card ≤ 7 * m := by
    intro w
    have h2 := card_le_mul_card_image (f := tgt ω) (Q₁.filter fun sl => hd ω sl = w) 7
      fun u _ => by
        refine le_trans (card_le_card fun sl hsl => ?_) (h7 u)
        obtain ⟨h3, h4⟩ := mem_filter.1 hsl
        exact mem_filter.2 ⟨(mem_inter.1 (mem_filter.1 h3).1).2, h4⟩
    refine h2.trans (Nat.mul_le_mul_left _ (le_trans (card_le_card fun u hu => ?_) (hfibX w)))
    obtain ⟨sl, hsl, rfl⟩ := mem_image.1 hu
    obtain ⟨h3, h4⟩ := mem_filter.1 hsl
    exact mem_filter.2 ⟨(mem_filter.1 (mem_inter.1 h3).1).2, h4⟩
  have hQ1 : ∀ W : Finset (Vx p (2 * b)), W.Nonempty → (spanned ω Q₁ W).card < 3 * W.card := by
    intro W hW
    have hWpos := card_pos.2 hW
    have hm1 : 1 ≤ m := by omega
    have hex : ∃ a, 14 * m * (W.filter fun v => a ≤ v.1.val).card < W.card := by
      refine ⟨C p, ?_⟩
      rw [filter_eq_empty_iff.2 fun v _ => not_le.2 v.1.isLt]
      simpa using hWpos
    set a := Nat.find hex with ha
    have haspec := Nat.find_spec hex
    have haC : a ≤ C p := Nat.find_min' hex (by
      rw [filter_eq_empty_iff.2 fun v _ => not_le.2 v.1.isLt]
      simpa using hWpos)
    have ha0 : a ≠ 0 := by
      intro h0
      rw [← ha, h0] at haspec
      rw [filter_true_of_mem (fun v _ => Nat.zero_le _)] at haspec
      have := Nat.le_mul_of_pos_left W.card (show 0 < 14 * m by omega)
      omega
    set k : Fin (C p) := ⟨a - 1, by omega⟩ with hk
    have hmin : W.card ≤ 14 * m * (W.filter fun v => a - 1 ≤ v.1.val).card :=
      not_lt.1 (Nat.find_min hex (show a - 1 < Nat.find hex by omega))
    have hsmall : W.card ≤ 28 * m * nn p (2 * b) k := by
      have h2 : (W.filter fun v => a - 1 ≤ v.1.val).card ≤ 2 * nn p (2 * b) k := by
        have h3 : (W.filter fun v => a - 1 ≤ v.1.val) ⊆ (Ici k).sigma fun _ => univ := by
          intro v hv
          exact mem_sigma.2 ⟨mem_Ici.2 (Fin.le_def.2 (mem_filter.1 hv).2), mem_univ _⟩
        refine (card_le_card h3).trans ?_
        rw [card_sigma]
        simpa using sum_nn_Ici (p := p) hb1 k
      refine (hmin.trans (Nat.mul_le_mul_left _ h2)).trans (le_of_eq ?_)
      ring
    set Xs := W.filter fun v => v.1 < k with hXs
    set Z := W.filter fun v => k < v.1 with hZ
    have hZc : 14 * m * Z.card < W.card := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card fun v hv => ?_)) haspec
      obtain ⟨h2, h3⟩ := mem_filter.1 hv
      rw [Fin.lt_def] at h3
      simp only [hk] at h3
      exact mem_filter.2 ⟨h2, show a ≤ v.1.val by omega⟩
    have hXc : Xs.card ≤ W.card := card_filter_le _ _
    have hX2 : 2 * (spanned ω univ Xs).card ≤ 3 * Xs.card := by
      by_contra hcon
      exact hdense ⟨k, Xs, fun v hv => (mem_filter.1 hv).2, hXc.trans hsmall, by omega⟩
    set E := spanned ω Q₁ W with hE
    have hmemE : ∀ sl ∈ E, sl ∈ Q₁ ∧ sl.1.1 ∈ W ∧ hd ω sl ∈ W ∧ sl.1.1.1 < (hd ω sl).1 := by
      intro sl hsl
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 hsl
      exact ⟨h2, h3, h4, sl.2⟩
    have hA : (E.filter fun sl => (hd ω sl).1 < k).card ≤ (spanned ω univ Xs).card := by
      refine card_le_card fun sl hsl => ?_
      obtain ⟨h2, h3⟩ := mem_filter.1 hsl
      obtain ⟨-, h4, h5, h6⟩ := hmemE sl h2
      exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨h4, h6.trans h3⟩, mem_filter.2 ⟨h5, h3⟩⟩
    have hB : (E.filter fun sl => (hd ω sl).1 = k).card ≤ Xs.card := by
      refine card_le_card_of_injOn (fun sl => sl.1.1) (fun sl hsl => ?_) ?_
      · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hsl)
        obtain ⟨-, h4, -, h6⟩ := hmemE sl h2
        exact mem_coe.2 (mem_filter.2 ⟨h4, h3 ▸ h6⟩)
      · intro c hc d hd' hcd
        have h2 := (mem_filter.1 (mem_coe.1 hc)).2
        have h3 := (mem_filter.1 (mem_coe.1 hd')).2
        exact Subtype.ext (Prod.ext hcd (h2.trans h3.symm))
    have hD : (E.filter fun sl => k < (hd ω sl).1).card ≤ 7 * m * Z.card := by
      refine card_le_mul_card_image_of_maps_to (f := hd ω) (t := Z) (fun sl hsl => ?_) _
        (fun w _ => le_trans (card_le_card fun sl hsl => ?_) (hindeg w))
      · obtain ⟨h2, h3⟩ := mem_filter.1 hsl
        exact mem_filter.2 ⟨(hmemE sl h2).2.2.1, h3⟩
      · obtain ⟨h2, h3⟩ := mem_filter.1 hsl
        exact mem_filter.2 ⟨(hmemE sl (mem_filter.1 h2).1).1, h3⟩
    have hsplit : E.card ≤ (E.filter fun sl => (hd ω sl).1 < k).card
        + (E.filter fun sl => (hd ω sl).1 = k).card
        + (E.filter fun sl => k < (hd ω sl).1).card := by
      refine le_trans (card_le_card (t := (E.filter fun sl => (hd ω sl).1 < k) ∪
        (E.filter fun sl => (hd ω sl).1 = k) ∪ (E.filter fun sl => k < (hd ω sl).1))
        fun sl hsl => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rcases lt_trichotomy (hd ω sl).1 k with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hsl, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hsl, h⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hsl, h⟩)
    have h14 : 14 * m * Z.card = 2 * (7 * m * Z.card) := by ring
    omega
  have hQ : ∀ W : Finset (Vx p (2 * b)), W.Nonempty → (spanned ω P W).card < 4 * W.card := by
    intro W hW
    have h2 : (spanned ω (P ∩ P₂) W).card ≤ W.card := by
      refine card_le_card_of_injOn (fun sl => sl.1.1) (fun sl hsl => ?_) ?_
      · exact mem_coe.2 (mem_filter.1 (mem_coe.1 hsl)).2.1
      · intro c hc d hd' hcd
        have h3 := (mem_inter.1 (mem_filter.1 (mem_coe.1 hc)).1).2
        have h4 := (mem_inter.1 (mem_filter.1 (mem_coe.1 hd')).1).2
        exact card_le_one.1 (h1 c.1.1) c (mem_filter.2 ⟨h3, rfl⟩) d (mem_filter.2 ⟨h4, hcd.symm⟩)
    have h3 : spanned ω P W ⊆ spanned ω Q₁ W ∪ spanned ω (P ∩ P₂) W := by
      intro sl hsl
      obtain ⟨h4, h5⟩ := mem_filter.1 hsl
      rcases mem_union.1 (hsub h4) with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_inter.2 ⟨h4, h⟩, h5⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_inter.2 ⟨h4, h⟩, h5⟩)
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    have h5 := hQ1 W hW
    omega
  -- eight colours for the projection
  let Q : SimpleGraph (Vx p (2 * b)) :=
    SimpleGraph.fromRel fun v w => ∃ sl ∈ P, sl.1.1 = v ∧ hd ω sl = w
  have hQcol : Q.Colorable 8 := by
    refine colorable_of_degenerate Q 8 fun W hW => ?_
    set E := spanned ω P W with hE
    have hdeg : ∀ v ∈ W, (W.filter (Q.Adj v)).card
        ≤ (E.filter fun sl => sl.1.1 = v).card + (E.filter fun sl => hd ω sl = v).card := by
      intro v hv
      have h2 : W.filter (Q.Adj v) ⊆ (E.filter fun sl => sl.1.1 = v).image (hd ω) ∪
          (E.filter fun sl => hd ω sl = v).image (fun sl => sl.1.1) := by
        intro w hw
        obtain ⟨hwW, -, h | h⟩ := mem_filter.1 hw
        · obtain ⟨sl, hsl, h3, h4⟩ := h
          refine mem_union_left _ (mem_image.2 ⟨sl, mem_filter.2 ⟨mem_filter.2 ⟨hsl, ?_⟩, h3⟩, h4⟩)
          exact ⟨h3 ▸ hv, h4 ▸ hwW⟩
        · obtain ⟨sl, hsl, h3, h4⟩ := h
          refine mem_union_right _ (mem_image.2 ⟨sl, mem_filter.2 ⟨mem_filter.2 ⟨hsl, ?_⟩, h4⟩, h3⟩)
          exact ⟨h3 ▸ hwW, h4 ▸ hv⟩
      exact (card_le_card h2).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le))
    have hsum : ∑ v ∈ W, (W.filter (Q.Adj v)).card < ∑ _v ∈ W, 8 := by
      refine lt_of_le_of_lt (sum_le_sum hdeg) ?_
      rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter,
        sum_card_fiberwise_eq_card_filter, sum_const, smul_eq_mul]
      have h2 := card_filter_le E fun sl => sl.1.1 ∈ W
      have h3 := card_filter_le E fun sl => hd ω sl ∈ W
      have h4 : E.card < 4 * W.card := hQ W hW
      omega
    exact exists_lt_of_sum_lt hsum
  obtain ⟨c⟩ := hQcol
  -- `s` colours for the other vertices
  let HY : SimpleGraph (Ux p (2 * b)) :=
    { Adj := fun u w => H.Adj u w ∧ u ∉ X ∧ w ∉ X
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hYcol : HY.Colorable s := by
    refine colorable_of_degenerate HY s fun W hW => ?_
    obtain ⟨u, hu, hmin⟩ := exists_min_image W (fun u => u.1) hW
    refine ⟨u, hu, ?_⟩
    by_cases huX : u ∈ X
    · rw [filter_eq_empty_iff.2 fun w _ (h : HY.Adj u w) => h.2.1 huX, card_empty]
      omega
    have h2 : W.filter (HY.Adj u) ⊆ outs u := by
      intro w hw
      obtain ⟨hwW, h3⟩ := mem_filter.1 hw
      have h4 : H.Adj u w := h3.1
      exact mem_filter.2 ⟨mem_univ _, h4, lt_of_le_of_ne (hmin w hwW) (hpart u w h4)⟩
    refine lt_of_le_of_lt (card_le_card h2) (not_le.1 fun h => huX ?_)
    exact mem_filter.2 ⟨mem_univ _, h⟩
  obtain ⟨cY⟩ := hYcol
  -- both colourings together
  let col : Ux p (2 * b) → Fin s ⊕ Fin 8 :=
    fun u => if u ∈ X then Sum.inr (c (fib u)) else Sum.inl (cY u)
  have hcX : ∀ u w, H.Adj u w → u.1 < w.1 → w ∈ X → c (fib u) ≠ c (fib w) := by
    intro u w h hlt hw
    obtain ⟨sl, h2, h3⟩ := hstep u w h hlt
    have hslP : sl ∈ P := mem_filter.2 ⟨mem_univ _, h3 ▸ hw⟩
    refine c.valid ⟨fun he => hlt.ne (congrArg (fun v : Vx p (2 * b) => v.1) he), Or.inl ⟨sl, hslP, h2, ?_⟩⟩
    rw [hd, h3]
  have hcol : ∀ {u w}, H.Adj u w → col u ≠ col w := by
    intro u w h
    simp only [col]
    split_ifs with hu hw hw
    · intro he
      replace he := Sum.inr_injective he
      rcases lt_or_gt_of_ne (hpart u w h) with hlt | hlt
      · exact hcX u w h hlt hw he
      · exact hcX w u h.symm hlt hu he.symm
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · intro he
      exact cY.valid (show HY.Adj u w from ⟨h, hu, hw⟩) (Sum.inl_injective he)
  have := (Coloring.mk col fun {u w} h => hcol h).colorable
  simpa using this

/-! ### The theorems -/

/-- **Theorem 2.** For all `s, t ≥ 1` and `q` there is a finite graph with fractional chromatic
number greater than `q` whose `K_{s,t}`-free subgraphs are all `(s + 8)`-colourable. -/
theorem exists_graph_kst_free_colorable (s t q : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (q : ℝ) < fracChromaticNumber G ∧
      ∀ H : G.Subgraph, (completeBipartiteGraph (Fin s) (Fin t)).Free H.coe →
        H.coe.Colorable (s + 8) := by
  classical
  set p := q + 1 with hpq
  have hp : 1 ≤ p := by omega
  set m := (t - 1) * (C p - 1).choose s + 1 with hm
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 1 + 8 * C p + 28 * m + (m : ℝ) * (16 * 4 ^ C p * cA p m) ^ 4
      + 448 * Real.exp 1 ^ 2 * m * (16 * C p) ^ 2 ≤ b := exists_nat_ge _
  have h4 : 0 ≤ (m : ℝ) * (16 * 4 ^ C p * cA p m) ^ 4 :=
    mul_nonneg (Nat.cast_nonneg _) (Even.pow_nonneg (by decide) _)
  have h5 : 0 ≤ 448 * Real.exp 1 ^ 2 * m * (16 * C p : ℝ) ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ 8 * (C p : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ 28 * (m : ℝ) := by positivity
  have hbn : 1 + 8 * C p + 28 * m ≤ b := by
    have : (1 : ℝ) + 8 * (C p : ℝ) + 28 * (m : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hb1 : 1 ≤ b := by omega
  have hbig2 : (m : ℝ) * (16 * 4 ^ C p * cA p m) ^ 4 ≤ b := by linarith
  have hbig3 : 448 * Real.exp 1 ^ 2 * m * (16 * C p : ℝ) ^ 2 ≤ b := by linarith
  have hne : Nonempty (Om p (2 * b)) :=
    ⟨fun sl => (⟨0, nn_pos (by omega) _⟩, ⟨0, tt_pos hb1 _⟩)⟩
  have l1 := lemma1 (p := p) (b := b) hp (by omega)
  have l2 := lemma2 (p := p) (b := b) (m := m) hp hb1 (by omega) hbig2
  have l3 := lemma3 (p := p) (b := b) (m := m) hp hb1 (by omega) hbig3
  obtain ⟨ω, hind, hcore, hdense⟩ := exists_not_of_pr _ _ _
    (lt_of_le_of_lt (add_le_add (add_le_add l1 l2) l3) (by norm_num))
  set e := Fintype.equivFin (Ux p (2 * b)) with he
  refine ⟨_, (Gr ω).comap e.symm, ?_, fun H hfree => ?_⟩
  · have hpos : ∀ j : Fin (C p), 0 < nn p (2 * b) j * tt p (2 * b) j := fun j =>
      Nat.mul_pos (nn_pos (by omega) j) (tt_pos hb1 j)
    let μ : Ux p (2 * b) → ℝ := fun u => 1 / (nn p (2 * b) u.1 * tt p (2 * b) u.1 : ℕ)
    have hμsum : ∀ I : Finset (Ux p (2 * b)),
        ∑ u ∈ I, μ u = ∑ j, wt (univ.filter fun z => (⟨j, z⟩ : Ux p (2 * b)) ∈ I) := by
      intro I
      have hI : univ.sigma (fun j => univ.filter fun z => (⟨j, z⟩ : Ux p (2 * b)) ∈ I) = I := by
        ext u
        simp
      conv_lhs => rw [← hI]
      rw [sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      simp only [μ, wt, sum_const, nsmul_eq_mul, mul_one_div]
    have htot : ∑ u, μ u = C p := by
      rw [hμsum]
      have : ∀ j : Fin (C p), wt (univ.filter fun z => (⟨j, z⟩ : Ux p (2 * b)) ∈ univ) = 1 := by
        intro j
        unfold wt
        rw [filter_true_of_mem fun _ _ => mem_univ _, card_univ, card_Cell, div_self]
        exact_mod_cast (hpos j).ne'
      rw [sum_congr rfl fun j _ => this j]
      simp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hbound := le_fracChromaticNumber ((Gr ω).comap e.symm) (fun x => μ (e.symm x))
      (fun x => by simp only [μ]; positivity) (16 * p) (by positivity) fun I hI => by
        have h1 : ∑ x ∈ I, μ (e.symm x) = ∑ u ∈ I.image e.symm, μ u :=
          (sum_image e.symm.injective.injOn).symm
        rw [h1, hμsum]
        refine not_lt.1 fun h => hind ⟨I.image e.symm, ?_, h⟩
        intro u hu w hw huw hadj
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hu)
        obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hw)
        exact hI (mem_coe.2 hx) (mem_coe.2 hy) (fun h => huw (h ▸ rfl)) hadj
    rw [Equiv.sum_comp e.symm μ, htot] at hbound
    have h1 : (C p : ℝ) / (16 * p) = p := by
      simp only [C]
      push_cast
      field_simp
    rw [h1] at hbound
    refine lt_of_lt_of_le ?_ hbound
    exact_mod_cast (by omega : q < p)
  · let H' : SimpleGraph (Ux p (2 * b)) := H.spanningCoe.comap e
    have hle : H' ≤ Gr ω := by
      intro u w h
      have h1 := H.adj_sub h
      simpa using h1
    have hfree' : (completeBipartiteGraph (Fin s) (Fin t)).Free H' := by
      rintro ⟨f⟩
      have hv : ∀ x, e (f x) ∈ H.verts := by
        intro x
        have : ∃ y, (completeBipartiteGraph (Fin s) (Fin t)).Adj x y := by
          rcases x with i | j
          · exact ⟨Sum.inr ⟨0, ht⟩, by simp⟩
          · exact ⟨Sum.inl ⟨0, hs⟩, by simp⟩
        obtain ⟨y, hy⟩ := this
        exact H.edge_vert (f.toHom.map_adj hy)
      refine hfree ⟨⟨⟨fun x => ⟨e (f x), hv x⟩, fun {x y} h => ?_⟩, fun x y h => ?_⟩⟩
      · exact f.toHom.map_adj h
      · exact f.injective (e.injective (congrArg Subtype.val h))
    have hcol := colorable_of_good hb1 hs ω hcore hdense H' hle hfree'
    refine hcol.of_hom (⟨fun v => e.symm v.val, fun {u w} h => ?_⟩ : H.coe →g H')
    change H.Adj (e (e.symm u.val)) (e (e.symm w.val))
    simpa using h

/-- **Theorem 1.** For every `q` there is a finite graph with fractional chromatic number greater
than `q` in which every subgraph without a four-cycle is `10`-colourable. -/
theorem exists_graph_c4_free_colorable (q : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (q : ℝ) < fracChromaticNumber G ∧
      ∀ H : G.Subgraph, (cycleGraph 4).Free H.coe → H.coe.Colorable 10 := by
  obtain ⟨n, G, hχ, h⟩ := exists_graph_kst_free_colorable 2 2 q (by norm_num) (by norm_num)
  refine ⟨n, G, hχ, fun H hfree => h H fun h22 => hfree (IsContained.trans ?_ h22)⟩
  let f : Fin 4 → Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
  have hf : ∀ x y, (cycleGraph 4).Adj x y →
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (f x) (f y) := by
    unfold completeBipartiteGraph
    decide
  have hinj : Function.Injective f := by decide
  exact ⟨⟨⟨f, fun {x y} => hf x y⟩, hinj⟩⟩

/-- Conjecture 4 of Mohar and Wu for girth `g`. -/
def MoharWuConjecture (g : ℕ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∃ k : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), k ≤ fracChromaticNumber G →
    ∃ H : G.Subgraph, (g : ℕ∞) ≤ H.coe.egirth ∧ x ≤ fracChromaticNumber H.coe

lemma free_c4_of_egirth {V : Type*} {G : SimpleGraph V} (h : (5 : ℕ∞) ≤ G.egirth) :
    (cycleGraph 4).Free G := by
  rintro ⟨f⟩
  have h01 : G.Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : G.Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h23 : G.Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have h30 : G.Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have hne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij he => hij (f.injective he)
  let w : G.Walk (f 0) (f 0) := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hw : w.IsCycle := by
    simp only [w, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.isPath_iff_nil,
      Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or, and_true, Sym2.eq_iff]
    have h1 := hne 0 1 (by decide)
    have h2 := hne 0 2 (by decide)
    have h3 := hne 0 3 (by decide)
    have h4 := hne 1 2 (by decide)
    have h5 := hne 1 3 (by decide)
    have h6 := hne 2 3 (by decide)
    simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm]
  have h4 : (5 : ℕ∞) ≤ (4 : ℕ) := le_egirth.1 h (f 0) w hw
  have : (5 : ℕ) ≤ 4 := by exact_mod_cast h4
  omega

/-- The conjecture of Mohar and Wu is false for every girth at least five. -/
theorem not_moharWuConjecture (g : ℕ) (hg : 5 ≤ g) : ¬MoharWuConjecture g := by
  intro h
  obtain ⟨k, hk⟩ := h 11 (by norm_num)
  obtain ⟨n, G, hχ, hG⟩ := exists_graph_c4_free_colorable ⌈k⌉₊
  obtain ⟨H, hgirth, hH⟩ := hk n G ((Nat.le_ceil k).trans hχ.le)
  have h5 : (5 : ℕ∞) ≤ H.coe.egirth := le_trans (by exact_mod_cast hg) hgirth
  have := fracChromaticNumber_le_of_colorable (hG H (free_c4_of_egirth h5))
  norm_num at this
  linarith

lemma fracChromaticNumber_le_of_iso {V V' : Type*} [Finite V] [Finite V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') : fracChromaticNumber G ≤ fracChromaticNumber G' := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  rw [fracChromaticNumber_eq G, fracChromaticNumber_eq G']
  refine le_csInf ⟨_, exists_fracColoring_of_colorable G'.colorable_of_fintype⟩ ?_
  rintro r ⟨w, hw, rfl⟩
  let E : Finset V ≃ Finset V' := e.toEquiv.finsetCongr
  refine csInf_le (bddBelow_weights G) ⟨fun I => w (E I), ⟨fun I => hw.1 _, fun I hI => ?_,
    fun v => (hw.2.2 (e v)).trans_eq ?_⟩, Equiv.sum_comp E w⟩
  · intro x hx y hy hxy hadj
    have h := hw.2.1 _ hI
    exact h (mem_coe.2 (mem_map_of_mem _ hx)) (mem_coe.2 (mem_map_of_mem _ hy))
      (e.injective.ne hxy) (e.map_adj_iff.2 hadj)
  · symm
    refine sum_equiv E (fun I => ?_) (fun _ _ => rfl)
    rw [mem_filter, mem_filter]
    exact and_congr (by simp) (mem_map' e.toEquiv.toEmbedding).symm

/-- Sanity check of `MoharWuConjecture`: it holds for girth three. -/
theorem moharWuConjecture_three : MoharWuConjecture 3 := by
  intro x _
  refine ⟨x, fun n G h => ⟨⊤, ?_, h.trans (fracChromaticNumber_le_of_iso
    SimpleGraph.Subgraph.topIso.symm)⟩⟩
  exact le_egirth.2 fun a w hw => by exact_mod_cast hw.three_le_length

/-! ### The characterisation of avoidable graphs -/

/-- Large fractional chromatic number forces an `F`-free subgraph of large fractional chromatic
number. -/
def KeepsFracChromatic {W : Type*} (F : SimpleGraph W) : Prop :=
  ∀ x : ℝ, ∃ k : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), k ≤ fracChromaticNumber G →
    ∃ H : G.Subgraph, F.Free H.coe ∧ x ≤ fracChromaticNumber H.coe

/-- A consequence of Theorems 1.5 and 1.6 of R. Steiner, *Locally bipartite subgraphs via
multicolor Ramsey numbers*, arXiv:2608.02522v2 (an unrefereed preprint): large fractional chromatic number forces a
subgraph of large fractional chromatic number and odd girth at least `g`.  It is used as a
hypothesis and is not proved here. -/
def SteinerOddGirth : Prop :=
  ∀ g : ℕ, 5 ≤ g → Odd g → ∀ x : ℝ, ∃ k : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    k ≤ fracChromaticNumber G → ∃ H : G.Subgraph, x ≤ fracChromaticNumber H.coe ∧
      ∀ (v : H.verts) (c : H.coe.Walk v v), c.IsCycle → Odd c.length → g ≤ c.length

theorem not_isBipartite_of_keepsFracChromatic {W : Type*} [Finite W] (F : SimpleGraph W)
    (h : KeepsFracChromatic F) : ¬F.IsBipartite := by
  rintro ⟨c⟩
  have := Fintype.ofFinite W
  set s := Fintype.card W + 1 with hs
  obtain ⟨k, hk⟩ := h (s + 9)
  obtain ⟨n, G, hχ, hG⟩ := exists_graph_kst_free_colorable s s ⌈k⌉₊ (by omega) (by omega)
  obtain ⟨H, hfree, hH⟩ := hk n G ((Nat.le_ceil k).trans hχ.le)
  have hF : F ⊑ completeBipartiteGraph (Fin s) (Fin s) := by
    let ι : W → Fin s := fun w => (Fintype.equivFin W w).castSucc
    have hι : Function.Injective ι :=
      (Fin.castSucc_injective _).comp (Fintype.equivFin W).injective
    let f : W → Fin s ⊕ Fin s := fun w => if c w = 0 then Sum.inl (ι w) else Sum.inr (ι w)
    refine ⟨⟨⟨f, fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩⟩
    · have hc : c x ≠ c y := c.valid hxy
      simp only [f]
      split_ifs with hx hy hy
      · exact absurd (hx.trans hy.symm) hc
      · simp
      · simp
      · omega
    · change f x = f y at hxy
      simp only [f] at hxy
      split_ifs at hxy
      · exact hι (Sum.inl_injective hxy)
      · exact hι (Sum.inr_injective hxy)
  have h1 := fracChromaticNumber_le_of_colorable
    (hG H fun hK => hfree (hF.trans hK))
  push_cast at h1
  linarith

/-- A closed walk of odd length contains an odd cycle which is no longer. -/
lemma exists_odd_cycle {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (h : Odd w.length) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length := by
  suffices ∀ n (u : V) (w : G.Walk u u), w.length = n → Odd n →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ n from
    this _ u w rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u w hn hodd
    have hn1 : n ≠ 1 := by
      intro h1
      exact (Walk.adj_of_length_eq_one (hn.trans h1)).ne rfl
    have h0 : n ≠ 0 := by
      rintro rfl
      exact Nat.not_odd_zero hodd
    have h2 : n ≠ 2 := by
      rintro rfl
      exact Nat.not_odd_iff_even.2 even_two hodd
    by_cases hinj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → w.getVert i = w.getVert j → i = j
    · refine ⟨u, w, ?_, hn ▸ hodd, hn.le⟩
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by omega⟩
      rw [Walk.isPath_iff_injective_get_support]
      have hnn : ¬w.Nil := by
        rw [← Walk.length_eq_zero_iff]
        omega
      intro a b hab
      have hlen : w.tail.length + 1 = n := by rw [Walk.length_tail_add_one hnn, hn]
      have ha : a.val < w.tail.length + 1 := a.isLt.trans_eq (Walk.length_support _)
      have hb : b.val < w.tail.length + 1 := b.isLt.trans_eq (Walk.length_support _)
      simp only [List.get_eq_getElem, Walk.support_getElem_eq_getVert, Walk.getVert_tail] at hab
      have := hinj (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega) hab
      exact Fin.ext (by omega)
    · have : ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ w.getVert i = w.getVert j := by
        push Not at hinj
        obtain ⟨i, j, hi, hin, hj, hjn, hij, hne⟩ := hinj
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨i, j, hi, hlt, hjn, hij⟩
        · exact ⟨j, i, hj, hlt, hin, hij.symm⟩
      obtain ⟨i, j, hi, hij, hjn, he⟩ := this
      have hend : (w.drop i).getVert (j - i) = w.getVert i := by
        rw [Walk.drop_getVert, he]
        congr 1
        omega
      let w1 : G.Walk (w.getVert i) (w.getVert i) := ((w.drop i).take (j - i)).copy rfl hend
      let w2 : G.Walk u u := (w.take i).append ((w.drop j).copy he.symm rfl)
      have l1 : w1.length = j - i := by
        simp only [w1, Walk.length_copy, Walk.take_length, Walk.drop_length]
        omega
      have l2 : w2.length = n - (j - i) := by
        simp only [w2, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length]
        omega
      rcases Nat.even_or_odd (j - i) with heven | hodd'
      · have hodd2 : Odd (n - (j - i)) := Nat.Odd.sub_even (by omega) hodd heven
        obtain ⟨v, c, hc, hco, hcl⟩ := ih _ (by omega) u w2 l2 hodd2
        exact ⟨v, c, hc, hco, by omega⟩
      · obtain ⟨v, c, hc, hco, hcl⟩ := ih _ (by omega) _ w1 l1 hodd'
        exact ⟨v, c, hc, hco, by omega⟩

/-- Assuming Steiner's theorem, a finite graph `F` can be avoided while keeping the fractional
chromatic number large exactly when `F` is not bipartite. -/
theorem keepsFracChromatic_iff_not_isBipartite (hS : SteinerOddGirth) {W : Type*} [Finite W]
    (F : SimpleGraph W) : KeepsFracChromatic F ↔ ¬F.IsBipartite := by
  refine ⟨not_isBipartite_of_keepsFracChromatic F, fun h x => ?_⟩
  unfold IsBipartite at h
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨u, w, hw⟩ := h
  rw [Nat.not_even_iff_odd] at hw
  obtain ⟨v, c, hc, hco, -⟩ := exists_odd_cycle w hw
  have h3 := hc.three_le_length
  obtain ⟨k, hk⟩ := hS (c.length + 4) (by omega) (hco.add_even (by decide)) x
  refine ⟨k, fun n G hG => ?_⟩
  obtain ⟨H, hx, hodd⟩ := hk n G hG
  refine ⟨H, fun ⟨f⟩ => ?_, hx⟩
  have := hodd _ (c.map f.toHom) (hc.map f.injective) (by rwa [Walk.length_map])
  rw [Walk.length_map] at this
  omega

/-! ### Further statements of the written pages -/

section Further

/-- The failure of the conjecture at each single `x > 10`, as stated in the written proof. -/
theorem not_moharWu_at (g : ℕ) (hg : 5 ≤ g) (x : ℝ) (hx : 10 < x) :
    ¬∃ k : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), k ≤ fracChromaticNumber G →
      ∃ H : G.Subgraph, (g : ℕ∞) ≤ H.coe.egirth ∧ x ≤ fracChromaticNumber H.coe := by
  rintro ⟨k, hk⟩
  obtain ⟨n, G, hχ, hG⟩ := exists_graph_c4_free_colorable ⌈k⌉₊
  obtain ⟨H, hgirth, hH⟩ := hk n G ((Nat.le_ceil k).trans hχ.le)
  have h5 : (5 : ℕ∞) ≤ H.coe.egirth := le_trans (by exact_mod_cast hg) hgirth
  have := fracChromaticNumber_le_of_colorable (hG H (free_c4_of_egirth h5))
  norm_num at this
  linarith

/-- The line graph of a digraph without loops: two arcs are adjacent when the head of one is the
tail of the other. -/
def arcGraph {V : Type*} (D : V → V → Prop) : SimpleGraph {a : V × V // D a.1 a.2} :=
  SimpleGraph.fromRel fun a b => a.1.2 = b.1.1

/-- The claim of the landing and review pages: line digraphs have fractional chromatic number at
most four, so they cannot decide the fractional conjecture. -/
theorem fracChromaticNumber_arcGraph_le_four {V : Type*} [Finite V] (D : V → V → Prop)
    (hD : ∀ v, ¬D v v) : fracChromaticNumber (arcGraph D) ≤ 4 := by
  classical
  have := Fintype.ofFinite V
  set N : ℕ := 2 ^ Fintype.card V with hN
  have hNR : (0 : ℝ) < N := by positivity
  let cls : Finset V → Finset {a : V × V // D a.1 a.2} :=
    fun A => univ.filter fun a => a.1.1 ∈ A ∧ a.1.2 ∉ A
  let w : Finset {a : V × V // D a.1 a.2} → ℝ :=
    fun I => ∑ A : Finset V, if cls A = I then 4 / (N : ℝ) else 0
  have h4 : (0 : ℝ) ≤ 4 / N := by positivity
  have hw0 : ∀ I, 0 ≤ w I := fun I => sum_nonneg fun A _ => by split_ifs <;> simp [h4]
  have htot : ∑ I, w I = 4 := by
    simp only [w]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_finset,
      nsmul_eq_mul, ← hN]
    field_simp
  rw [fracChromaticNumber_eq, ← htot]
  refine csInf_le (bddBelow_weights _) ⟨w, ⟨hw0, fun I hI => ?_, fun a => ?_⟩, rfl⟩
  · obtain ⟨A, -, hA⟩ := exists_ne_zero_of_sum_ne_zero hI
    have hAI : cls A = I := by
      by_contra hne
      exact hA (ite_eq_right hne)
    subst hAI
    intro x hx y hy _ hadj
    simp only [cls, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rcases hadj.2 with h | h
    · exact hx.2 (h ▸ hy.1)
    · exact hy.2 (h ▸ hx.1)
  · obtain ⟨⟨u, v⟩, huv⟩ := a
    have hne : u ≠ v := fun h => hD v (h ▸ huv)
    -- a quarter of all vertex sets contain `u` and not `v`
    set S : Finset (Finset V) := ((univ.erase u).erase v).powerset.image (insert u) with hS
    have hScard : 4 * S.card = N := by
      have hcard : S.card = 2 ^ (Fintype.card V - 2) := by
        rw [hS, card_image_of_injOn, card_powerset,
          card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ v⟩),
          card_erase_of_mem (mem_univ u), card_univ, Nat.sub_sub]
        intro A hA B hB h
        have huA : u ∉ A := fun hu => by
          simpa using mem_powerset.1 (mem_coe.1 hA) hu
        have huB : u ∉ B := fun hu => by
          simpa using mem_powerset.1 (mem_coe.1 hB) hu
        rw [← erase_insert huA, ← erase_insert huB, h]
      have h2 : 2 ≤ Fintype.card V := by
        have : ({u, v} : Finset V).card ≤ Fintype.card V := card_le_univ _
        rwa [card_pair hne] at this
      rw [hcard, hN, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
      congr 1
      omega
    have hSsub : ∀ A ∈ S, (⟨(u, v), huv⟩ : {a : V × V // D a.1 a.2}) ∈ cls A := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      have hvB : v ∉ B := fun hv => by simpa using mem_powerset.1 hB hv
      refine mem_filter.2 ⟨mem_univ _, mem_insert_self _ _, fun h => ?_⟩
      rcases mem_insert.1 h with h | h
      · exact hne h.symm
      · exact hvB h
    have h1 : (1 : ℝ) = ∑ _A ∈ S, 4 / (N : ℝ) := by
      rw [sum_const, nsmul_eq_mul, ← hScard]
      have : (S.card : ℝ) ≠ 0 := by
        have : S.card ≠ 0 := by
          have : 0 < N := by positivity
          omega
        exact_mod_cast this
      push_cast
      field_simp
    have h2 : ∑ _A ∈ S, 4 / (N : ℝ)
        = ∑ I, ∑ A ∈ S, if cls A = I then 4 / (N : ℝ) else 0 := by
      rw [sum_comm]
      simp
    rw [h1, h2, sum_filter]
    refine sum_le_sum fun I _ => ?_
    split_ifs with hI
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun A _ _ => by
        split_ifs <;> simp [h4]
    · refine le_of_eq (sum_eq_zero fun A hA => ite_eq_right fun h => hI ?_)
      exact h ▸ hSsub A hA

/-- The graph `G₀` on the base vertices. -/
def baseGraph {p B : ℕ} (ω : Om p B) : SimpleGraph (Vx p B) :=
  SimpleGraph.fromRel fun v w => ∃ sl : Slot p B, sl.1.1 = v ∧ hd ω sl = w

/-- The deterministic half of Lemma 3 in its written form, with maximum degree
`Δ = C - 1 + 7m`. -/
lemma sum_degree_lt_of_not_dense {p b m : ℕ} (hp : 1 ≤ p) (hb1 : 1 ≤ b) (ω : Om p (2 * b))
    (hdense : ¬Dense ω (m + C p)) (Q : SimpleGraph (Vx p (2 * b))) [DecidableRel Q.Adj]
    (hQ : Q ≤ baseGraph ω) (W : Finset (Vx p (2 * b))) (hW : W.Nonempty)
    (hΔ : ∀ v ∈ W, (W.filter (Q.Adj v)).card ≤ C p - 1 + 7 * m) :
    ∑ v ∈ W, (W.filter (Q.Adj v)).card < 6 * W.card := by
  classical
  set M := m + C p with hM
  have hC : 1 ≤ C p := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
    simp only [C]
    omega
  have hWpos := card_pos.2 hW
  have hM1 : 1 ≤ M := by omega
  have hex : ∃ a, 14 * M * (W.filter fun v => a ≤ v.1.val).card < W.card := by
    refine ⟨C p, ?_⟩
    rw [filter_eq_empty_iff.2 fun v _ => not_le.2 v.1.isLt]
    simpa using hWpos
  set a := Nat.find hex with ha
  have haspec := Nat.find_spec hex
  have haC : a ≤ C p := Nat.find_min' hex (by
    rw [filter_eq_empty_iff.2 fun v _ => not_le.2 v.1.isLt]
    simpa using hWpos)
  have ha0 : a ≠ 0 := by
    intro h0
    rw [← ha, h0] at haspec
    rw [filter_true_of_mem (fun v _ => Nat.zero_le _)] at haspec
    have := Nat.le_mul_of_pos_left W.card (show 0 < 14 * M by omega)
    omega
  set k : Fin (C p) := ⟨a - 1, by omega⟩ with hk
  have hmin : W.card ≤ 14 * M * (W.filter fun v => a - 1 ≤ v.1.val).card :=
    not_lt.1 (Nat.find_min hex (show a - 1 < Nat.find hex by omega))
  have hsmall : W.card ≤ 28 * M * nn p (2 * b) k := by
    have h2 : (W.filter fun v => a - 1 ≤ v.1.val).card ≤ 2 * nn p (2 * b) k := by
      have h3 : (W.filter fun v => a - 1 ≤ v.1.val) ⊆ (Ici k).sigma fun _ => univ := by
        intro v hv
        exact mem_sigma.2 ⟨mem_Ici.2 (Fin.le_def.2 (mem_filter.1 hv).2), mem_univ _⟩
      refine (card_le_card h3).trans ?_
      rw [card_sigma]
      simpa using sum_nn_Ici (p := p) hb1 k
    refine (hmin.trans (Nat.mul_le_mul_left _ h2)).trans (le_of_eq ?_)
    ring
  set Xs := W.filter fun v => v.1 < k with hXs
  set Z := W.filter fun v => k < v.1 with hZ
  have hZc : 14 * M * Z.card < W.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card fun v hv => ?_)) haspec
    obtain ⟨h2, h3⟩ := mem_filter.1 hv
    rw [Fin.lt_def] at h3
    simp only [hk] at h3
    exact mem_filter.2 ⟨h2, show a ≤ v.1.val by omega⟩
  have hX2 : 2 * (spanned ω univ Xs).card ≤ 3 * Xs.card := by
    by_contra hcon
    exact hdense ⟨k, Xs, fun v hv => (mem_filter.1 hv).2,
      (card_filter_le _ _).trans hsmall, by omega⟩
  set E := (spanned ω univ W).filter fun sl => Q.Adj sl.1.1 (hd ω sl) with hE
  have hmemE : ∀ sl ∈ E, sl.1.1 ∈ W ∧ hd ω sl ∈ W ∧ Q.Adj sl.1.1 (hd ω sl)
      ∧ sl.1.1.1 < (hd ω sl).1 := by
    intro sl hsl
    obtain ⟨h2, h3⟩ := mem_filter.1 hsl
    obtain ⟨-, h4, h5⟩ := mem_filter.1 h2
    exact ⟨h4, h5, h3, sl.2⟩
  have hA : (E.filter fun sl => (hd ω sl).1 < k).card ≤ (spanned ω univ Xs).card := by
    refine card_le_card fun sl hsl => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 hsl
    obtain ⟨h4, h5, -, h6⟩ := hmemE sl h2
    exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨h4, h6.trans h3⟩, mem_filter.2 ⟨h5, h3⟩⟩
  have hB : (E.filter fun sl => (hd ω sl).1 = k).card ≤ Xs.card := by
    refine card_le_card_of_injOn (fun sl => sl.1.1) (fun sl hsl => ?_) ?_
    · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hsl)
      obtain ⟨h4, -, -, h6⟩ := hmemE sl h2
      exact mem_coe.2 (mem_filter.2 ⟨h4, h3 ▸ h6⟩)
    · intro c hc d hd' hcd
      have h2 := (mem_filter.1 (mem_coe.1 hc)).2
      have h3 := (mem_filter.1 (mem_coe.1 hd')).2
      exact Subtype.ext (Prod.ext hcd (h2.trans h3.symm))
  have hD : (E.filter fun sl => k < (hd ω sl).1).card ≤ (C p - 1 + 7 * m) * Z.card := by
    refine card_le_mul_card_image_of_maps_to (f := hd ω) (t := Z) (fun sl hsl => ?_) _
      (fun w hw => le_trans ?_ (hΔ w (mem_filter.1 hw).1))
    · obtain ⟨h2, h3⟩ := mem_filter.1 hsl
      exact mem_filter.2 ⟨(hmemE sl h2).2.1, h3⟩
    · refine card_le_card_of_injOn (fun sl => sl.1.1) (fun sl hsl => ?_) ?_
      · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hsl)
        obtain ⟨h4, -, h5, -⟩ := hmemE sl (mem_filter.1 h2).1
        exact mem_coe.2 (mem_filter.2 ⟨h4, h3 ▸ h5.symm⟩)
      · intro c hc d hd' hcd
        have h2 := (mem_filter.1 (mem_coe.1 hc)).2
        have h3 := (mem_filter.1 (mem_coe.1 hd')).2
        exact Subtype.ext (Prod.ext hcd (congrArg Sigma.fst (h2.trans h3.symm)))
  have hsplit : E.card ≤ (E.filter fun sl => (hd ω sl).1 < k).card
      + (E.filter fun sl => (hd ω sl).1 = k).card
      + (E.filter fun sl => k < (hd ω sl).1).card := by
    refine le_trans (card_le_card (t := (E.filter fun sl => (hd ω sl).1 < k) ∪
      (E.filter fun sl => (hd ω sl).1 = k) ∪ (E.filter fun sl => k < (hd ω sl).1))
      fun sl hsl => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rcases lt_trichotomy (hd ω sl).1 k with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hsl, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hsl, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hsl, h⟩)
  have hdeg : ∀ v ∈ W, (W.filter (Q.Adj v)).card
      ≤ (E.filter fun sl => sl.1.1 = v).card + (E.filter fun sl => hd ω sl = v).card := by
    intro v hv
    have h2 : W.filter (Q.Adj v) ⊆ (E.filter fun sl => sl.1.1 = v).image (hd ω) ∪
        (E.filter fun sl => hd ω sl = v).image (fun sl => sl.1.1) := by
      intro w hw
      obtain ⟨hwW, hadj⟩ := mem_filter.1 hw
      rcases (hQ hadj).2 with ⟨sl, h3, h4⟩ | ⟨sl, h3, h4⟩
      · refine mem_union_left _ (mem_image.2 ⟨sl, mem_filter.2 ⟨mem_filter.2
          ⟨mem_filter.2 ⟨mem_univ _, h3 ▸ hv, h4 ▸ hwW⟩, ?_⟩, h3⟩, h4⟩)
        rw [h3, h4]
        exact hadj
      · refine mem_union_right _ (mem_image.2 ⟨sl, mem_filter.2 ⟨mem_filter.2
          ⟨mem_filter.2 ⟨mem_univ _, h3 ▸ hwW, h4 ▸ hv⟩, ?_⟩, h4⟩, h3⟩)
        rw [h3, h4]
        exact hadj.symm
    exact (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have hsum : ∑ v ∈ W, (W.filter (Q.Adj v)).card ≤ 2 * E.card := by
    refine le_trans (sum_le_sum hdeg) ?_
    rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter,
      sum_card_fiberwise_eq_card_filter]
    have h2 := card_filter_le E fun sl => sl.1.1 ∈ W
    have h3 := card_filter_le E fun sl => hd ω sl ∈ W
    omega
  have hΔM : (C p - 1 + 7 * m) * Z.card ≤ 7 * M * Z.card :=
    Nat.mul_le_mul_right _ (by omega)
  have h14 : 14 * M * Z.card = 2 * (7 * M * Z.card) := by ring
  have hXc : Xs.card ≤ W.card := card_filter_le _ _
  omega

/-- **Lemma 3** as written: for large `B`, with probability at least `7/8` every nonempty
subgraph of `G₀` with maximum degree at most `C - 1 + 7m` has average degree less than six. -/
theorem lemma3_written (p m : ℕ) (hp : 1 ≤ p) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → pr (p := p) (B := 2 * b) (fun ω =>
      ∃ H : (baseGraph ω).Subgraph, H.verts.Nonempty ∧
        (∀ v ∈ H.verts, (H.neighborSet v).ncard ≤ C p - 1 + 7 * m) ∧
        6 * H.verts.ncard ≤ ∑ᶠ v ∈ H.verts, (H.neighborSet v).ncard) ≤ 1 / 8 := by
  classical
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, 1 + 28 * (m + C p)
      + 448 * Real.exp 1 ^ 2 * (m + C p : ℕ) * (16 * C p) ^ 2 ≤ b₀ := exists_nat_ge _
  refine ⟨b₀, fun b hb => ?_⟩
  have hbR : (b₀ : ℝ) ≤ b := by exact_mod_cast hb
  have h5 : 0 ≤ 448 * Real.exp 1 ^ 2 * (m + C p : ℕ) * (16 * C p : ℝ) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ 28 * ((m : ℝ) + C p) := by positivity
  have hbn : 1 + 28 * (m + C p) ≤ b := by
    have : (1 : ℝ) + 28 * ((m : ℝ) + C p) ≤ b := by linarith
    exact_mod_cast this
  have hb1 : 1 ≤ b := by omega
  have l3 := lemma3 (p := p) (b := b) (m := m + C p) hp hb1 (by omega) (by linarith)
  refine le_trans ?_ l3
  unfold pr
  gcongr with ω
  rintro ⟨H, hne, hΔ, h6⟩
  by_contra hdense
  set W : Finset (Vx p (2 * b)) := H.verts.toFinset with hW
  have hnb : ∀ v, H.neighborSet v = ↑(W.filter (H.spanningCoe.Adj v)) := by
    intro v
    ext w
    simp only [Subgraph.mem_neighborSet, coe_filter, hW, Set.mem_toFinset, Set.mem_ofPred_eq,
      Subgraph.spanningCoe_adj]
    exact ⟨fun h => ⟨H.edge_vert h.symm, h⟩, fun h => h.2⟩
  have hcard : ∀ v, (H.neighborSet v).ncard = (W.filter (H.spanningCoe.Adj v)).card := by
    intro v
    rw [hnb, Set.ncard_coe_finset]
  have h := sum_degree_lt_of_not_dense hp hb1 ω hdense H.spanningCoe H.spanningCoe_le W
    (by simpa [hW] using hne) (fun v hv => hcard v ▸ hΔ v (by simpa [hW] using hv))
  rw [finsum_mem_eq_toFinset_sum, ← hW, Set.ncard_eq_toFinset_card', ← hW] at h6
  simp only [hcard] at h6
  omega

end Further

end FractionalErdosHajnal
