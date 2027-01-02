import Conjectures.SudakovDegenerateRamsey.Greedy
import Conjectures.SudakovDegenerateRamsey.Labels
import Conjectures.SudakovDegenerateRamsey.Moments

/-!
# The greedy embedding in a randomly partitioned host

The host vertices get random labels. A label is a colour `i < q` together with either a round or the
mark `none` for the reserve. The vertices of the target in round `a` and colour `i` are embedded
in the members of `A i` with label `(i, a)`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- The data of a target with colours and rounds, and of its host sets. -/
structure Core (V ι : Type*) (q J : ℕ) where
  /-- the colour graph of the host -/
  K : SimpleGraph V
  /-- the target -/
  H : SimpleGraph ι
  /-- the host -/
  U : Finset V
  /-- the host sets of the colours -/
  A : Fin q → Finset V
  /-- the proper colouring of the target -/
  col : ι → Fin q
  /-- the round of a vertex; later rounds are embedded first -/
  rd : ι → Fin J
  /-- the probability that a vertex has the label of a round or of the reserve, for each colour -/
  pr : Option (Fin J) → ℝ
  /-- the relative size of the host sets -/
  ξ : ℝ
  /-- lower bound for the common neighbourhoods -/
  η : ℝ
  /-- bound for the moments of the defects -/
  ζ : ℝ
  /-- bound for the number of earlier neighbours -/
  m : ℕ
  /-- the maximal length of tuples -/
  D : ℕ

namespace Core

variable {q J : ℕ} (c : Core V ι q J)

/-- The size of the host. -/
def n : ℝ := (#c.U : ℕ)

/-- The threshold for common neighbourhoods. -/
def θ : ℝ := c.ξ ^ 2 * c.n

/-- The distribution of the labels. -/
def p (a : Fin q × Option (Fin J)) : ℝ := c.pr a.2

/-- The common neighbours in `A i` of a tuple. -/
def cn (i : Fin q) {r : ℕ} (y : Fin r → V) : Finset V := com c.K (univ.image y) (c.A i)

/-- A labelling is good if all common neighbourhoods are split as expected. -/
def GoodLab (l : V → Fin q × Option (Fin J)) : Prop :=
  ∀ i o, (∀ r ≤ c.D, ∀ y : Fin r → V, (∀ k, y k ∈ others c.A i) →
    c.pr o / 2 * #(c.cn i y) ≤ #(cls l (i, o) (c.cn i y))) ∧
      (#(cls l (i, o) (c.A i)) : ℝ) ≤ 4 * c.pr o * c.n

/-- The conditions for the core embedding. -/
structure Good : Prop where
  pr_pos : ∀ o, 0 < c.pr o
  pr_sum : ∑ a, c.p a = 1
  A_sub : ∀ i, c.A i ⊆ c.U
  A_card : ∀ i, c.ξ * c.n ≤ #(c.A i)
  ξ_pos : 0 < c.ξ
  ξ_le : c.ξ ≤ 1
  n_pos : 0 < c.n
  η_pos : 0 < c.η
  cn_ge : ∀ i, ∀ r ≤ c.D, ∀ y : Fin r → V, (∀ k, y k ∈ others c.A i) → c.η ≤ #(c.cn i y)
  moment : ∀ i, ∀ r ≤ c.m, ∑ y ∈ Fintype.piFinset fun _ : Fin r => others c.A i,
    defect c.θ #(c.cn i y) ^ (4 * c.m) ≤ c.ζ * c.n ^ r
  ζ_nonneg : 0 ≤ c.ζ
  m_pos : 1 ≤ c.m
  m_le : c.m ≤ c.D
  proper : ∀ x y, c.H.Adj x y → c.col x ≠ c.col y
  deg : ∀ x, #{w | c.H.Adj x w ∧ c.rd x ≤ c.rd w} ≤ c.m
  sparse : 128 * ∑ x, 1 / c.pr (some (c.rd x)) ≤ c.θ
  small : (32 / c.ξ ^ 2) ^ (2 * c.m) * c.m * ((2 / c.ξ) ^ c.m * c.ζ) ≤ 1
  tail : ∑ l : V → Fin q × Option (Fin J), (if c.GoodLab l then 0 else lpr c.p l) ≤ 1 / 4

/-- The greedy embedding for a labelling. -/
def greedy (l : V → Fin q × Option (Fin J)) : Greedy V ι where
  part x := finProdFinEquiv (Fin.rev (c.rd x), c.col x)
  T x := cls l (c.col x, some (c.rd x)) (c.A (c.col x))
  θ x := c.pr (some (c.rd x)) * c.θ / 4

variable {c}

lemma part_eq_iff {l : V → Fin q × Option (Fin J)} {x y : ι} :
    (c.greedy l).part x = (c.greedy l).part y ↔ c.rd x = c.rd y ∧ c.col x = c.col y := by
  simp only [greedy, Fin.val_inj, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.rev_inj]

lemma rd_le_of_part_lt {l : V → Fin q × Option (Fin J)} {x w : ι}
    (h : (c.greedy l).part w < (c.greedy l).part x) : c.rd x ≤ c.rd w := by
  by_contra hcon
  simp only [greedy, finProdFinEquiv_apply_val] at h
  have h1 : (Fin.rev (c.rd x) : ℕ) + 1 ≤ Fin.rev (c.rd w) := by
    have h2 := Fin.rev_lt_rev.mpr (not_le.mp hcon)
    exact h2
  have h3 := Nat.mul_le_mul_left q h1
  have h4 := (c.col x).2
  have h5 := (c.col w).2
  rw [mul_add] at h3
  omega

lemma Good.θ_pos (hc : c.Good) : 0 < c.θ := mul_pos (pow_pos hc.ξ_pos 2) hc.n_pos

lemma p_nonneg (hc : c.Good) (a : Fin q × Option (Fin J)) : 0 ≤ c.p a := (hc.pr_pos _).le

lemma com_cls (l : V → Fin q × Option (Fin J)) (a : Fin q × Option (Fin J)) (T B : Finset V) :
    com c.K T (cls l a B) = cls l a (com c.K T B) := by
  ext v; simp only [mem_com, mem_cls]; tauto

lemma Good.card_T_ge (hc : c.Good) {l : V → Fin q × Option (Fin J)} (hl : c.GoodLab l)
    (i : Fin q) (o : Option (Fin J)) : c.pr o / 2 * (c.ξ * c.n) ≤ #(cls l (i, o) (c.A i)) := by
  have h := (hl i o).1 0 (Nat.zero_le _) Fin.elim0 fun k => k.elim0
  have h1 : c.cn i (Fin.elim0 : Fin 0 → V) = c.A i := by simp [cn]
  rw [h1] at h
  refine le_trans ?_ h
  have := hc.pr_pos o
  gcongr
  exact hc.A_card i

/-- The earlier neighbours as a tuple. -/
lemma exists_enum {l : V → Fin q × Option (Fin J)} (hc : c.Good) (x : ι) :
    ∃ r ≤ c.m, ∃ X : Fin r ↪ ι, univ.image X = (c.greedy l).N c.H x := by
  refine ⟨#((c.greedy l).N c.H x), ?_, ((c.greedy l).N c.H x).equivFin.symm.toEmbedding.trans
    (Function.Embedding.subtype _), ?_⟩
  · refine (card_le_card fun w hw => ?_).trans (hc.deg x)
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, h1, rd_le_of_part_lt h2⟩
  · ext w
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact (((c.greedy l).N c.H x).equivFin.symm k).2
    · intro hw; exact ⟨((c.greedy l).N c.H x).equivFin ⟨w, hw⟩, by simp⟩

/-- The earlier neighbours do not depend on the labelling. -/
lemma N_eq (l l' : V → Fin q × Option (Fin J)) (x : ι) :
    (c.greedy l).N c.H x = (c.greedy l').N c.H x := rfl

lemma Good.image_cn {l : V → Fin q × Option (Fin J)} {x : ι} {r : ℕ} {X : Fin r ↪ ι}
    (hX : univ.image X = (c.greedy l).N c.H x) (ψ : ι → V) :
    com c.K (((c.greedy l).N c.H x).image ψ) ((c.greedy l).T x) =
      cls l (c.col x, some (c.rd x)) (c.cn (c.col x) (ψ ∘ X)) := by
  rw [← hX, image_image]; exact com_cls _ _ _ _

/-- The images of the earlier neighbours lie in the other host sets. -/
lemma Good.mem_others (hc : c.Good) {l : V → Fin q × Option (Fin J)} {x : ι} {r : ℕ}
    {X : Fin r ↪ ι} (hX : univ.image X = (c.greedy l).N c.H x) {y : Fin r → V}
    (hy : ∀ k, y k ∈ c.A (c.col (X k))) (k : Fin r) : y k ∈ others c.A (c.col x) := by
  have h1 : X k ∈ (c.greedy l).N c.H x := hX ▸ mem_image_of_mem _ (mem_univ k)
  exact SudakovDegenerateRamsey.mem_others.mpr ⟨_, (hc.proper _ _ (mem_filter.mp h1).2.1).symm, hy k⟩

/-- For a good labelling the greedy embedding satisfies its conditions. -/
theorem Good.greedy_good (hc : c.Good) {l : V → Fin q × Option (Fin J)} (hl : c.GoodLab l) :
    (c.greedy l).Good c.K c.H (32 / c.ξ ^ 2) where
  T_ne x := card_pos.mp (by
    have h1 := hc.card_T_ge hl (c.col x) (some (c.rd x))
    have h2 : 0 < c.pr (some (c.rd x)) / 2 * (c.ξ * c.n) :=
      mul_pos (half_pos (hc.pr_pos _)) (mul_pos hc.ξ_pos hc.n_pos)
    exact_mod_cast h2.trans_le h1)
  θ_pos x := div_pos (mul_pos (hc.pr_pos _) hc.θ_pos) (by norm_num)
  Γ_ge := by
    rw [le_div_iff₀ (pow_pos hc.ξ_pos 2)]
    have := pow_le_one₀ hc.ξ_pos.le hc.ξ_le (n := 2)
    linarith
  ratio x := by
    refine (hl (c.col x) (some (c.rd x))).2.trans (le_of_eq ?_)
    have := hc.ξ_pos.ne'
    simp only [greedy, θ]; field_simp; ring
  com_ne ψ x hok := by
    obtain ⟨r, hr, X, hX⟩ := exists_enum (l := l) hc x
    rw [Good.image_cn hX]
    have hy : ∀ k, (ψ ∘ X) k ∈ c.A (c.col (X k)) := fun k =>
      cls_subset _ _ _ (hok.1 (X k) (hX ▸ mem_image_of_mem _ (mem_univ k)))
    have hy' := hc.mem_others hX hy
    have h1 := (hl (c.col x) (some (c.rd x))).1 r (hr.trans hc.m_le) _ hy'
    have h2 := hc.cn_ge (c.col x) r (hr.trans hc.m_le) _ hy'
    have h3 : 0 < c.pr (some (c.rd x)) / 2 * #(c.cn (c.col x) (ψ ∘ X)) :=
      mul_pos (half_pos (hc.pr_pos _)) (hc.η_pos.trans_le h2)
    exact card_pos.mp (by exact_mod_cast h3.trans_le h1)
  proper x y h := fun h' => hc.proper x y h (part_eq_iff.mp h').2

/-- The defect in the random part is at most the defect in the whole host set. -/
lemma Good.ω_le (hc : c.Good) {l : V → Fin q × Option (Fin J)} (hl : c.GoodLab l) {x : ι} {r : ℕ}
    (hr : r ≤ c.D) {X : Fin r ↪ ι} (hX : univ.image X = (c.greedy l).N c.H x) {ψ : ι → V}
    (hok : (c.greedy l).Ok c.H ψ x) :
    (c.greedy l).ω c.K c.H x ψ ≤ defect c.θ #(c.cn (c.col x) (ψ ∘ X)) := by
  have hy : ∀ k, (ψ ∘ X) k ∈ c.A (c.col (X k)) := fun k =>
    cls_subset _ _ _ (hok.1 (X k) (hX ▸ mem_image_of_mem _ (mem_univ k)))
  have hy' := hc.mem_others hX hy
  have h1 := (hl (c.col x) (some (c.rd x))).1 r hr _ hy'
  have h2 := hc.cn_ge (c.col x) r hr _ hy'
  have hpr := hc.pr_pos (some (c.rd x))
  have hθ := hc.θ_pos
  rw [Greedy.ω, ite_eq_left hok, Good.image_cn hX]
  set a : ℝ := (#(c.cn (c.col x) (ψ ∘ X)) : ℝ)
  have ha : 0 < a := hc.η_pos.trans_le h2
  set b := #(cls l (c.col x, some (c.rd x)) (c.cn (c.col x) (ψ ∘ X)))
  have hθx : (c.greedy l).θ x = c.pr (some (c.rd x)) * c.θ / 4 := rfl
  have hb : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) h1
  rw [hθx, defect, defect]
  split_ifs with h3 h4 h4
  · exact le_rfl
  · positivity
  · exfalso
    refine h3 (le_trans ?_ h1)
    calc _ ≤ c.pr (some (c.rd x)) * c.θ / 2 := by
          have : 0 < c.pr (some (c.rd x)) * c.θ := by positivity
          linarith
      _ = c.pr (some (c.rd x)) / 2 * c.θ := by ring
      _ ≤ _ := by gcongr
  · rw [div_le_div_iff₀ hb ha]
    calc c.pr (some (c.rd x)) * c.θ / 4 * a = c.θ * (c.pr (some (c.rd x)) / 2 * a) / 2 := by ring
      _ ≤ c.θ * (c.pr (some (c.rd x)) / 2 * a) := half_le_self (by positivity)
      _ ≤ _ := by gcongr

lemma pavg_fin {r : ℕ} (S : Fin r → Finset V) (f : (Fin r → V) → ℝ) :
    pavg S f = (∑ y ∈ Fintype.piFinset S, f y) / ∏ k, (#(S k) : ℝ) := by
  unfold pavg; congr!

/-- A tuple with distinct entries. -/
def Inj {r : ℕ} (y : Fin r → V) : Prop := Function.Injective y

/-- **Averaging over the labels.** The mean over good labellings of a test of distinct images is
controlled by the sum of the test over all tuples. -/
theorem Good.sum_pavg_le (hc : c.Good) {r : ℕ} (X : Fin r ↪ ι)
    {f : (Fin r → V) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ l : V → Fin q × Option (Fin J), (if c.GoodLab l then lpr c.p l else 0) *
      pavg (c.greedy l).T (fun ψ => if Inj (ψ ∘ X) then f (ψ ∘ X) else 0) ≤
      (2 / (c.ξ * c.n)) ^ r * ∑ y ∈ Fintype.piFinset fun k => c.A (c.col (X k)), f y := by
  let a : Fin r → Fin q × Option (Fin J) := fun k => (c.col (X k), some (c.rd (X k)))
  have hp0 : ∀ k, 0 < c.p (a k) := fun k => hc.pr_pos _
  have hξn : 0 < c.ξ * c.n := mul_pos hc.ξ_pos hc.n_pos
  let I := Fintype.piFinset fun k => c.A (c.col (X k))
  set M : ℝ := ∏ k, 2 / (c.p (a k) * (c.ξ * c.n))
  have hM : 0 ≤ M := prod_nonneg fun k _ => by have := hp0 k; positivity
  have h1 : ∀ l, (if c.GoodLab l then lpr c.p l else 0) *
      pavg (c.greedy l).T (fun ψ => if Inj (ψ ∘ X) then f (ψ ∘ X) else 0) ≤
      M * ∑ y ∈ I with Inj y, f y * (if Labelled l y a then lpr c.p l else 0) := by
    intro l
    have hl0 := lpr_nonneg (p_nonneg hc) l
    split_ifs with hl
    swap
    · rw [zero_mul]
      exact mul_nonneg hM (sum_nonneg fun y _ => mul_nonneg (hf y) (by split_ifs <;> positivity))
    have hT := (hc.greedy_good hl).T_ne
    rw [pavg_comp hT X (fun y => if Inj y then f y else 0), pavg_fin]
    have h2 : (∏ k, (#((c.greedy l).T (X k)) : ℝ))⁻¹ ≤ M := by
      rw [← prod_inv_distrib]
      refine prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
      have h3 := hc.card_T_ge hl (c.col (X k)) (some (c.rd (X k)))
      have h4 := hp0 k
      rw [inv_le_comm₀ (by exact_mod_cast card_pos.mpr (hT _)) (by positivity), inv_div]
      refine le_trans (le_of_eq ?_) h3
      simp only [p, a]; ring
    have h5 : ∑ y ∈ Fintype.piFinset (fun k => (c.greedy l).T (X k)),
        (if Inj y then f y else 0) * lpr c.p l ≤
        ∑ y ∈ I with Inj y, f y * (if Labelled l y a then lpr c.p l else 0) := by
      simp only [ite_mul, zero_mul]
      rw [← sum_filter]
      have hsub : (Fintype.piFinset (fun k => (c.greedy l).T (X k))).filter Inj ⊆
          I.filter Inj := filter_subset_filter _ (Fintype.piFinset_subset _ _ fun k =>
            cls_subset _ _ _)
      refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_)) (sum_le_sum_of_subset_of_nonneg hsub
        fun y _ _ => mul_nonneg (hf y) (by split_ifs <;> positivity))
      rw [ite_eq_left (show Labelled l y a from fun k => (mem_cls.mp (Fintype.mem_piFinset.mp (mem_filter.mp hy).1 k)).2)]
    rw [← sum_mul] at h5
    rw [div_eq_mul_inv]
    calc _ = (∏ k, (#((c.greedy l).T (X k)) : ℝ))⁻¹ * ((∑ y ∈ Fintype.piFinset
          (fun k => (c.greedy l).T (X k)), (if Inj y then f y else 0)) * lpr c.p l) := by
          ring
      _ ≤ _ := by
          refine mul_le_mul h2 h5 (mul_nonneg (sum_nonneg fun y _ => ?_) hl0) hM
          split_ifs
          · exact hf y
          · exact le_rfl
  refine (sum_le_sum fun l _ => h1 l).trans ?_
  rw [← mul_sum, sum_comm]
  have h6 : ∀ y ∈ I.filter Inj, ∑ l : V → Fin q × Option (Fin J),
      f y * (if Labelled l y a then lpr c.p l else 0) = f y * ∏ k, c.p (a k) := by
    intro y hy
    rw [← mul_sum, sum_lpr_prescribed hc.pr_sum (mem_filter.mp hy).2]
  rw [sum_congr rfl h6, ← sum_mul]
  have h7 : M * ∏ k, c.p (a k) = (2 / (c.ξ * c.n)) ^ r := by
    rw [← prod_mul_distrib, prod_congr rfl (g := fun _ => 2 / (c.ξ * c.n)) fun k _ => ?_]
    · rw [prod_const, card_univ, Fintype.card_fin]
    · have := (hp0 k).ne'; field_simp
  calc _ = (M * ∏ k, c.p (a k)) * ∑ y ∈ I with Inj y, f y := by ring
    _ ≤ _ := by
      rw [h7]
      have : 0 ≤ (2 / (c.ξ * c.n)) ^ r := by positivity
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun y _ _ => hf y) this

end Core

end

end SudakovDegenerateRamsey
