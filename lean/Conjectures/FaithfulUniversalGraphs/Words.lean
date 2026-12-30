import Conjectures.FaithfulUniversalGraphs.Chains
import Conjectures.FaithfulUniversalGraphs.CliqueSum
import Conjectures.FaithfulUniversalGraphs.Matrices

/-!
# The graphs `G_w`

`blockGraph q n m M` is the graph `G_w` for the word `w = (M 0, …, M (m-1))`, with isolated vertices added such that
the vertex set is `{0, …, n-1}`. The clique `A_i` consists of the numbers `i q + x` with `x < q`.

* `pathwidthLE_blockGraph`, `noMinor_blockGraph`: it has pathwidth at most `2 q - 1` and no `K_t` minor.
* `IsWordCopy.chain`: a copy of it in a graph gives a chain of linked cliques.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph TreePartitionsPathwidth
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

variable {t κ q a m n : ℕ} [NeZero q]

/-- `v` belongs to the block after the block of `u`, and the matrix has a one at the corresponding place. -/
def Next (q m : ℕ) [NeZero q] (M : ℕ → Fin q × Fin q → Bool) (u v : ℕ) : Prop :=
  v / q = u / q + 1 ∧ v / q ≤ m ∧ M (u / q) (Fin.ofNat q u, Fin.ofNat q v) = true

/-- The graph `G_w` with isolated vertices added. -/
def blockGraph (q n m : ℕ) [NeZero q] (M : ℕ → Fin q × Fin q → Bool) : SimpleGraph (Fin n) where
  Adj u v := (u.1 / q = v.1 / q ∧ u ≠ v ∧ u.1 / q ≤ m) ∨ Next q m M u v ∨ Next q m M v u
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    exacts [.inl ⟨h1.symm, h2.symm, h1 ▸ h3⟩, .inr (.inr h), .inr (.inl h)]⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h rfl, by omega, by omega]⟩

lemma eq_of_block {u v : ℕ} (h : u / q = v / q) (h' : Fin.ofNat q u = Fin.ofNat q v) : u = v := by
  have h1 : u % q = v % q := congrArg Fin.val h'
  rw [← Nat.div_add_mod u q, ← Nat.div_add_mod v q, h, h1]

lemma card_block_le (i : ℕ) : (univ.filter fun v : Fin n => v.1 / q = i).card ≤ q := by
  have := card_le_card_of_injOn (s := univ.filter fun v : Fin n => v.1 / q = i) (t := univ)
    (fun v => Fin.ofNat q v.1) (fun _ _ => mem_coe.2 (mem_univ _)) fun u hu v hv h =>
      Fin.ext (eq_of_block ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm) h)
  simpa using this

/-- The graph `G_w` has pathwidth at most `2 q - 1`. -/
lemma pathwidthLE_blockGraph (M : ℕ → Fin q × Fin q → Bool) :
    PathwidthLE (blockGraph q n m M) (2 * q - 1) := by
  refine pathwidthLE_of_intervals (fun v => v.1 / q) (fun v => v.1 / q + 1) (fun v => by simp)
    (fun u v h => ?_) fun p => ?_
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · have h1 : (univ.filter fun v : Fin n => v.1 / q ≤ p ∧ p ≤ v.1 / q + 1) ⊆
        (univ.filter fun v : Fin n => v.1 / q = p) ∪ univ.filter fun v : Fin n => v.1 / q = p - 1 := by
      intro v hv
      have h0 : v.1 / q ≤ p ∧ p ≤ v.1 / q + 1 := (mem_filter.1 hv).2
      rcases (by generalize v.1 / q = x at h0 ⊢; omega : v.1 / q = p ∨ v.1 / q = p - 1) with h | h
      exacts [mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩),
        mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)]
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_block_le (q := q) (n := n) p
    have h4 := card_block_le (q := q) (n := n) (p - 1)
    have := NeZero.pos q
    omega

/-- A graph without edges has no `K_t` minor for `t ≥ 2`. -/
lemma noMinor_of_no_adj {V : Type*} {G : SimpleGraph V} (ht : 2 ≤ t) (h : ∀ u v, ¬ G.Adj u v) :
    NoMinor t G := by
  rintro ⟨S, hS⟩
  obtain ⟨u, -, v, -, huv⟩ := hS.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  exact h u v huv

/-- The graph `G_w` has no `K_t` minor if none of the graphs `B(M_i)` has one. -/
theorem noMinor_blockGraph (ht : 2 ≤ t) (M : ℕ → Fin q × Fin q → Bool)
    (hM : ∀ i, NoMinor t (biGraph (M i))) (m : ℕ) : NoMinor t (blockGraph q n m M) := by
  induction m with
  | zero =>
    refine noMinor_cliqueSum (A := {v | v.1 / q ≠ 0}) (B := {v | v.1 / q = 0}) ?_ ?_ ?_ ?_ ?_
    · refine Set.eq_univ_of_forall fun v => ?_
      by_cases h : v.1 / q = 0
      exacts [.inr h, .inl h]
    · rintro u ⟨hu, -⟩ v ⟨hv, -⟩ h
      simp only [Set.mem_ofPred_eq] at hu hv
      rcases h with ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨h, h', -⟩ <;>
        generalize u.1 / q = x at * <;> generalize v.1 / q = y at * <;> omega
    · rintro u ⟨hu, hu'⟩
      exact absurd hu' hu
    · refine noMinor_of_no_adj ht ?_
      rintro ⟨u, hu⟩ ⟨v, hv⟩ h
      simp only [Set.mem_ofPred_eq] at hu hv
      replace h : (blockGraph q n 0 M).Adj u v := h
      rcases h with ⟨-, -, h⟩ | ⟨h, h', -⟩ | ⟨h, h', -⟩ <;>
        generalize u.1 / q = x at * <;> generalize v.1 / q = y at * <;> omega
    · refine noMinor_of_isContained (hM 0) ⟨⟨⟨fun v => .inl (Fin.ofNat q v.1.1), ?_⟩, ?_⟩⟩
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
        have h2 : u.1 / q = v.1 / q := hu.trans hv.symm
        exact fun h1 => h.ne (Subtype.ext (Fin.ext (eq_of_block h2 h1)))
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
        exact Subtype.ext (Fin.ext (eq_of_block (hu.trans hv.symm) (Sum.inl_injective h)))
  | succ m ih =>
    refine noMinor_cliqueSum (A := {v | v.1 / q ≠ m + 1}) (B := {v | v.1 / q = m ∨ v.1 / q = m + 1})
      ?_ ?_ ?_ ?_ ?_
    · refine Set.eq_univ_of_forall fun v => ?_
      by_cases h : v.1 / q = m + 1
      exacts [.inr (.inr h), .inl h]
    · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ h
      simp only [Set.mem_ofPred_eq, not_or, ne_eq, not_not] at hu hv hu' hv'
      rcases h with ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨h, h', -⟩ <;> omega
    · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ huv
      simp only [Set.mem_ofPred_eq] at hu hv hu' hv'
      exact .inl ⟨by omega, huv, by omega⟩
    · refine noMinor_of_isContained ih ⟨⟨⟨fun v => v.1, ?_⟩, Subtype.val_injective⟩⟩
      rintro ⟨u, hu⟩ ⟨v, hv⟩ h
      simp only [Set.mem_ofPred_eq] at hu hv
      replace h : (blockGraph q n (m + 1) M).Adj u v := h
      change (blockGraph q n m M).Adj u v
      rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
      · exact .inl ⟨h, h1, by omega⟩
      · exact .inr (.inl ⟨h, by omega, h2⟩)
      · exact .inr (.inr ⟨h, by omega, h2⟩)
    · refine noMinor_of_isContained (hM m) ⟨⟨⟨fun v => if v.1.1 / q = m then .inl (Fin.ofNat q v.1.1)
        else .inr (Fin.ofNat q v.1.1), ?_⟩, ?_⟩⟩
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
        simp only [Set.mem_ofPred_eq] at hu hv
        have hne : u ≠ v := fun h1 => h.ne (Subtype.ext h1)
        replace h : (blockGraph q n (m + 1) M).Adj u v := h
        rcases h with ⟨h, -, -⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
        · by_cases h3 : u.1 / q = m
          · simp only [h3, h.symm.trans h3, ite_true]
            exact fun h4 => hne (Fin.ext (eq_of_block h h4))
          · simp only [h3, h ▸ h3, ite_false]
            exact fun h4 => hne (Fin.ext (eq_of_block h h4))
        · have h3 : u.1 / q = m := by omega
          have h4 : v.1 / q ≠ m := by omega
          simp only [h3, h4, ite_true, ite_false]
          simp only [h3] at h2
          exact h2
        · have h3 : v.1 / q = m := by omega
          have h4 : u.1 / q ≠ m := by omega
          simp only [h3, h4, ite_true, ite_false]
          simp only [h3] at h2
          exact h2
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
        simp only [Set.mem_ofPred_eq] at hu hv
        refine Subtype.ext (Fin.ext ?_)
        change (if u.1 / q = m then _ else _) = (if v.1 / q = m then _ else _) at h
        by_cases h3 : u.1 / q = m <;> by_cases h4 : v.1 / q = m <;>
          simp only [h3, h4, ite_true, ite_false, reduceCtorEq] at h
        · exact eq_of_block (h3.trans h4.symm) (Sum.inl_injective h)
        · have h5 : u.1 / q = v.1 / q := by omega
          exact eq_of_block h5 (Sum.inr_injective h)

/-! ## Copies of `G_w` -/

omit [NeZero q] in
/-- A half of the statement that good matrices give linked cliques. -/
lemma card_filter_lt {V : Type u} {G : SimpleGraph V} {M : Fin q × Fin q → Bool} {f g : Fin q → V}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hM : ∀ x y, M (x, y) = true → G.Adj (f x) (g y))
    (hd : ∀ X Y : Finset (Fin q), a ≤ X.card → a ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, M (x, y) = true) :
    ∀ X ⊆ univ.image f, a ≤ X.card → ((univ.image g).filter fun r => ∀ x ∈ X, ¬ G.Adj x r).card < a := by
  intro X hX hXa
  by_contra! hc
  have h1 : (univ.filter fun x => f x ∈ X).card = X.card := by
    rw [← card_image_of_injective _ hf]
    congr 1
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hv
      obtain ⟨x, -, rfl⟩ := mem_image.1 (hX hv)
      exact ⟨x, hv, rfl⟩
  have h2 : ((univ.image g).filter fun r => ∀ x ∈ X, ¬ G.Adj x r).card =
      (univ.filter fun y => ∀ x ∈ X, ¬ G.Adj x (g y)).card := by
    rw [filter_image, card_image_of_injective _ hg]
  obtain ⟨x, hx, y, hy, hxy⟩ := hd _ _ (hXa.trans_eq h1.symm) (hc.trans_eq h2)
  exact (mem_filter.1 hy).2 _ (mem_filter.1 hx).2 (hM x y hxy)

omit [NeZero q] in
/-- Two cliques that are joined along a good matrix are linked. -/
lemma link_of_good {V : Type u} {G : SimpleGraph V} {M : Fin q × Fin q → Bool} (h : Good t a M)
    {f g : Fin q → V} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfc : ∀ x y, x ≠ y → G.Adj (f x) (f y)) (hgc : ∀ x y, x ≠ y → G.Adj (g x) (g y))
    (hd : ∀ x y, f x ≠ g y) (hM : ∀ x y, M (x, y) = true → G.Adj (f x) (g y)) :
    Link G a q (univ.image f) (univ.image g) where
  card_left := by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  card_right := by rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  clique_left := by
    rw [coe_image, coe_univ, Set.image_univ]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact hfc x y fun h => hxy (by rw [h])
  clique_right := by
    rw [coe_image, coe_univ, Set.image_univ]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact hgc x y fun h => hxy (by rw [h])
  disj := disjoint_left.2 fun v h1 h2 => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 h1
    obtain ⟨y, -, h3⟩ := mem_image.1 h2
    exact hd x y h3.symm
  right := card_filter_lt hf hg hM h.dense
  left := card_filter_lt (M := flip M) hg hf (fun x y hxy => (hM y x hxy).symm) fun X Y hX hY => by
    obtain ⟨x, hx, y, hy, hxy⟩ := h.dense Y X hY hX
    exact ⟨y, hy, x, hx, hxy⟩
  deg_left p hp := by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    refine (h.row x).trans (Nat.mul_le_mul_left _ ?_)
    rw [filter_image, card_image_of_injective _ hg]
    exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, hM x y (mem_filter.1 hy).2⟩
  deg_right r hr := by
    obtain ⟨y, -, rfl⟩ := mem_image.1 hr
    refine (h.col y).trans (Nat.mul_le_mul_left _ ?_)
    rw [filter_image, card_image_of_injective _ hf]
    exact card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (hM x y (mem_filter.1 hx).2).symm⟩

/-- The vertices of a copy of `G_w`: `f i x` is the image of the `x`-th vertex of `A_i`. -/
structure IsWordCopy {V : Type u} (G : SimpleGraph V) (m : ℕ) (M : ℕ → Fin q × Fin q → Bool)
    (f : ℕ → Fin q → V) : Prop where
  inj : ∀ i ≤ m, ∀ j ≤ m, ∀ x y, f i x = f j y → i = j ∧ x = y
  clique : ∀ i ≤ m, ∀ x y, x ≠ y → G.Adj (f i x) (f i y)
  next : ∀ i < m, ∀ x y, M i (x, y) = true → G.Adj (f i x) (f (i + 1) y)

lemma exists_wordCopy {V : Type u} {G : SimpleGraph V} {M : ℕ → Fin q × Fin q → Bool}
    (hn : q * (m + 1) ≤ n) (h : blockGraph q n m M ⊑ G) : ∃ f, IsWordCopy G m M f := by
  obtain ⟨c⟩ := h
  have hq := NeZero.pos q
  have hlt : ∀ i ≤ m, ∀ x : Fin q, q * i + x < n := fun i hi x => by
    have : q * i + q ≤ q * (m + 1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have := x.2
    omega
  have hdiv : ∀ i (x : Fin q), (q * i + x) / q = i := fun i x => by
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt x.2, add_zero]
  have hmod : ∀ i (x : Fin q), Fin.ofNat q (q * i + x) = x := fun i x => by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.2]
  refine ⟨fun i x => if hi : i ≤ m then c ⟨q * i + x, hlt i hi x⟩ else c ⟨q * 0 + x, hlt 0 (by omega) x⟩,
    ?_, ?_, ?_⟩
  · intro i hi j hj x y h
    simp only [hi, hj, dite_true] at h
    have h1 : q * i + x.1 = q * j + y.1 := congrArg Fin.val (c.injective h)
    have h2 := hdiv i x
    have h3 := hmod i x
    rw [h1, hdiv] at h2
    rw [h1, hmod] at h3
    exact ⟨h2.symm, h3.symm⟩
  · intro i hi x y hxy
    simp only [hi, dite_true]
    refine c.toHom.map_adj (.inl ⟨by simp only [hdiv], fun h => hxy ?_, by simp only [hdiv]; exact hi⟩)
    have : q * i + x.1 = q * i + y.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro i hi x y hxy
    simp only [hi.le, Nat.succ_le_of_lt hi, dite_true]
    exact c.toHom.map_adj (.inr (.inl ⟨by simp only [hdiv], by simp only [hdiv]; exact hi,
      by simp only [hdiv, hmod]; exact hxy⟩))

omit [NeZero q] in
/-- A copy of `G_w` gives a chain of linked cliques. -/
lemma IsWordCopy.chain {V : Type u} {G : SimpleGraph V} {M : ℕ → Fin q × Fin q → Bool}
    {f : ℕ → Fin q → V} (h : IsWordCopy G m M f) (hM : ∀ i < m, Good t a (M i)) :
    Chain G a q m fun i => univ.image (f i) where
  link i hi := link_of_good (hM i hi) (fun x y hxy => (h.inj i hi.le i hi.le x y hxy).2)
    (fun x y hxy => (h.inj (i + 1) hi (i + 1) hi x y hxy).2) (h.clique i hi.le) (h.clique (i + 1) hi)
    (fun x y hxy => by have := (h.inj i hi.le (i + 1) hi x y hxy).1; omega) (h.next i hi)
  disj i hi j hj hij := disjoint_left.2 fun v h1 h2 => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 h1
    obtain ⟨y, -, h3⟩ := mem_image.1 h2
    exact hij (h.inj j hj i hi y x h3).1.symm

end FaithfulUniversalGraphs
