import Conjectures.MultiWordRepresentability.Cover
import Conjectures.MultiWordRepresentability.Frac

/-!
# Lemma A

A covering of a graph obtained by replacing vertices by triangle-free graphs of large
fractional chromatic number leaves, on a suitable choice of one vertex in every copy, one
colour that is not needed at that vertex.
-/

namespace MultiWordRepresentability

open Finset SimpleGraph

universe u v w

theorem triangleFree_of_hom {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (h : H.CliqueFree 3) : G.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨a, b, c, h1, h2, h3, -⟩ := is3Clique_iff.1 ht
  exact h _ (is3Clique_triple_iff.2 ⟨f.map_adj h1, f.map_adj h2, f.map_adj h3⟩)

/-- **(F6)** If `G` is triangle-free and `χ_f(G) > 2 ^ C`, then `c(G) ≥ C`. -/
theorem le_cc_of_lt_chif {V : Type u} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (ht : G.CliqueFree 3) {C : ℕ} (h : (2 : ℝ) ^ C < chif G) : C ≤ cc G := by
  have h1 := chif_le_colorable (colorable_two_pow_cc ht)
  push_cast at h1
  exact ((pow_lt_pow_iff_right₀ (by norm_num)).1 (h.trans_le h1)).le

/-- Choose `x i` with the probabilities `p i`, independently. If every event `Bad i j` has
probability at most `ε`, whatever the choices at the indices other than `i`, and there are
fewer than `1 / ε` ordered pairs, then all of them can be avoided. -/
theorem exists_choice {I : Type u} [Fintype I] {W : I → Type v} [∀ i, Fintype (W i)]
    (p : ∀ i, W i → ℝ) (h0 : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (Bad : I → I → (∀ i, W i) → Prop) (ε : ℝ)
    (h : ∀ i j, i ≠ j → ∀ x : ∀ i, W i, ∀ T : Finset (W i),
      (∀ a ∈ T, ∃ y : ∀ i, W i, y i = a ∧ (∀ k ≠ i, y k = x k) ∧ Bad i j y) →
        ∑ a ∈ T, p i a ≤ ε)
    (hε : (Fintype.card I * (Fintype.card I - 1) : ℕ) * ε < 1) :
    ∃ x : ∀ i, W i, ∀ i j, i ≠ j → ¬ Bad i j x := by
  classical
  by_contra hc
  push Not at hc
  let pr : (∀ i, W i) → ℝ := fun x => ∏ i, p i (x i)
  have pr0 : ∀ x, 0 ≤ pr x := fun x => prod_nonneg fun i _ => h0 i _
  have pr1 : ∑ x, pr x = 1 := by
    have := Fintype.prod_sum fun i a => p i a
    rw [← this]
    simp [h1]
  have step : ∀ i j, i ≠ j → ∑ x, pr x * (if Bad i j x then 1 else 0) ≤ ε := by
    intro i j hij
    have swap : ∑ x, ∑ a, pr (Function.update x i a) * p i (x i) *
        (if Bad i j (Function.update x i a) then 1 else 0)
          = ∑ x, ∑ a, pr x * p i a * (if Bad i j x then 1 else 0) := by
      rw [← sum_product', ← sum_product']
      refine sum_nbij' (fun z => (Function.update z.1 i z.2, z.1 i))
        (fun z => (Function.update z.1 i z.2, z.1 i)) ?_ ?_ ?_ ?_ ?_ <;> simp
    have key : ∀ x a, pr (Function.update x i a) * p i (x i) = pr x * p i a := by
      intro x a
      simp only [pr]
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun k => p k (x k))
        (mem_univ i), Function.update_self]
      have : ∏ k ∈ univ.erase i, p k (Function.update x i a k) =
          ∏ k ∈ univ.erase i, p k (x k) :=
        prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
      rw [this]
      ring
    calc ∑ x, pr x * (if Bad i j x then 1 else 0)
        = ∑ x, ∑ a, pr x * p i a * (if Bad i j x then 1 else 0) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_mul, ← mul_sum, h1, mul_one]
      _ = ∑ x, ∑ a, pr x * p i a * (if Bad i j (Function.update x i a) then 1 else 0) := by
          rw [← swap]
          simp only [key]
      _ = ∑ x, pr x * ∑ a with Bad i j (Function.update x i a), p i a := by
          refine sum_congr rfl fun x _ => ?_
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ x, pr x * ε := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h i j hij x _ ?_) (pr0 x)
          intro a ha
          exact ⟨_, Function.update_self _ _ _, fun k hk => Function.update_of_ne hk _ _,
            (mem_filter.1 ha).2⟩
      _ = ε := by rw [← sum_mul, pr1, one_mul]
  have : (1 : ℝ) ≤ ∑ z ∈ (univ : Finset I).offDiag, ε := by
    calc (1 : ℝ) = ∑ x, pr x := pr1.symm
      _ ≤ ∑ x, ∑ z ∈ (univ : Finset I).offDiag, pr x * (if Bad z.1 z.2 x then 1 else 0) := by
          refine sum_le_sum fun x _ => ?_
          obtain ⟨i, j, hij, hb⟩ := hc x
          have := single_le_sum (s := (univ : Finset I).offDiag)
            (f := fun z => pr x * (if Bad z.1 z.2 x then 1 else 0))
            (fun z _ => mul_nonneg (pr0 x) (by split_ifs <;> simp))
            (a := (i, j)) (mem_offDiag.2 ⟨mem_univ i, mem_univ j, hij⟩)
          simpa [hb] using this
      _ = ∑ z ∈ (univ : Finset I).offDiag, ∑ x, pr x * (if Bad z.1 z.2 x then 1 else 0) :=
          sum_comm
      _ ≤ _ := sum_le_sum fun z hz => step _ _ (mem_offDiag.1 hz).2.2
  rw [sum_const, offDiag_card, card_univ, nsmul_eq_mul, ← Nat.mul_sub_one] at this
  linarith

/-- The maximal choice in the proof of Lemma A, for one of the graphs `Q i`. The graphs
`H c` cover `Q`. There are a set `S` of colours, not all, and probabilities on the vertices
such that a set on which a colour outside `S` is bipartite has probability at most `1 / l`. -/
theorem exists_weights {W : Type v} [Fintype W] {Q : SimpleGraph W} (ht : Q.CliqueFree 3)
    {κ : Type w} [Fintype κ] (H : κ → SimpleGraph W)
    (hH : ∀ x y, Q.Adj x y ↔ ∃ c, (H c).Adj x y) (S₀ : Finset κ)
    (h₀ : ∀ c ∈ S₀, IsComparability (H c)) {l : ℝ} (hl : 1 ≤ l)
    (hχ : (2 * l) ^ Fintype.card κ < chif Q) :
    ∃ (S : Finset κ) (p : W → ℝ), S ≠ univ ∧ S₀ ⊆ S ∧ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      ∀ c ∉ S, ∀ A : Finset W, ((H c).induce (A : Set W)).Colorable 2 → ∑ a ∈ A, p a ≤ 1 / l := by
  classical
  have hl0 : 0 < l := one_pos.trans_le hl
  have hQ : 0 < chif Q := lt_trans (by positivity) hχ
  let P : Finset κ → Prop := fun S => S₀ ⊆ S ∧ ∃ B : Set W,
    (∀ c ∈ S, ((H c).induce B).Colorable 2) ∧ chif Q / l ^ #S ≤ chif (Q.induce B)
  have hP0 : P S₀ := by
    refine ⟨subset_rfl, Set.univ, fun c hc => ?_, ?_⟩
    · refine ((h₀ c hc).comap Subtype.val).colorable 
        (triangleFree_of_hom (H := Q) ⟨Subtype.val, fun {x y} h => (hH _ _).2 ⟨c, h⟩⟩ ht)
    · refine (div_le_self hQ.le (one_le_pow₀ hl)).trans ?_
      exact chif_le_of_hom ⟨fun x => ⟨x, trivial⟩, fun h => h⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.filter P) card ⟨S₀, by simpa using hP0⟩
  obtain ⟨hS0, B, hB, hBχ⟩ := (mem_filter.1 hS).2
  have hB0 : 0 < chif (Q.induce B) := lt_of_lt_of_le (by positivity) hBχ
  obtain ⟨ν, n0, n1, n2⟩ := exists_dual (Q.induce B)
  refine ⟨S, fun a => if h : a ∈ B then ν ⟨a, h⟩ / chif (Q.induce B) else 0, ?_, hS0, ?_, ?_, ?_⟩
  · rintro rfl
    have hc : (Q.induce B).Colorable (2 ^ Fintype.card κ) :=
      colorable_two_pow (fun c => (H c).induce B) (fun c => hB c (mem_univ c))
        fun x y h => (hH _ _).1 h
    have h1 := hBχ.trans (chif_le_colorable hc)
    rw [card_univ, div_le_iff₀ (by positivity)] at h1
    push_cast at h1
    rw [← mul_pow] at h1
    linarith
  · intro a
    dsimp only
    split_ifs
    · exact div_nonneg (n0 _) hB0.le
    · exact le_rfl
  · rw [← sum_filter_of_ne (p := (· ∈ B)) (fun a _ h => by by_contra hb; simp [hb] at h),
      sum_subtype (p := (· ∈ B)) _ (by simp)]
    simp only [Subtype.coe_prop, dite_true, Subtype.coe_eta]
    rw [← sum_div, n1, div_self hB0.ne']
  · intro c hc A hA
    have hmap : (univ.filter fun v : B => v.1 ∈ A).map (Function.Embedding.subtype _) =
        A.filter (· ∈ B) := by
      ext a
      simp [and_comm]
    rw [← sum_filter_of_ne (p := (· ∈ B)) (fun a _ h => by by_contra hb; simp [hb] at h),
      ← hmap, sum_map]
    simp only [Function.Embedding.subtype_apply, Subtype.coe_prop, dite_true, Subtype.coe_eta]
    rw [← sum_div, div_le_div_iff₀ hB0 hl0, one_mul]
    have h1 : ∑ v : B with v.1 ∈ A, ν v ≤ chif ((Q.induce B).induce {v : B | v.1 ∈ A}) :=
      dual_le n0 n2 {v : B | v.1 ∈ A}
    have h2 : chif ((Q.induce B).induce {v : B | v.1 ∈ A}) ≤ chif (Q.induce (↑A ∩ B)) :=
      chif_le_of_hom ⟨fun v => ⟨v.1.1, v.2, v.1.2⟩, fun h => h⟩
    have h3 : chif (Q.induce (↑A ∩ B)) < chif Q / l ^ (#S + 1) := by
      by_contra h3
      push Not at h3
      have : P (insert c S) := by
        refine ⟨hS0.trans (subset_insert _ _), ↑A ∩ B, fun d hd => ?_, ?_⟩
        · rcases mem_insert.1 hd with rfl | hd
          · obtain ⟨C⟩ := hA
            exact ⟨C.comp ⟨fun v => ⟨v.1, v.2.1⟩, fun h => h⟩⟩
          · obtain ⟨C⟩ := hB d hd
            exact ⟨C.comp ⟨fun v => ⟨v.1, v.2.2⟩, fun h => h⟩⟩
        · rwa [card_insert_of_notMem hc]
      have := hmax _ (mem_filter.2 ⟨mem_univ _, this⟩)
      rw [card_insert_of_notMem hc] at this
      omega
    calc (∑ v : B with v.1 ∈ A, ν v) * l ≤ chif Q / l ^ (#S + 1) * l := by
          gcongr
          exact h1.trans (h2.trans h3.le)
      _ = chif Q / l ^ #S := by rw [pow_succ]; field_simp
      _ ≤ _ := hBχ

/-- The graph obtained from `Γ` by replacing every vertex `i` by the graph `Q i`. -/
def blow {I : Type u} {W : I → Type v} (Γ : SimpleGraph I) (Q : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (Σ i, W i) where
  Adj a b := Γ.Adj a.1 b.1 ∨ ∃ (i : I) (x y : W i), a = ⟨i, x⟩ ∧ b = ⟨i, y⟩ ∧ (Q i).Adj x y
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun ⟨i, x, y, h1, h2, h⟩ =>
    ⟨i, y, x, h2, h1, h.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ (h | ⟨j, a, b, h1, h2, h⟩)
    · exact h.ne rfl
    · obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
      obtain rfl := eq_of_heq h1
      obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h2
      exact h.ne (eq_of_heq h2)⟩

theorem blow_adj_same {I : Type u} {W : I → Type v} {Γ : SimpleGraph I}
    {Q : ∀ i, SimpleGraph (W i)} {i : I} {x y : W i} :
    (blow Γ Q).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (Q i).Adj x y := by
  constructor
  · rintro (h | ⟨j, a, b, h1, h2, h⟩)
    · exact absurd rfl h.ne
    · obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
      obtain rfl := eq_of_heq h1
      obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h2
      obtain rfl := eq_of_heq h2
      exact h
  · exact fun h => .inr ⟨i, x, y, rfl, rfl, h⟩

/-- **Lemma A.** The graph `Γ` has `N ≥ 1` vertices, and every vertex `i` is replaced by a
triangle-free graph `Q i` with `χ_f(Q i) > (2 r N ^ 2) ^ r`. The result is covered by the `r`
word-representable graphs `H c`; those with `c ∈ S₀` are comparability graphs. Then there
are vertices `x i` of `Q i` and colours `c i ∉ S₀` such that for every edge `i j` of `Γ` the
edge joining `x i` and `x j` lies in some `H d` with `d ≠ c i` and `d ≠ c j`. The written
proof uses this for `S₀` empty or with one element. -/
theorem lemma_A {I : Type u} [Fintype I] [Nonempty I] {W : I → Type v} [∀ i, Finite (W i)]
    (Γ : SimpleGraph I) (Q : ∀ i, SimpleGraph (W i)) (ht : ∀ i, (Q i).CliqueFree 3)
    {κ : Type w} [Fintype κ] [Nonempty κ]
    (hχ : ∀ i, (2 * (Fintype.card κ : ℝ) * (Fintype.card I : ℝ) ^ 2) ^ Fintype.card κ
      < chif (Q i))
    (H : κ → SimpleGraph (Σ i, W i)) (hs : ∀ c, Semi (H c))
    (hH : ∀ a b, (blow Γ Q).Adj a b ↔ ∃ c, (H c).Adj a b)
    (S₀ : Finset κ) (h₀ : ∀ c ∈ S₀, IsComparability (H c)) :
    ∃ (x : ∀ i, W i) (c : I → κ), (∀ i, c i ∉ S₀) ∧
      ∀ i j, Γ.Adj i j → ∃ d, d ≠ c i ∧ d ≠ c j ∧ (H d).Adj ⟨i, x i⟩ ⟨j, x j⟩ := by
  classical
  have := fun i => Fintype.ofFinite (W i)
  set r := Fintype.card κ with hr
  set N := Fintype.card I with hN
  have hr1 : 1 ≤ r := Fintype.card_pos
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hl : (1 : ℝ) ≤ r * N ^ 2 := one_le_mul_of_one_le_of_one_le hr' (one_le_pow₀ hN')
  let e : ∀ i, W i → Σ i, W i := fun i a => ⟨i, a⟩
  have hsel := fun i => exists_weights (ht i) (fun c => (H c).comap (e i))
    (fun x y => blow_adj_same.symm.trans (hH _ _)) S₀ (fun c hc => (h₀ c hc).comap (e i)) hl
    (by simpa only [mul_assoc] using hχ i)
  choose S p hS hS0 p0 p1 hp using hsel
  have hcol : ∀ z : Sym2 (Σ i, W i), ∃ c, z ∈ (blow Γ Q).edgeSet → z ∈ (H c).edgeSet := by
    intro z
    by_cases hz : z ∈ (blow Γ Q).edgeSet
    · induction z with
      | _ a b =>
        obtain ⟨c, hc⟩ := (hH a b).1 hz
        exact ⟨c, fun _ => hc⟩
    · exact ⟨Classical.arbitrary κ, fun h => absurd h hz⟩
  choose col hcol using hcol
  obtain ⟨x, hx⟩ := exists_choice p p0 p1
    (fun i j x => Γ.Adj i j ∧ col s(e i (x i), e j (x j)) ∉ S i) (1 / (N : ℝ) ^ 2) (by
      intro i j hij x T hT
      by_cases hadj : Γ.Adj i j
      swap
      · rw [show T = ∅ from eq_empty_of_forall_notMem fun a ha => by
          obtain ⟨y, -, -, h, -⟩ := hT a ha
          exact hadj h]
        simp only [sum_empty]
        positivity
      have hT' : ∀ a ∈ T, col s(e i a, e j (x j)) ∈ univ \ S i := fun a ha => by
        obtain ⟨y, rfl, h1, -, h2⟩ := hT a ha
        rw [h1 j hij.symm] at h2
        simpa using h2
      rw [← sum_fiberwise_of_maps_to hT']
      calc ∑ c ∈ univ \ S i, ∑ a ∈ T with col s(e i a, e j (x j)) = c, p i a
          ≤ ∑ c ∈ univ \ S i, 1 / ((r : ℝ) * N ^ 2) := by
            refine sum_le_sum fun c hc => hp i c (by simpa using hc) _ ?_
            have hnb : ∀ a : {a // a ∈ T.filter fun a => col s(e i a, e j (x j)) = c},
                (H c).Adj (e j (x j)) (e i a.1) := by
              rintro ⟨a, ha⟩
              have h := hcol s(e i a, e j (x j)) (Or.inl hadj)
              rw [(mem_filter.1 ha).2] at h
              exact SimpleGraph.Adj.symm h
            refine ((hs c).neighbours _ (fun a : {a // a ∈ T.filter fun a =>
              col s(e i a, e j (x j)) = c} => e i a.1) hnb).colorable ?_
            exact triangleFree_of_hom (H := Q i) ⟨fun a => a.1, fun {a b} h =>
              blow_adj_same.1 ((hH _ _).2 ⟨c, h⟩)⟩ (ht i)
        _ ≤ ∑ c : κ, 1 / ((r : ℝ) * N ^ 2) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
        _ = 1 / (N : ℝ) ^ 2 := by
            rw [sum_const, card_univ, nsmul_eq_mul, ← hr]
            field_simp) (by
      rw [← hN, mul_one_div, div_lt_one (by positivity)]
      have : N * (N - 1) < N ^ 2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact_mod_cast this)
  have hc : ∀ i, ∃ c, c ∉ S i := fun i => by
    by_contra h
    push Not at h
    exact hS i (eq_univ_of_forall h)
  choose c hc using hc
  refine ⟨x, c, fun i h => hc i (hS0 i h), fun i j hij => ?_⟩
  have h1 := hx i j hij.ne
  have h2 := hx j i hij.ne.symm
  simp only [not_and, not_not] at h1 h2
  have h1 := h1 hij
  have h2 := h2 hij.symm
  rw [Sym2.eq_swap] at h2
  refine ⟨_, fun h => hc i (h ▸ h1), fun h => hc j (h ▸ h2), hcol s(e i (x i), e j (x j)) ?_⟩
  exact Or.inl hij

end MultiWordRepresentability
