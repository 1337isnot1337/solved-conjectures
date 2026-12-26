import Mathlib
import Definitions.Def_Prove2MeWeetmanLocal

set_option maxHeartbeats 2000000

lemma ite_eq_left {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := if_pos h

lemma ite_eq_right {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := if_neg h

-- ==== from WeetmanLocalFinite/Link.lean ====
/-!
# The links: finite strongly regular graphs in which nonadjacent vertices have one common neighbour

`Link H k q` collects what the argument uses about a finite graph `H` that is strongly regular with
parameters `(v, k, q - 1, 1)`. This file proves the finite statements about such graphs:

* `Link.degree_lower_bound`: if `H` is not complete then `q * (q + 1) ≤ k`;
* `Link.quadratic_form_le`: the bound on the adjacency form by the positive nonprincipal eigenvalue;
* `Link.expansion_lines` and `Link.expansion_spectral`: two lower bounds for the size of the closed
  neighbourhood of a set of vertices;
* `Link.expansion`: the expansion lemma, `(31/32) k c ≤ D (1 + 4 c / k)`.
-/

open Finset

namespace WeetmanLocalFinite

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A finite graph of degree `k` in which adjacent vertices have `q - 1` common neighbours, and
distinct nonadjacent vertices have exactly one. -/
structure Link (H : SimpleGraph W) [DecidableRel H.Adj] (k q : ℕ) : Prop where
  reg : ∀ u, #{z | H.Adj u z} = k
  adj : ∀ u w, H.Adj u w → #{z | H.Adj u z ∧ H.Adj w z} + 1 = q
  nonadj : ∀ u w, u ≠ w → ¬ H.Adj u w → #{z | H.Adj u z ∧ H.Adj w z} = 1

omit [DecidableEq W] in
/-- A strongly regular graph with parameters `(v, k, l, 1)` is a link with `q = l + 1`. -/
theorem Link.of_isSRGWith {H : SimpleGraph W} [DecidableRel H.Adj] {v k l : ℕ}
    (h : H.IsSRGWith v k l 1) : Link H k (l + 1) where
  reg u := by
    rw [← h.regular u, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z; simp
  adj u w huw := by
    rw [← h.of_adj u w huw, Fintype.card_subtype]
    congr 2
  nonadj u w hne huw := by
    rw [← h.of_not_adj hne huw, Fintype.card_subtype]
    congr 1

namespace Link

variable {H : SimpleGraph W} [DecidableRel H.Adj] {k q : ℕ}

omit [DecidableEq W] in
theorem exists_common (h : Link H k q) {u w : W} (hne : u ≠ w) (hn : ¬ H.Adj u w) :
    ∃ z, H.Adj u z ∧ H.Adj w z := by
  have := h.nonadj u w hne hn
  obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #{z | H.Adj u z ∧ H.Adj w z})
  exact ⟨z, by simpa using hz⟩

omit [DecidableEq W] in
/-- Two vertices with two distinct common neighbours are equal or adjacent. -/
theorem eq_or_adj (h : Link H k q) {a b u w : W} (huw : u ≠ w) (hau : H.Adj a u)
    (haw : H.Adj a w) (hbu : H.Adj b u) (hbw : H.Adj b w) : a = b ∨ H.Adj a b := by
  by_contra! hc
  have h1 := h.nonadj a b hc.1 hc.2
  exact huw (card_le_one.1 h1.le u (by simp [*]) w (by simp [*]))

/-! ### The degree -/

/-- The clique of `b` among the neighbours of `y` has `q` members. -/
theorem card_clique (h : Link H k q) {y b : W} (hyb : H.Adj y b) :
    #{z | H.Adj y z ∧ (z = b ∨ H.Adj b z)} = q := by
  have : ({z | H.Adj y z ∧ (z = b ∨ H.Adj b z)} : Finset W)
      = insert b ({z | H.Adj y z ∧ H.Adj b z} : Finset W) := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · tauto
    · rintro (rfl | h) <;> tauto
  rw [this, card_insert_of_notMem (by simp), h.adj y b hyb]

/-- Pairwise nonadjacent neighbours of one vertex lie on distinct lines, so there are at most
`k / q` of them. -/
theorem card_mul_le (h : Link H k q) {y : W} (S : Finset W) (hS : ∀ b ∈ S, H.Adj y b)
    (hind : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ¬ H.Adj b c) : #S * q ≤ k := by
  have hd : (S : Set W).PairwiseDisjoint
      (fun b => ({z | H.Adj y z ∧ (z = b ∨ H.Adj b z)} : Finset W)) := by
    intro b hb c hc hbc
    simp only [Function.onFun]
    rw [disjoint_left]
    intro z hz hz'
    simp only [mem_filter, mem_univ, true_and] at hz hz'
    have hbc' := hind b hb c hc hbc
    obtain ⟨hyz, h1⟩ := hz
    obtain ⟨-, h2⟩ := hz'
    rcases h1 with rfl | h1
    · rcases h2 with h2 | h2
      · exact hbc h2
      · exact hbc' h2.symm
    rcases h2 with rfl | h2
    · exact hbc' h1
    rcases h.eq_or_adj hyz.ne (hS b hb).symm h1 (hS c hc).symm h2 with h3 | h3
    · exact hbc h3
    · exact hbc' h3
  have h1 : #(S.biUnion (fun b => ({z | H.Adj y z ∧ (z = b ∨ H.Adj b z)} : Finset W)))
      = #S * q := by
    rw [card_biUnion hd, sum_congr rfl (fun b hb => h.card_clique (hS b hb)), sum_const,
      smul_eq_mul]
  rw [← h1, ← h.reg y]
  exact card_le_card fun z hz => by
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hz ⊢
    obtain ⟨b, -, hb, -⟩ := hz; exact hb

/-- If a link is not complete, its degree is at least `q (q + 1)`. -/
theorem degree_lower_bound (h : Link H k q) (hH : H ≠ ⊤) : q * (q + 1) ≤ k := by
  obtain ⟨p, y, hpy, hn⟩ : ∃ p y, p ≠ y ∧ ¬ H.Adj p y := by
    by_contra! hc
    exact hH (by ext a b; exact ⟨fun h => h.ne, fun h => hc a b h⟩)
  obtain ⟨w, hpw, hyw⟩ := h.exists_common hpy hn
  -- a neighbour of `p` off the line `pw`
  obtain ⟨a, hpa, haw, hanw⟩ : ∃ a, H.Adj p a ∧ a ≠ w ∧ ¬ H.Adj w a := by
    by_contra! hc
    have h1 : #{z | H.Adj p z ∧ (z = w ∨ H.Adj w z)} = k := by
      rw [← h.reg p]; congr 1; ext z
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      intro hz; by_cases hzw : z = w
      · exact Or.inl hzw
      · exact Or.inr (hc z hz hzw)
    rw [h.card_clique hpw] at h1
    have h2 := h.card_mul_le (y := w) {p, y} (by simp [hpw.symm, hyw.symm])
      (by
        have hn' : ¬ H.Adj y p := fun h => hn h.symm
        intro b hb c hc hbc
        simp only [mem_insert, mem_singleton] at hb hc
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all)
    rw [card_pair hpy] at h2
    have : 0 < k := by
      rw [← h.reg p]; exact card_pos.2 ⟨w, by simp [hpw]⟩
    omega
  set A : Finset W := {z | H.Adj p z ∧ (z = a ∨ H.Adj a z)} with hA
  have hAcard : #A = q := h.card_clique hpa
  have hAw : ∀ z ∈ A, z ≠ w ∧ ¬ H.Adj w z := by
    intro z hz
    simp only [hA, mem_filter, mem_univ, true_and] at hz
    obtain ⟨hpz, rfl | haz⟩ := hz
    · exact ⟨haw, hanw⟩
    · refine ⟨fun hh => hanw (hh ▸ haz.symm), fun hwz => ?_⟩
      rcases h.eq_or_adj hpz.ne hpa.symm haz hpw.symm hwz with h3 | h3
      · exact haw h3
      · exact hanw h3.symm
  have hAp : ∀ z ∈ A, H.Adj p z := fun z hz => by
    simp only [hA, mem_filter, mem_univ, true_and] at hz; exact hz.1
  have hAy : ∀ z ∈ A, y ≠ z ∧ ¬ H.Adj y z := by
    intro z hz
    refine ⟨fun hh => hn (hh ▸ hAp z hz), fun hyz => ?_⟩
    have := card_le_one.1 (h.nonadj p y hpy hn).le z (by simp [hAp z hz, hyz]) w
      (by simp [hpw, hyw])
    exact (hAw z hz).1 this
  have hex : ∀ z, ∃ b, z ∈ A → H.Adj y b ∧ H.Adj z b := by
    intro z
    by_cases hz : z ∈ A
    · obtain ⟨b, hb⟩ := h.exists_common (hAy z hz).1 (hAy z hz).2
      exact ⟨b, fun _ => hb⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose f hf using hex
  have hfw : ∀ z ∈ A, f z ≠ w := fun z hz hh =>
    (hAw z hz).2 (hh ▸ (hf z hz).2.symm)
  have hfp : ∀ z ∈ A, ¬ H.Adj p (f z) := by
    intro z hz hp
    exact hfw z hz (card_le_one.1 (h.nonadj p y hpy hn).le (f z) (by simp [(hf z hz).1, hp]) w
      (by simp [hpw, hyw]))
  have hfp' : ∀ z ∈ A, p ≠ f z := fun z hz hh => hn (hh ▸ (hf z hz).1.symm)
  have hfwn : ∀ z ∈ A, ¬ H.Adj w (f z) := by
    intro z hz hwf
    rcases h.eq_or_adj (hfp' z hz) hpw.symm hwf (hAp z hz).symm (hf z hz).2 with h3 | h3
    · exact (hAw z hz).1 h3.symm
    · exact (hAw z hz).2 h3
  have hAA : ∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → H.Adj z z' := by
    intro z hz z' hz' hne
    simp only [hA, mem_filter, mem_univ, true_and] at hz hz'
    rcases hz.2 with rfl | h1
    · rcases hz'.2 with rfl | h2
      · exact absurd rfl hne
      · exact h2
    rcases hz'.2 with rfl | h2
    · exact h1.symm
    exact (h.eq_or_adj hpa.ne hz.1.symm h1.symm hz'.1.symm h2.symm).resolve_left hne
  have hff : ∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → f z ≠ f z' ∧ ¬ H.Adj (f z) (f z') := by
    intro z hz z' hz' hne
    have hzz := hAA z hz z' hz' hne
    have key : ∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → ¬ H.Adj z' (f z) := by
      intro z hz z' hz' hne h1
      rcases h.eq_or_adj hne (hAp z hz) (hAp z' hz') (hf z hz).2.symm h1.symm with h3 | h3
      · exact hfp' z hz h3
      · exact hfp z hz h3
    refine ⟨fun hh => key z hz z' hz' hne (hh ▸ (hf z' hz').2), fun hadj => ?_⟩
    have h1 : z ≠ f z' := fun hh => (hAy z hz).2 (hh ▸ (hf z' hz').1)
    rcases h.eq_or_adj h1 hzz.symm (hf z' hz').2 (hf z hz).2.symm hadj with h3 | h3
    · exact (hAy z' hz').2 (h3 ▸ (hf z hz).1)
    · exact key z hz z' hz' hne h3
  have hinj : Set.InjOn f A := fun z hz z' hz' hh => by
    by_contra hne; exact (hff z hz z' hz' hne).1 hh
  have hw : w ∉ A.image f := by
    simp only [mem_image, not_exists, not_and]; exact hfw
  have := h.card_mul_le (y := y) (insert w (A.image f))
    (by
      intro b hb
      rcases mem_insert.1 hb with rfl | hb
      · exact hyw
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb; exact (hf z hz).1)
    (by
      intro b hb c hc hbc
      rcases mem_insert.1 hb with rfl | hb
      · rcases mem_insert.1 hc with rfl | hc
        · exact absurd rfl hbc
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 hc; exact hfwn z hz
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
        rcases mem_insert.1 hc with rfl | hc
        · exact fun h => hfwn z hz h.symm
        · obtain ⟨z', hz', rfl⟩ := mem_image.1 hc
          exact (hff z hz z' hz' (fun hh => hbc (by rw [hh]))).2)
  rw [card_insert_of_notMem hw, card_image_of_injOn hinj, hAcard] at this
  linarith [mul_comm q (q + 1)]

/-! ### The adjacency form -/

/-- The equation `A² = (k-1) + (q-2) A + J`, as an identity of quadratic forms. -/
theorem sum_sq_neighbors (h : Link H k q) (g : W → ℝ) :
    ∑ u, (∑ w with H.Adj u w, g w) ^ 2
      = (k - 1) * ∑ u, g u ^ 2 + (q - 2) * ∑ u, ∑ w with H.Adj u w, g u * g w
        + (∑ u, g u) ^ 2 := by
  have h1 : ∀ w w', ∑ u, (if H.Adj u w then g w else 0) * (if H.Adj u w' then g w' else 0)
      = (k - 1) * (if w = w' then g w * g w' else 0)
        + (q - 2) * (if H.Adj w w' then g w * g w' else 0) + g w * g w' := by
    intro w w'
    have h2 : ∑ u, (if H.Adj u w then g w else 0) * (if H.Adj u w' then g w' else 0)
        = #{z | H.Adj w z ∧ H.Adj w' z} * (g w * g w') := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      simp only [H.adj_comm u]
      by_cases a : H.Adj w u <;> by_cases b : H.Adj w' u <;> simp [a, b]
    rw [h2]
    by_cases hw : w = w'
    · subst hw
      simp only [and_self, h.reg, ite_true, SimpleGraph.irrefl, ite_false]; ring
    by_cases ha : H.Adj w w'
    · have := h.adj w w' ha
      have h3 : (#{z | H.Adj w z ∧ H.Adj w' z} : ℝ) = q - 1 := by
        rw [← this]; push_cast; ring
      rw [h3]; simp only [hw, ha, ite_true, ite_false]; ring
    · rw [h.nonadj w w' hw ha]; simp only [hw, ha, ite_false]; push_cast; ring
  calc ∑ u, (∑ w with H.Adj u w, g w) ^ 2
      = ∑ u, ∑ w, ∑ w', (if H.Adj u w then g w else 0) * (if H.Adj u w' then g w' else 0) := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_filter, sq, sum_mul_sum]
    _ = ∑ w, ∑ w', ∑ u, (if H.Adj u w then g w else 0) * (if H.Adj u w' then g w' else 0) := by
        rw [sum_comm]; exact sum_congr rfl fun w _ => sum_comm
    _ = _ := by
        simp_rw [h1, sum_add_distrib, ← mul_sum, sum_filter, mul_sum, mul_ite, mul_zero]
        congr 1
        · congr 1
          refine sum_congr rfl fun u _ => by rw [sum_ite_eq]; simp [sq]
        · rw [sq, sum_mul_sum]

omit [DecidableEq W] in
theorem sum_neighbors_sum (h : Link H k q) (g : W → ℝ) :
    ∑ u, ∑ w with H.Adj u w, g w = k * ∑ u, g u := by
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [H.adj_comm _ w, h.reg]

/-- The number of vertices of a link. -/
theorem card_eq (h : Link H k q) (w₀ : W) :
    (Fintype.card W : ℝ) = 1 + k + k * (k - q) := by
  have h1 := h.sum_sq_neighbors (fun _ => 1)
  have hpos : (0 : ℝ) < Fintype.card W := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨w₀⟩
  simp only [sum_const, h.reg, nsmul_eq_mul, mul_one, one_pow, card_univ] at h1
  have : (Fintype.card W : ℝ) * (k ^ 2 - (k - 1) - (q - 2) * k - Fintype.card W) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 this with h2 | h2
  · exact absurd h2 hpos.ne'
  · linear_combination -h2

/-- For the positive root `θ` of `t² = (q-2) t + (k-1)`, the adjacency form is at most `θ` on
functions with sum zero and `k` on constants. -/
theorem quadratic_form_le (h : Link H k q) (w₀ : W) {θ : ℝ}
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) (hθ' : (q : ℝ) - 2 < 2 * θ) (g : W → ℝ) :
    ∑ u, ∑ w with H.Adj u w, g u * g w
      ≤ θ * ∑ u, g u ^ 2 + (k - θ) / Fintype.card W * (∑ u, g u) ^ 2 := by
  have hcard := h.card_eq w₀
  have hpos : (0 : ℝ) < Fintype.card W := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨w₀⟩
  have h1 := h.sum_sq_neighbors g
  have h2 := h.sum_neighbors_sum g
  set n : ℝ := (Fintype.card W : ℝ)
  set S := ∑ u, g u
  set N := ∑ u, g u ^ 2
  set Q := ∑ u, ∑ w with H.Adj u w, g u * g w with hQ
  have h3 : ∑ u, (θ * g u - ∑ w with H.Adj u w, g w) = (θ - k) * S := by
    rw [sum_sub_distrib, h2, ← mul_sum]; ring
  have h4 : ∑ u, (θ * g u - ∑ w with H.Adj u w, g w) ^ 2
      = θ ^ 2 * N - 2 * θ * Q + ((k - 1) * N + (q - 2) * Q + S ^ 2) := by
    rw [← h1, hQ, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum]; ring
  have h5 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset W))
    (f := fun u => θ * g u - ∑ w with H.Adj u w, g w)
  rw [h3, h4, card_univ] at h5
  have h6 : 0 ≤ (2 * θ - (q - 2)) * (n * (θ * N) + (k - θ) * S ^ 2 - n * Q) := by
    have e : (2 * θ - (q - 2)) * (n * (θ * N) + (k - θ) * S ^ 2 - n * Q)
        = n * (θ ^ 2 * N - 2 * θ * Q + ((k - 1) * N + (q - 2) * Q + S ^ 2))
          - ((θ - k) * S) ^ 2 := by
      linear_combination (n * N - S ^ 2) * hθ - S ^ 2 * hcard
    rw [e]; exact sub_nonneg.2 h5
  have h7 : 0 ≤ n * (θ * N) + (k - θ) * S ^ 2 - n * Q :=
    nonneg_of_mul_nonneg_right h6 (by linarith)
  have h8 : θ * N + (k - θ) / n * S ^ 2 - Q
      = (n * (θ * N) + (k - θ) * S ^ 2 - n * Q) / n := by
    field_simp
  have := div_nonneg h7 hpos.le
  linarith

/-- The spectral lower bound for the closed neighbourhood of a set. -/
theorem expansion_spectral (h : Link H k q) (w₀ : W) (hq : 2 ≤ q) {θ : ℝ}
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) (hθ' : (q : ℝ) - 2 < 2 * θ) (P : Finset W) :
    ((k : ℝ) * #P) ^ 2 ≤ #{z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z}
      * (θ ^ 2 * #P + (k ^ 2 - θ ^ 2) / Fintype.card W * (#P : ℝ) ^ 2) := by
  have hcard := h.card_eq w₀
  have hpos : (0 : ℝ) < Fintype.card W := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨w₀⟩
  set g : W → ℝ := fun u => if u ∈ P then 1 else 0 with hg
  have h1 := h.sum_sq_neighbors g
  have h2 := h.sum_neighbors_sum g
  have h3 := h.quadratic_form_le w₀ hθ hθ' g
  have hS : ∑ u, g u = #P := by simp [hg]
  have hN : ∑ u, g u ^ 2 = #P := by simp [hg]
  rw [hS] at h1 h2 h3; rw [hN] at h1 h3
  set D : Finset W := {z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z}
  have hz : ∀ u, u ∉ D → ∑ w with H.Adj u w, g w = 0 := by
    intro u hu
    refine sum_eq_zero fun w hw => ?_
    simp only [D, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at hu hw
    simp only [hg]; rw [ite_eq_right]
    exact fun hwP => hu.2 w hwP hw.symm
  have h4 := sq_sum_le_card_mul_sum_sq (s := D) (f := fun u => ∑ w with H.Adj u w, g w)
  rw [sum_subset (subset_univ D) (fun u _ hu => hz u hu), h2] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_univ_sum_of_nonneg (fun u => sq_nonneg _)).trans ?_
  rw [h1]
  have hq' : (0 : ℝ) ≤ q - 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hq'
  have h6 : ((k : ℝ) ^ 2 - θ ^ 2) / Fintype.card W
      = 1 + (q - 2) * ((k - θ) / Fintype.card W) := by
    field_simp
    linear_combination -hθ - hcard
  rw [h6]
  nlinarith [h5, hθ]

/-! ### Counting lines that meet a set

Fix a set `P` of vertices. The lines are not named. An injective numbering of the vertices is
used instead, and `IsFirst P z u` says that `u` is the first point of `P` on the line `zu`. The
pairs `(z, u)` with both points in `P` form a star on each line, and these stars together make a
graph on `P` without triangles and four-cycles. -/

/-- The position of a vertex in a fixed numbering. -/
noncomputable def num (u : W) : ℕ := (Fintype.equivFin W u : ℕ)

omit [DecidableEq W] in
theorem num_injective : Function.Injective (num : W → ℕ) := fun _ _ h =>
  (Fintype.equivFin W).injective (Fin.ext h)

/-- No other point of `P` on the line through the adjacent vertices `z, u` comes before `u`. -/
def IsFirst (H : SimpleGraph W) (P : Finset W) (z u : W) : Prop :=
  ∀ x ∈ P, x ≠ u → (x = z ∨ (H.Adj x z ∧ H.Adj x u)) → num u < num x

/-- The star edge between two points of `P`, in either direction. -/
def Star (H : SimpleGraph W) (P : Finset W) (a b : W) : Prop :=
  a ∈ P ∧ b ∈ P ∧ H.Adj a b ∧ (IsFirst H P a b ∨ IsFirst H P b a)

omit [DecidableEq W] [DecidableRel H.Adj] in
theorem Star.symm {P : Finset W} {a b : W} (h : Star H P a b) : Star H P b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

omit [DecidableEq W] [DecidableRel H.Adj] in
/-- One end of a star edge comes before every other point of `P` on its line. -/
theorem Star.first {P : Finset W} {a b x : W} (h : Star H P a b) (hx : x ∈ P)
    (hxa : H.Adj x a) (hxb : H.Adj x b) : num a < num x ∨ num b < num x := by
  rcases h.2.2.2 with h1 | h1
  · exact Or.inr (h1 x hx hxb.ne (Or.inr ⟨hxa, hxb⟩))
  · exact Or.inl (h1 x hx hxa.ne (Or.inr ⟨hxb, hxa⟩))

omit [DecidableEq W] [DecidableRel H.Adj] in
theorem Star.no_triangle {P : Finset W} {a b c : W} (h1 : Star H P a b) (h2 : Star H P b c)
    (h3 : Star H P a c) : False := by
  have e1 := h1.first h2.2.1 h3.2.2.1.symm h2.2.2.1.symm
  have e2 := h2.first h1.1 h1.2.2.1 h3.2.2.1
  have e3 := h3.first h1.2.1 h1.2.2.1.symm h2.2.2.1
  omega

omit [DecidableEq W] in
theorem Star.no_square (h : Link H k q) {P : Finset W} {a b c d : W} (h1 : Star H P a b)
    (h2 : Star H P b c) (h3 : Star H P c d) (h4 : Star H P d a) (hac : a ≠ c) (hbd : b ≠ d) :
    False := by
  have ac := (h.eq_or_adj hbd h1.2.2.1 h4.2.2.1.symm h2.2.2.1.symm h3.2.2.1).resolve_left hac
  have bd := (h.eq_or_adj hac h1.2.2.1.symm h2.2.2.1 h4.2.2.1 h3.2.2.1.symm).resolve_left hbd
  have e1 := h1.first h2.2.1 ac.symm h2.2.2.1.symm
  have e2 := h1.first h4.1 h4.2.2.1 bd.symm
  have e3 := h3.first h1.1 ac h4.2.2.1.symm
  have e4 := h3.first h1.2.1 h2.2.2.1 bd
  omega

open Classical in
/-- The star graph has girth at least five, so few edges: if `F` pairs `(z, u)` in `P` have `u`
first on their line, then `4 F² ≤ c³`. -/
theorem star_edges_le (h : Link H k q) (P : Finset W) :
    4 * #{e ∈ P ×ˢ P | H.Adj e.1 e.2 ∧ IsFirst H P e.1 e.2} ^ 2 ≤ #P ^ 3 := by
  set F := #{e ∈ P ×ˢ P | H.Adj e.1 e.2 ∧ IsFirst H P e.1 e.2} with hF
  let deg : W → ℕ := fun a => #{b ∈ P | Star H P a b}
  have hsum : ∑ a ∈ P, deg a = 2 * F := by
    have h1 : ∑ a ∈ P, deg a = #{e ∈ P ×ˢ P | Star H P e.1 e.2} := by
      simp only [deg, card_filter, sum_product]
    have h2 : ({e ∈ P ×ˢ P | Star H P e.1 e.2} : Finset (W × W))
        = {e ∈ P ×ˢ P | H.Adj e.1 e.2 ∧ IsFirst H P e.1 e.2}
          ∪ ({e ∈ P ×ˢ P | H.Adj e.1 e.2 ∧ IsFirst H P e.1 e.2}).image Prod.swap := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_union, mem_image, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, -, -, hab, h1 | h1⟩
        · exact Or.inl ⟨⟨ha, hb⟩, hab, h1⟩
        · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, hab.symm, h1⟩, rfl, rfl⟩
      · rintro (⟨⟨ha, hb⟩, hab, h1⟩ | ⟨b, a, ⟨⟨hb, ha⟩, hab, h1⟩, rfl, rfl⟩)
        · exact ⟨⟨ha, hb⟩, ha, hb, hab, Or.inl h1⟩
        · exact ⟨⟨ha, hb⟩, ha, hb, hab.symm, Or.inr h1⟩
    rw [h1, h2, card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, two_mul]
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_filter, mem_product, mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at h1 h2
    obtain ⟨b', a', ⟨-, -, h3⟩, rfl, rfl⟩ := h2
    have e1 := h1.2.2 _ h1.1.1 h1.2.1.ne (Or.inl rfl)
    have e2 := h3 _ h1.1.2 h1.2.1.ne' (Or.inl rfl)
    omega
  have hsq : ∑ a ∈ P, deg a ^ 2 ≤ #P * #P := by
    have h1 : ∑ a ∈ P, deg a ^ 2 = ∑ u ∈ P, ∑ w ∈ P with Star H P u w, deg w := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, sq]
      congr 1
      exact congrArg card (filter_congr fun b _ => ⟨Star.symm, Star.symm⟩)
    rw [h1, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun e => if e.2 = u then e.1 else e.2) ?_ ?_
    · rintro ⟨w, u'⟩ he
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at he ⊢
      split_ifs
      · exact he.1.1
      · exact he.2.1
    · rintro ⟨w, a⟩ h1 ⟨w', a'⟩ h2 he
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at h1 h2 he
      obtain ⟨⟨-, h1⟩, -, h1'⟩ := h1
      obtain ⟨⟨-, h2⟩, -, h2'⟩ := h2
      split_ifs at he with c1 c2 c2
      · subst c1 c2 he; rfl
      · subst he; exact (Star.no_triangle h2 h2' h1).elim
      · subst he; exact (Star.no_triangle h1 h1' h2).elim
      · subst he
        by_cases hw : w = w'
        · subst hw; rfl
        · exact (Star.no_square h h1 h1' h2'.symm h2.symm (Ne.symm c1) hw).elim
  have hcs := sq_sum_le_card_mul_sum_sq (s := P) (f := deg)
  rw [hsum] at hcs
  calc 4 * F ^ 2 = (2 * F) ^ 2 := by ring
    _ ≤ #P * ∑ a ∈ P, deg a ^ 2 := hcs
    _ ≤ #P * (#P * #P) := Nat.mul_le_mul_left _ hsq
    _ = #P ^ 3 := by ring

open Classical in
/-- The line bound for the closed neighbourhood of a set `P`. The number `F` counts the edges of
the star graph on `P`. -/
theorem expansion_lines (h : Link H k q) (P : Finset W) :
    ∃ F : ℕ, 4 * F ^ 2 ≤ #P ^ 3 ∧
      2 * (k * #P) + 3 * #P
        ≤ 2 * #{z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z} + 2 * (q * F) + #P ^ 2 := by
  refine ⟨_, h.star_edges_le P, ?_⟩
  set Fs : Finset (W × W) := {e ∈ P ×ˢ P | H.Adj e.1 e.2 ∧ IsFirst H P e.1 e.2} with hFs
  -- all pairs (z, u) with u in P and z adjacent to u
  have htot : #{e ∈ (univ : Finset W) ×ˢ P | H.Adj e.1 e.2} = k * #P := by
    rw [card_filter, sum_product_right]
    simp_rw [← card_filter]
    rw [sum_congr rfl (g := fun _ => k), sum_const, smul_eq_mul, mul_comm]
    intro u _
    rw [← h.reg u]; congr 1; ext z; simp [H.adj_comm]
  -- those in which `u` is not first
  have hnon : #{e ∈ (univ : Finset W) ×ˢ P | H.Adj e.1 e.2 ∧ ¬ IsFirst H P e.1 e.2}
      ≤ q * #Fs := by
    have hex : ∀ e : W × W, ∃ w, e.2 ∈ P → H.Adj e.1 e.2 → ¬ IsFirst H P e.1 e.2 →
        (e.2, w) ∈ Fs ∧ (e.1 = w ∨ H.Adj e.1 w) := by
      rintro ⟨z, u⟩
      by_cases hc : u ∈ P ∧ H.Adj z u ∧ ¬ IsFirst H P z u
      swap
      · exact ⟨z, fun a b c => absurd ⟨a, b, c⟩ hc⟩
      obtain ⟨hu, hzu, hnf⟩ := hc
      obtain ⟨w, hw, hmin⟩ := exists_min_image
        ({x ∈ P | x = u ∨ x = z ∨ (H.Adj x z ∧ H.Adj x u)} : Finset W) num ⟨u, by simp [hu]⟩
      simp only [mem_filter] at hw hmin
      have hwu : w ≠ u := by
        rintro rfl
        refine hnf fun x hx hxw hx' => ?_
        exact lt_of_le_of_ne (hmin x ⟨hx, Or.inr hx'⟩) fun hh => hxw (num_injective hh).symm
      have hw' := hw.2.resolve_left hwu
      have huw : H.Adj u w := by
        rcases hw' with rfl | hw'
        · exact hzu.symm
        · exact hw'.2.symm
      refine ⟨w, fun _ _ _ => ⟨?_, ?_⟩⟩
      · simp only [hFs, mem_filter, mem_product]
        refine ⟨⟨hu, hw.1⟩, huw, fun x hx hxw hx' => ?_⟩
        refine lt_of_le_of_ne (hmin x ⟨hx, ?_⟩) fun hh => hxw (num_injective hh).symm
        rcases hx' with rfl | ⟨hxu, hxw'⟩
        · exact Or.inl rfl
        · refine Or.inr ?_
          rcases hw' with rfl | hw'
          · exact Or.inr ⟨hxw', hxu⟩
          · rcases h.eq_or_adj huw.ne hxu hxw' hzu hw'.1.symm with h3 | h3
            · exact Or.inl h3
            · exact Or.inr ⟨h3, hxu⟩
      · rcases hw' with rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr hw'.1.symm
    choose f hf using hex
    refine card_le_mul_card_image_of_maps_to (f := fun e => (e.2, f e)) ?_ q ?_
    · intro e he
      simp only [mem_filter, mem_product, mem_univ, true_and] at he ⊢
      exact (hf e he.1 he.2.1 he.2.2).1
    · rintro ⟨u, w⟩ huw
      have huw' : H.Adj u w := by
        simp only [hFs, mem_filter] at huw; exact huw.2.1
      rw [← h.card_clique huw']
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro e he
        simp only [coe_filter, mem_filter, mem_product, mem_univ, true_and, Set.mem_ofPred_eq,
          Prod.mk.injEq] at he ⊢
        obtain ⟨⟨a, b, c⟩, rfl, rfl⟩ := he
        exact ⟨b.symm, (hf e a b c).2.imp_right fun h => h.symm⟩
      · intro e he e' he' hh
        simp only [coe_filter, mem_filter, mem_product, mem_univ, true_and, Set.mem_ofPred_eq,
          Prod.mk.injEq] at he he'
        exact Prod.ext hh (he.2.1.trans he'.2.1.symm)
  -- the pairs left over, with `z` outside `P` and `u` first
  let l : W → Finset W := fun z => {u ∈ P | H.Adj z u ∧ IsFirst H P z u}
  have hl : k * #P ≤ (∑ z with z ∉ P, #(l z)) + #Fs + q * #Fs := by
    have h1 : ∑ z with z ∉ P, #(l z)
        = #{e ∈ (univ : Finset W) ×ˢ P | e.1 ∉ P ∧ H.Adj e.1 e.2 ∧ IsFirst H P e.1 e.2} := by
      rw [card_filter, sum_product, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ P <;> simp [hz, l]
    rw [h1, ← htot]
    refine le_trans ?_ (Nat.add_le_add_left hnon _)
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    intro e he
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_union, hFs] at he ⊢
    tauto
  -- first points on different lines through `z` are not adjacent
  have hlnon : ∀ z, ∀ u ∈ l z, ∀ u' ∈ l z, u ≠ u' → ¬ H.Adj u u' := by
    intro z u hu u' hu' hne hadj
    simp only [l, mem_filter] at hu hu'
    have e1 := hu.2.2 u' hu'.1 hne.symm (Or.inr ⟨hu'.2.1.symm, hadj.symm⟩)
    have e2 := hu'.2.2 u hu.1 hne (Or.inr ⟨hu.2.1.symm, hadj⟩)
    omega
  have hpairs : (∑ z with z ∉ P, #(l z).offDiag) + 2 * #Fs + #P ≤ #P ^ 2 := by
    have h1 : ∑ z with z ∉ P, #(l z).offDiag
        ≤ #{e ∈ P ×ˢ P | e.1 ≠ e.2 ∧ ¬ H.Adj e.1 e.2} := by
      rw [← card_sigma]
      refine card_le_card_of_injOn Sigma.snd ?_ ?_
      · rintro ⟨z, u, u'⟩ he
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, mem_filter,
          mem_product] at he ⊢
        have h2 := he.2
        exact ⟨⟨(mem_filter.1 h2.1).1, (mem_filter.1 h2.2.1).1⟩, h2.2.2,
          hlnon z u h2.1 u' h2.2.1 h2.2.2⟩
      · rintro ⟨z, u, u'⟩ he ⟨z', w, w'⟩ he' hh
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag] at he he' hh
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
        have h2 := he.2; have h3 := he'.2
        have h4 := h.nonadj u u' h2.2.2 (hlnon z u h2.1 u' h2.2.1 h2.2.2)
        have : z = z' := card_le_one.1 h4.le z
          (by simp [(mem_filter.1 h2.1).2.1.symm, (mem_filter.1 h2.2.1).2.1.symm]) z'
          (by simp [(mem_filter.1 h3.1).2.1.symm, (mem_filter.1 h3.2.1).2.1.symm])
        subst this; rfl
    have h2 : 2 * #Fs ≤ #{e ∈ P ×ˢ P | H.Adj e.1 e.2} := by
      have : Fs ∪ Fs.image Prod.swap ⊆ ({e ∈ P ×ˢ P | H.Adj e.1 e.2} : Finset (W × W)) := by
        rintro ⟨a, b⟩ he
        simp only [hFs, mem_union, mem_filter, mem_product, mem_image, Prod.exists,
          Prod.swap_prod_mk, Prod.mk.injEq] at he ⊢
        rcases he with he | ⟨b, a, he, rfl, rfl⟩
        · exact ⟨he.1, he.2.1⟩
        · exact ⟨he.1.symm, he.2.1.symm⟩
      refine le_trans ?_ (card_le_card this)
      rw [card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, two_mul]
      rw [disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [hFs, mem_filter, mem_product, mem_image, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq] at h1 h2
      obtain ⟨b', a', ⟨-, -, h3⟩, rfl, rfl⟩ := h2
      have e1 := h1.2.2 _ h1.1.1 h1.2.1.ne (Or.inl rfl)
      have e2 := h3 _ h1.1.2 h1.2.1.ne' (Or.inl rfl)
      omega
    have h3 : #{e ∈ P ×ˢ P | e.1 ≠ e.2 ∧ ¬ H.Adj e.1 e.2} + #{e ∈ P ×ˢ P | H.Adj e.1 e.2}
        + #{e ∈ P ×ˢ P | e.1 = e.2} = #P ^ 2 := by
      rw [sq, ← card_product, card_filter, card_filter, card_filter, card_eq_sum_ones,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      by_cases h1 : e.1 = e.2
      · simp [h1]
      · by_cases h2 : H.Adj e.1 e.2 <;> simp [h1, h2]
    have h4 : #{e ∈ P ×ˢ P | e.1 = e.2} = #P := by
      rw [← Finset.diag_card P]; congr 1
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_diag]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ h.1⟩, h.2⟩⟩
    omega
  -- a point on `t` lines costs at most `t (t - 1) / 2` repetitions
  have hpt : 2 * ∑ z with z ∉ P, #(l z)
      ≤ 2 * #{z | z ∉ P ∧ ∃ u ∈ P, H.Adj u z} + ∑ z with z ∉ P, #(l z).offDiag := by
    have h1 : #{z | z ∉ P ∧ ∃ u ∈ P, H.Adj u z}
        = ∑ z with z ∉ P, if ∃ u ∈ P, H.Adj u z then 1 else 0 := by
      rw [← card_filter, filter_filter]
    rw [h1, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [offDiag_card]
    by_cases h0 : #(l z) = 0
    · simp [h0]
    obtain ⟨u, hu⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    simp only [l, mem_filter] at hu
    rw [ite_eq_left ⟨u, hu.1, hu.2.1.symm⟩]
    generalize #(l z) = t
    rcases t with _ | _ | _ | t
    · simp
    · simp
    · simp
    · have : 2 * (t + 1 + 1 + 1) + (t + 1 + 1 + 1) ≤ (t + 1 + 1 + 1) * (t + 1 + 1 + 1) := by
        nlinarith
      omega
  have hD : #{z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z}
      = #P + #{z | z ∉ P ∧ ∃ u ∈ P, H.Adj u z} := by
    rw [← card_union_of_disjoint]
    · congr 1; ext z
      simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    · rw [disjoint_left]; intro z hz hz'
      simp only [mem_filter, mem_univ, true_and] at hz'
      exact hz'.1 hz
  rw [hD]
  omega

/-! ### The expansion lemma -/

/-- The positive nonprincipal eigenvalue satisfies `θ² ≤ (21/8) k`. -/
theorem theta_sq_le {k q : ℕ} (hk : q * (q + 1) ≤ k) {θ : ℝ} (h0 : 0 < θ)
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) : θ ^ 2 ≤ 21 / 8 * k := by
  have hk' : (q : ℝ) * (q + 1) ≤ k := by exact_mod_cast hk
  set r := Real.sqrt k with hr
  have hr2 : r ^ 2 = k := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hqr : (q : ℝ) ≤ r := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  rw [← hr2]
  by_contra! hc
  have h1 : 1.6202 * r ≤ θ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hqr h0.le]

/-- The numerical half of the expansion lemma for `c ≤ (9/16) k`, from the line bound. -/
theorem expansion_scalar_small {K c D F Q : ℝ} (hK : 0 < K) (hc0 : 0 < c)
    (hQK : Q ^ 2 ≤ K) (hF0 : 0 ≤ F) (hF' : 4 * F ^ 2 ≤ c ^ 3)
    (hline' : 2 * (K * c) + 3 * c ≤ 2 * D + 2 * (Q * F) + c ^ 2) (hsmall : c ≤ 9 / 16 * K) :
    31 / 32 * K * c * K ≤ D * (K + 4 * c) := by
  set r := Real.sqrt K
  have hr2 : r ^ 2 = K := Real.sq_sqrt hK.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hK
  set a := Real.sqrt c
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc0.le
  have ha0 : 0 < a := Real.sqrt_pos.2 hc0
  have hqr : Q ≤ r := Real.le_sqrt_of_sq_le hQK
  have hFa : 2 * F ≤ a ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * F) ^ 2 = 4 * F ^ 2 := by ring
      _ ≤ c ^ 3 := hF'
      _ = (a ^ 3) ^ 2 := by rw [← ha2]; ring
  have h2 : 2 * (Q * F) ≤ r * a ^ 3 := by
    calc 2 * (Q * F) = Q * (2 * F) := by ring
      _ ≤ r * a ^ 3 := mul_le_mul hqr hFa (by positivity) hr0.le
  obtain ⟨u, hu⟩ : ∃ u, a = u * r := ⟨a / r, by field_simp⟩
  have hu0 : 0 < u := by
    by_contra! hc; nlinarith
  have hu1 : u ≤ 3 / 4 := by
    by_contra! hc
    have : (3 / 4 * r) ^ 2 < (u * r) ^ 2 := by
      refine pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
    rw [← hu, ha2] at this; nlinarith
  have h3 : r ^ 4 * u ^ 2 * (1 - (u + u ^ 2) / 2) ≤ D := by
    have e1 : c = u ^ 2 * r ^ 2 := by rw [← ha2, hu]; ring
    have e2 : r * a ^ 3 = u ^ 3 * r ^ 4 := by rw [hu]; ring
    rw [e2] at h2
    rw [← hr2, e1] at hline'
    have : 0 ≤ u ^ 2 * r ^ 2 := by positivity
    nlinarith
  have h4 : 31 / 32 ≤ (1 + 4 * u ^ 2) * (1 - (u + u ^ 2) / 2) := by
    rcases le_total u (1 / 2) with hh | hh
    · nlinarith [sq_nonneg (u - 1 / 8),
        mul_nonneg (sq_nonneg u) (by nlinarith : (0 : ℝ) ≤ 3 / 2 - 2 * u - 2 * u ^ 2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hu1),
        mul_nonneg hu0.le (mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hu1)),
        mul_nonneg (sq_nonneg u) (mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hu1))]
  have e1 : c = u ^ 2 * r ^ 2 := by rw [← ha2, hu]; ring
  rw [← hr2, e1]
  calc 31 / 32 * r ^ 2 * (u ^ 2 * r ^ 2) * r ^ 2 = r ^ 6 * u ^ 2 * (31 / 32) := by ring
    _ ≤ r ^ 6 * u ^ 2 * ((1 + 4 * u ^ 2) * (1 - (u + u ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (r ^ 4 * u ^ 2 * (1 - (u + u ^ 2) / 2)) * (r ^ 2 * (1 + 4 * u ^ 2)) := by ring
    _ ≤ D * (r ^ 2 * (1 + 4 * u ^ 2)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = D * (r ^ 2 + 4 * (u ^ 2 * r ^ 2)) := by ring

/-- **Expansion lemma.** A set of `c` vertices whose closed neighbourhood has `D` vertices
satisfies `(31/32) k c ≤ D (1 + 4 c / k)`. -/
theorem expansion (h : Link H k q) (hq : 2 ≤ q) (hk : q * (q + 1) ≤ k) {θ : ℝ} (h0 : 0 < θ)
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) (P : Finset W) :
    31 / 32 * (k : ℝ) * #P
      ≤ #{z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z} * (1 + 4 * #P / k) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (q : ℝ) * (q + 1) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hc0 : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 ⟨w₀, hw₀⟩
  have hcard := h.card_eq w₀
  have hθ2 := theta_sq_le hk h0 hθ
  have hspec := h.expansion_spectral w₀ hq hθ (by nlinarith) P
  obtain ⟨F, hF, hline⟩ := h.expansion_lines P
  have hline' : 2 * ((k : ℝ) * #P) + 3 * #P
      ≤ 2 * #{z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z} + 2 * (q * F) + (#P : ℝ) ^ 2 := by
    exact_mod_cast hline
  have hF' : 4 * (F : ℝ) ^ 2 ≤ (#P : ℝ) ^ 3 := by exact_mod_cast hF
  have hD0 : (0 : ℝ) ≤ #{z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z} := by positivity
  set D : ℝ := (#{z | z ∈ P ∨ ∃ u ∈ P, H.Adj u z} : ℝ)
  set c : ℝ := (#P : ℝ)
  set n : ℝ := (Fintype.card W : ℝ)
  set K : ℝ := (k : ℝ)
  have hgoal : 31 / 32 * K * c * K ≤ D * (K + 4 * c) → 31 / 32 * K * c ≤ D * (1 + 4 * c / K) := by
    intro hh
    have : D * (1 + 4 * c / K) = D * (K + 4 * c) / K := by field_simp
    rw [this, le_div_iff₀ hk0]; exact hh
  apply hgoal
  rcases le_total c (9 / 16 * K) with hsmall | hlarge
  · exact expansion_scalar_small hk0 hc0 (by nlinarith) (Nat.cast_nonneg F) hF' hline'
      hsmall
  · -- the spectral bound
    have hq6 : 6 * ((q : ℝ) - 1) ≤ K := by
      have : (0 : ℝ) ≤ (q - 2) * (q - 3) := by
        rcases Nat.lt_or_ge q 3 with h3 | h3
        · have : q = 2 := by omega
          subst this; norm_num
        · have : (3 : ℝ) ≤ q := by exact_mod_cast h3
          exact mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hn : 5 / 6 * K ^ 2 ≤ n := by rw [hcard]; nlinarith
    have hn0 : 0 < n := by nlinarith
    have h1 : (K ^ 2 - θ ^ 2) / n ≤ 6 / 5 := by
      rw [div_le_iff₀ hn0]; nlinarith [sq_nonneg θ]
    have h2 : (K * c) ^ 2 ≤ D * (21 / 8 * K * c + 6 / 5 * c ^ 2) := by
      refine hspec.trans (mul_le_mul_of_nonneg_left ?_ hD0)
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg c)
      have := mul_le_mul_of_nonneg_right hθ2 hc0.le
      linarith
    have h3 : K ^ 2 * c ≤ D * (21 / 8 * K + 6 / 5 * c) := by
      refine le_of_mul_le_mul_right ?_ hc0
      calc K ^ 2 * c * c = (K * c) ^ 2 := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    have h4 : D * (31 / 32 * (21 / 8 * K + 6 / 5 * c)) ≤ D * (K + 4 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) hD0
    calc 31 / 32 * K * c * K = 31 / 32 * (K ^ 2 * c) := by ring
      _ ≤ 31 / 32 * (D * (21 / 8 * K + 6 / 5 * c)) := by linarith
      _ = D * (31 / 32 * (21 / 8 * K + 6 / 5 * c)) := by ring
      _ ≤ _ := h4

end Link

end WeetmanLocalFinite

-- ==== from WeetmanLocalFinite/Growth.lean ====
/-!
# The growth of spheres

`LocalLinks G v k q` says, inside `G` itself, that all links have `v` vertices, degree `k`, `q - 1`
common neighbours for adjacent vertices and one for distinct nonadjacent vertices. A root `o` is
fixed, and the level of a vertex `x` is `G.dist o x`.

For an outward edge `xy` the lower common neighbours are those at the distance of `x`. They split
into cliques, `cls o x y w`. The states of level `i` are the triples `(x, y, B)` with `xy` an
outward edge from level `i` and `B` a largest class. The defect of `xy` is the number of lower
common neighbours outside a largest class. `card_states_succ_le` is the recurrence for the number
of states with a given defect, and `summable_sphere` the resulting bound on the spheres.
-/

open Finset

noncomputable section

open scoped Classical

namespace WeetmanLocalFinite

variable {V : Type*} {G : SimpleGraph V}

/-- Local parameters, written with neighbourhoods in `G`. -/
structure LocalLinks (G : SimpleGraph V) [G.LocallyFinite] (v k q : ℕ) : Prop where
  deg : ∀ x, #(G.neighborFinset x) = v
  edge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k
  tri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    #(G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z) + 1 = q
  ex : ∀ x a b, G.Adj x a → G.Adj x b → a ≠ b → ¬ G.Adj a b →
    ∃ w, G.Adj x w ∧ G.Adj a w ∧ G.Adj b w
  un : ∀ x a b u w, G.Adj x a → G.Adj x b → G.Adj x u → G.Adj x w → u ≠ w →
    G.Adj a u → G.Adj a w → G.Adj b u → G.Adj b w → a = b ∨ G.Adj a b

/-! ### Distances from the root -/

theorem dist_le_succ (hc : G.Connected) (o : V) {a b : V} (h : G.Adj a b) :
    G.dist o b ≤ G.dist o a + 1 := by
  have := hc.dist_triangle (u := o) (v := a) (w := b)
  rwa [SimpleGraph.dist_eq_one_iff_adj.2 h] at this

theorem exists_pred (hc : G.Connected) (o : V) {x : V} (hx : 1 ≤ G.dist o x) :
    ∃ p, G.Adj p x ∧ G.dist o p + 1 = G.dist o x := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x o
  cases w with
  | nil => simp at hx
  | cons h t =>
    rename_i p
    refine ⟨p, h.symm, ?_⟩
    have h1 := SimpleGraph.dist_le t
    have h2 := dist_le_succ hc o h.symm
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hw
    rw [SimpleGraph.dist_comm] at h1
    omega

/-- Balls in a connected locally finite graph are finite. (The same statement is
`finite_setOf_dist_le` in the percolation files taken from Lean Pool; the proof here is
separate.) -/
theorem finite_ball [G.LocallyFinite] (hc : G.Connected) (o : V) (n : ℕ) :
    {x | G.dist o x ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton o).subset fun x hx => ?_
    exact (hc.dist_eq_zero_iff.1 (Nat.le_zero.1 hx)).symm
  | succ n ih =>
    refine (ih.union (ih.biUnion fun u _ => (G.neighborSet u).toFinite)).subset fun x hx => ?_
    by_cases h : G.dist o x ≤ n
    · exact Or.inl h
    · obtain ⟨p, hp, hd⟩ := exists_pred hc o (by omega : 1 ≤ G.dist o x)
      refine Or.inr (Set.mem_biUnion (?_ : G.dist o p ≤ n) hp)
      have : G.dist o x ≤ n + 1 := hx
      omega

section

variable [G.LocallyFinite]

/-- The sphere of radius `i` about `o`. -/
def sphere (hc : G.Connected) (o : V) (i : ℕ) : Finset V :=
  ((finite_ball hc o i).subset (fun _ hx => le_of_eq hx : {x | G.dist o x = i} ⊆ _)).toFinset

theorem mem_sphere (hc : G.Connected) {o x : V} {i : ℕ} : x ∈ sphere hc o i ↔ G.dist o x = i := by
  simp [sphere]

/-- The lower common neighbours of `x, y`: those at the distance of `x` from `o`. -/
def lower (o x y : V) : Finset V :=
  {w ∈ G.neighborFinset x ∩ G.neighborFinset y | G.dist o w = G.dist o x}

theorem mem_lower {o x y w : V} :
    w ∈ lower (G := G) o x y ↔ G.Adj x w ∧ G.Adj y w ∧ G.dist o w = G.dist o x := by
  simp [lower, and_assoc]

/-- Equal or adjacent. -/
def Near (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

omit [G.LocallyFinite] in
theorem Near.symm {a b : V} (h : Near G a b) : Near G b a :=
  h.imp Eq.symm SimpleGraph.Adj.symm

/-- The lower part of the clique of `w` among the common neighbours of `x, y`. -/
def cls (o x y w : V) : Finset V := {a ∈ lower (G := G) o x y | Near G a w}

theorem mem_cls {o x y w a : V} :
    a ∈ cls (G := G) o x y w ↔ a ∈ lower (G := G) o x y ∧ Near G a w := by
  simp [cls]

/-- The size of a largest class. -/
def top (o x y : V) : ℕ := (lower (G := G) o x y).sup fun w => #(cls (G := G) o x y w)

/-- The number of lower common neighbours outside a largest class. -/
def defect (o x y : V) : ℕ := #(lower (G := G) o x y) - top (G := G) o x y

variable {v k q : ℕ}

theorem LocalLinks.near_trans (h : LocalLinks G v k q) {x y a b c : V} (hxy : G.Adj x y)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxb : G.Adj x b) (hyb : G.Adj y b)
    (hxc : G.Adj x c) (hyc : G.Adj y c) (h1 : Near G a b) (h2 : Near G b c) : Near G a c := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  exact h.un x a c y b hxa hxc hxy hxb hyb.ne hya.symm h1 hyc.symm h2.symm

theorem LocalLinks.cls_eq (h : LocalLinks G v k q) {o x y w w' : V} (hxy : G.Adj x y)
    (hw : G.Adj x w) (hw2 : G.Adj y w) (hw' : G.Adj x w') (hw2' : G.Adj y w')
    (hn : Near G w w') : cls (G := G) o x y w = cls (G := G) o x y w' := by
  ext a
  simp only [mem_cls, and_congr_right_iff]
  intro ha
  rw [mem_lower] at ha
  exact ⟨fun h1 => h.near_trans hxy ha.1 ha.2.1 hw hw2 hw' hw2' h1 hn,
    fun h1 => h.near_trans hxy ha.1 ha.2.1 hw' hw2' hw hw2 h1 hn.symm⟩

theorem LocalLinks.card_cls_le_top (h : LocalLinks G v k q) {o x y w : V} (hxy : G.Adj x y)
    (hw : G.Adj x w) (hw2 : G.Adj y w) : #(cls (G := G) o x y w) ≤ top (G := G) o x y := by
  rcases (cls (G := G) o x y w).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0]; simp
  · obtain ⟨ha1, ha2⟩ := mem_cls.1 ha
    have ha3 := mem_lower.1 ha1
    rw [← h.cls_eq hxy ha3.1 ha3.2.1 hw hw2 ha2]
    exact le_sup (f := fun w => #(cls (G := G) o x y w)) ha1

theorem top_le (o x y : V) : top (G := G) o x y ≤ #(lower (G := G) o x y) :=
  Finset.sup_le fun _ _ => card_le_card (filter_subset _ _)

/-- An outward edge that does not start at the root has a lower common neighbour. -/
theorem LocalLinks.lower_nonempty (h : LocalLinks G v k q) (hc : G.Connected) {o x y : V}
    (hx : 1 ≤ G.dist o x) (hxy : G.Adj x y) (hy : G.dist o y = G.dist o x + 1) :
    (lower (G := G) o x y).Nonempty := by
  obtain ⟨p, hp, hd⟩ := exists_pred hc o hx
  have hne : p ≠ y := by rintro rfl; omega
  have hna : ¬ G.Adj p y := fun hh => by have := dist_le_succ hc o hh; omega
  obtain ⟨w, h1, h2, h3⟩ := h.ex x p y hp.symm hxy hne hna
  have e1 := dist_le_succ hc o h2
  have e2 := dist_le_succ hc o h3.symm
  exact ⟨w, mem_lower.2 ⟨h1, h3, by omega⟩⟩

/-! ### The matching along a geodesic step -/

/-- The matching lemma, restricted to lower points. For `p → x → y` with common neighbour `w` of
`p, y` in the link of `x`, the lower points of `px` off the class of `w` go injectively to lower
points of `xy` off the class of `w`. -/
theorem LocalLinks.matching (h : LocalLinks G v k q) (hc : G.Connected) {o p x y w : V}
    (hpx : G.Adj p x) (hxy : G.Adj x y) (hp : G.dist o p + 1 = G.dist o x)
    (hy : G.dist o y = G.dist o x + 1) (hxw : G.Adj x w) (hpw : G.Adj p w) (hyw : G.Adj y w) :
    ∃ f : V → V, Set.InjOn f (lower (G := G) o p x \ cls (G := G) o p x w) ∧
      ∀ a ∈ lower (G := G) o p x \ cls (G := G) o p x w,
        f a ∈ lower (G := G) o x y ∧ G.Adj a (f a) ∧ ¬ Near G (f a) w := by
  have hw : G.dist o w = G.dist o x := by
    have e1 := dist_le_succ hc o hpw
    have e2 := dist_le_succ hc o hyw.symm
    omega
  have hex : ∀ a, ∃ b, a ∈ lower (G := G) o p x \ cls (G := G) o p x w →
      b ∈ lower (G := G) o x y ∧ G.Adj a b ∧ ¬ Near G b w := by
    intro a
    by_cases ha : a ∈ lower (G := G) o p x \ cls (G := G) o p x w
    swap
    · exact ⟨a, fun hh => absurd hh ha⟩
    rw [mem_sdiff, mem_cls, not_and] at ha
    have ha' := mem_lower.1 ha.1
    have hn := ha.2 ha.1
    have hay : a ≠ y := by rintro rfl; omega
    have hay' : ¬ G.Adj a y := fun hh => by have := dist_le_succ hc o hh; omega
    obtain ⟨b, h1, h2, h3⟩ := h.ex x a y ha'.2.1 hxy hay hay'
    have e1 := dist_le_succ hc o h2
    have e2 := dist_le_succ hc o h3.symm
    refine ⟨b, fun _ => ⟨mem_lower.2 ⟨h1, h3, by omega⟩, h2, ?_⟩⟩
    rintro (rfl | hbw)
    · exact hn (Or.inr h2)
    · -- `a, w` have the two common neighbours `p` and `b`
      have hpb : p ≠ b := by rintro rfl; omega
      exact hn (h.un x a w p b ha'.2.1 hxw hpx.symm h1 hpb ha'.1.symm h2 hpw.symm hbw.symm)
  choose f hf using hex
  refine ⟨f, ?_, hf⟩
  intro a ha b hb hab
  rw [← coe_sdiff, mem_coe] at ha hb
  by_contra hne
  obtain ⟨f1, f2, f3⟩ := hf a ha
  obtain ⟨g1, g2, g3⟩ := hf b hb
  have ha' := mem_lower.1 (mem_sdiff.1 ha).1
  have hb' := mem_lower.1 (mem_sdiff.1 hb).1
  have f1' := mem_lower.1 f1
  rcases h.un x p (f a) a b hpx.symm f1'.1 ha'.2.1 hb'.2.1 hne ha'.1 hb'.1 f2.symm
    (hab ▸ g2.symm) with h1 | h1
  · have := f1'.2.2; rw [← h1] at this; omega
  · -- `f a` would be the common neighbour `w` of `p, y`
    have hfw : f a ≠ w := fun hh => f3 (Or.inl hh)
    rcases h.un x p y (f a) w hpx.symm hxy f1'.1 hxw hfw h1 hpw f1'.2.1 hyw with h2 | h2
    · subst h2; omega
    · have := dist_le_succ hc o h2; omega

/-- Inequality (2) with the classes of the witness. -/
theorem LocalLinks.off_class_le (h : LocalLinks G v k q) (hc : G.Connected) {o p x y w : V}
    (hpx : G.Adj p x) (hxy : G.Adj x y) (hp : G.dist o p + 1 = G.dist o x)
    (hy : G.dist o y = G.dist o x + 1) (hxw : G.Adj x w) (hpw : G.Adj p w) (hyw : G.Adj y w) :
    #(lower (G := G) o p x) - #(cls (G := G) o p x w)
      ≤ #(lower (G := G) o x y) - #(cls (G := G) o x y w) := by
  obtain ⟨f, hinj, hf⟩ := h.matching hc hpx hxy hp hy hxw hpw hyw
  have hs : ∀ a b, cls (G := G) o a b w ⊆ lower (G := G) o a b := fun _ _ => filter_subset _ _
  rw [← card_sdiff_of_subset (hs _ _), ← card_sdiff_of_subset (hs _ _)]
  refine card_le_card_of_injOn f (fun a ha => ?_) (by simpa using hinj)
  have := hf a (by simpa using ha)
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_cls]
  exact ⟨this.1, fun hh => this.2.2 hh.2⟩

/-- If every edge into `x` has defect at least that of `xy`, some predecessor of `x` has its
witness in the given largest class `B`. -/
theorem LocalLinks.exists_witness (h : LocalLinks G v k q) (hc : G.Connected) {o x y : V}
    {B : Finset V} (hx : 1 ≤ G.dist o x) (hxy : G.Adj x y) (hy : G.dist o y = G.dist o x + 1)
    (hB : B ⊆ lower (G := G) o x y) (hBt : #B = top (G := G) o x y)
    (hdef : ∀ p, G.Adj p x → G.dist o p + 1 = G.dist o x →
      defect (G := G) o x y ≤ defect (G := G) o p x) :
    ∃ p w, G.Adj p x ∧ G.dist o p + 1 = G.dist o x ∧ G.Adj x w ∧ G.Adj p w ∧ G.Adj y w ∧
      w ∈ B := by
  by_contra! hcon
  obtain ⟨p, hpx, hp⟩ := exists_pred hc o hx
  have hne : p ≠ y := by rintro rfl; omega
  have hna : ¬ G.Adj p y := fun hh => by have := dist_le_succ hc o hh; omega
  obtain ⟨w, hxw, hpw, hyw⟩ := h.ex x p y hpx.symm hxy hne hna
  have hwB := hcon p w hpx hp hxw hpw hyw
  have hw : G.dist o w = G.dist o x := by
    have e1 := dist_le_succ hc o hpw
    have e2 := dist_le_succ hc o hyw.symm
    omega
  obtain ⟨f, hinj, hf⟩ := h.matching hc hpx hxy hp hy hxw hpw hyw
  have hsub : insert w ((lower (G := G) o p x \ cls (G := G) o p x w).image f)
      ⊆ lower (G := G) o x y \ B := by
    intro b hb
    rcases mem_insert.1 hb with rfl | hb
    · exact mem_sdiff.2 ⟨mem_lower.2 ⟨hxw, hyw, hw⟩, hwB⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      obtain ⟨f1, f2, -⟩ := hf a ha
      have f1' := mem_lower.1 f1
      have ha' := mem_lower.1 (mem_sdiff.1 ha).1
      exact mem_sdiff.2 ⟨f1, hcon a (f a) ha'.2.1.symm (by omega) f1'.1 f2 f1'.2.1⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem, card_image_of_injOn (by simpa using hinj), card_sdiff_of_subset hB,
    card_sdiff_of_subset (fun _ ha => (mem_cls.1 ha).1)] at h1
  · have h2 := hdef p hpx hp
    have h3 := h.card_cls_le_top (o := o) hpx hpw hxw
    have h4 := top_le (G := G) o p x
    simp only [defect] at h2
    omega
  · intro hh
    obtain ⟨a, ha, he⟩ := mem_image.1 hh
    exact (hf a ha).2.2 (Or.inl he)

/-! ### States -/

/-- The states of level `i`: triples `(x, y, B)` where `xy` is an edge from level `i` to level
`i + 1` and `B` is a largest class of lower common neighbours. -/
def states (hc : G.Connected) (o : V) (i : ℕ) : Finset (V × V × Finset V) :=
  (sphere hc o i).biUnion fun x => (G.neighborFinset x).biUnion fun y =>
    ((lower (G := G) o x y).filter fun w => G.dist o y = i + 1 ∧
      #(cls (G := G) o x y w) = top (G := G) o x y).image fun w => (x, y, cls (G := G) o x y w)

theorem mem_states (hc : G.Connected) {o x y : V} {B : Finset V} {i : ℕ} :
    (x, y, B) ∈ states hc o i ↔ G.dist o x = i ∧ G.Adj x y ∧ G.dist o y = i + 1 ∧
      #B = top (G := G) o x y ∧ ∃ w ∈ lower (G := G) o x y, B = cls (G := G) o x y w := by
  simp only [states, mem_biUnion, mem_sphere, SimpleGraph.mem_neighborFinset, mem_image, mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x, h1, y, h2, w, ⟨h3, h4, h5⟩, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h4, h5, w, h3, rfl⟩
  · rintro ⟨h1, h2, h3, h4, w, h5, rfl⟩
    exact ⟨x, h1, y, h2, w, ⟨h5, h3, h4⟩, rfl, rfl, rfl⟩

/-- Every outward edge that does not start at the root carries a state. -/
theorem LocalLinks.exists_state (h : LocalLinks G v k q) (hc : G.Connected) {o x y : V}
    (hx : 1 ≤ G.dist o x) (hxy : G.Adj x y) (hy : G.dist o y = G.dist o x + 1) :
    ∃ B, (x, y, B) ∈ states hc o (G.dist o x) := by
  obtain ⟨w, hw, hw'⟩ := exists_mem_eq_sup _ (h.lower_nonempty hc hx hxy hy)
    (fun w => #(cls (G := G) o x y w))
  exact ⟨cls (G := G) o x y w, (mem_states hc).2 ⟨rfl, hxy, hy, hw'.symm, w, hw, rfl⟩⟩

/-- The states of level `i` and defect `d`. -/
def statesAt (hc : G.Connected) (o : V) (i d : ℕ) : Finset (V × V × Finset V) :=
  {e ∈ states hc o i | defect (G := G) o e.1 e.2.1 = d}

/-- The transitions between states: the same witness `w` defines both classes. -/
def Step (G : SimpleGraph V) [G.LocallyFinite] (o : V) (e e' : V × V × Finset V) : Prop :=
  e'.1 = e.2.1 ∧ ∃ w, G.Adj e.2.1 w ∧ G.Adj e.1 w ∧ G.Adj e'.2.1 w ∧
    e.2.2 = cls (G := G) o e.1 e.2.1 w ∧ e'.2.2 = cls (G := G) o e'.1 e'.2.1 w

/-- A state all of whose predecessor edges have defect at least its own receives total weight at
least one, where a state with class `I` sends weight `1 / (|I| + 1)` along each transition. -/
theorem LocalLinks.one_le_incoming (h : LocalLinks G v k q) (hc : G.Connected) {o : V} {i d : ℕ}
    (hi : 1 ≤ i) {e : V × V × Finset V} (he : e ∈ statesAt hc o (i + 1) d)
    (hdef : ∀ p, G.Adj p e.1 → G.dist o p = i → d ≤ defect (G := G) o p e.1) :
    (1 : ℝ) ≤ ∑ e' ∈ statesAt hc o i d with Step G o e' e, 1 / ((#e'.2.2 : ℝ) + 1) := by
  obtain ⟨x, y, B⟩ := e
  simp only [statesAt, mem_filter, mem_states] at he hdef
  obtain ⟨⟨hx, hxy, hy, hBt, w₀, hw₀, hB₀⟩, hd⟩ := he
  have hBl : B ⊆ lower (G := G) o x y := by rw [hB₀]; exact filter_subset _ _
  obtain ⟨p, w, hpx, hp, hxw, hpw, hyw, hwB⟩ := h.exists_witness hc (by omega) hxy (by omega) hBl
    hBt (fun p h1 h2 => by rw [hd]; exact hdef p h1 (by omega))
  have hBw : B = cls (G := G) o x y w := by
    rw [hB₀] at hwB ⊢
    have h1 := mem_lower.1 hw₀
    exact (h.cls_eq hxy hxw hyw h1.1 h1.2.1 (mem_cls.1 hwB).2).symm
  have hw : G.dist o w = G.dist o x := (mem_lower.1 (hBl hwB)).2.2
  -- every predecessor with witness `w` gives a state of defect `d`
  have key : ∀ p', G.Adj p' x → G.dist o p' + 1 = G.dist o x → G.Adj p' w →
      #(cls (G := G) o p' x w) = top (G := G) o p' x ∧ defect (G := G) o p' x = d ∧
        (p', x, cls (G := G) o p' x w) ∈ states hc o i := by
    intro p' h1 h2 h3
    have e1 := h.off_class_le hc h1 hxy h2 (by omega) hxw h3 hyw
    rw [← hBw] at e1
    have e2 := h.card_cls_le_top (o := o) h1 h3 hxw
    have e3 := top_le (G := G) o p' x
    have e4 := hdef p' h1 (by omega)
    have e5 : #(lower (G := G) o x y) - #B = d := by rw [hBt]; exact hd
    have e6 : #(cls (G := G) o p' x w) = top (G := G) o p' x := by
      simp only [defect] at e4; omega
    refine ⟨e6, by simp only [defect] at e4 ⊢; omega, ?_⟩
    obtain ⟨b, hb⟩ := h.lower_nonempty hc (by omega : 1 ≤ G.dist o p') h1 (by omega)
    have h5 : 0 < top (G := G) o p' x := by
      refine lt_of_lt_of_le ?_ (le_sup (f := fun w => #(cls (G := G) o p' x w)) hb)
      exact card_pos.2 ⟨b, mem_cls.2 ⟨hb, Or.inl rfl⟩⟩
    rw [← e6] at h5
    obtain ⟨a, ha⟩ := card_pos.1 h5
    have ha1 := mem_lower.1 (mem_cls.1 ha).1
    exact (mem_states hc).2 ⟨by omega, h1, by omega, e6, a, (mem_cls.1 ha).1,
      (h.cls_eq h1 ha1.1 ha1.2.1 h3 hxw (mem_cls.1 ha).2).symm⟩
  set I := cls (G := G) o p x w with hI
  have hIp : p ∉ I := fun hh => (mem_lower.1 (mem_cls.1 hh).1).1.ne rfl
  have hpred : ∀ p' ∈ insert p I,
      G.Adj p' x ∧ G.dist o p' + 1 = G.dist o x ∧ G.Adj p' w ∧ Near G p' p := by
    intro p' hp'
    rcases mem_insert.1 hp' with rfl | hp'
    · exact ⟨hpx, hp, hpw, Or.inl rfl⟩
    · have h1 := mem_cls.1 hp'
      have h2 := mem_lower.1 h1.1
      refine ⟨h2.2.1.symm, by omega, h1.2.resolve_left ?_, Or.inr h2.1.symm⟩
      rintro rfl; omega
  have hsize : ∀ p' ∈ insert p I, #(cls (G := G) o p' x w) = #I := by
    intro p' hp'
    have h1 : insert p' (cls (G := G) o p' x w) = insert p I := by
      obtain ⟨g1, g2, g3, g4⟩ := hpred p' hp'
      ext a
      constructor
      · intro ha
        rcases mem_insert.1 ha with rfl | ha
        · exact hp'
        obtain ⟨a1, a2⟩ := mem_cls.1 ha
        have a3 := mem_lower.1 a1
        have a4 : G.Adj a w := a2.resolve_left (by rintro rfl; omega)
        rcases h.near_trans hxw a3.2.1 a4.symm g1.symm g3.symm hpx.symm hpw.symm
          (Or.inr a3.1.symm) g4 with rfl | h5
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_cls.2 ⟨mem_lower.2 ⟨h5.symm, a3.2.1, by omega⟩, a2⟩)
      · intro ha
        obtain ⟨a1, a2, a3, a4⟩ := hpred a ha
        rcases h.near_trans hxw a1.symm a3.symm hpx.symm hpw.symm g1.symm g3.symm a4 g4.symm
          with rfl | h5
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_cls.2 ⟨mem_lower.2 ⟨h5.symm, a1.symm, by omega⟩, Or.inr a3⟩)
    have h2 : p' ∉ cls (G := G) o p' x w := fun hh => (mem_lower.1 (mem_cls.1 hh).1).1.ne rfl
    have h3 := congrArg card h1
    rw [card_insert_of_notMem h2, card_insert_of_notMem hIp] at h3
    omega
  have hinj : Set.InjOn (fun p' => (p', x, cls (G := G) o p' x w))
      (insert p I : Finset V) := fun a _ b _ hh => (Prod.mk.inj hh).1
  have hsub : (insert p I).image (fun p' => (p', x, cls (G := G) o p' x w))
      ⊆ {e' ∈ statesAt hc o i d | Step G o e' (x, y, B)} := by
    intro e' he'
    obtain ⟨p', hp', rfl⟩ := mem_image.1 he'
    obtain ⟨g1, g2, g3, -⟩ := hpred p' hp'
    obtain ⟨k1, k2, k3⟩ := key p' g1 g2 g3
    exact mem_filter.2 ⟨mem_filter.2 ⟨k3, k2⟩, rfl, w, hxw, g3, hyw, rfl, hBw⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  rw [sum_image hinj, sum_congr rfl (g := fun _ => 1 / ((#I : ℝ) + 1)), sum_const,
    card_insert_of_notMem hIp, nsmul_eq_mul]
  · push_cast
    rw [mul_one_div_cancel (by positivity)]
  · intro p' hp'
    simp only [hsize p' hp']

/-- A state with class `I` has at most `(q - |I|) (k - q)` outgoing transitions. -/
theorem LocalLinks.outgoing_le (h : LocalLinks G v k q) (hc : G.Connected) {o : V} {i d : ℕ}
    {e : V × V × Finset V} (he : e ∈ statesAt hc o i d) :
    (#{e' ∈ statesAt hc o (i + 1) d | Step G o e e'} : ℝ) ≤ (q - #e.2.2) * (k - q) := by
  obtain ⟨p, x, I⟩ := e
  simp only [statesAt, mem_filter, mem_states] at he
  obtain ⟨⟨hp, hpx, hx, hIt, a₀, ha₀, hI₀⟩, hd⟩ := he
  set W : Finset V := {w ∈ G.neighborFinset p ∩ G.neighborFinset x |
    G.dist o w = i + 1 ∧ I = cls (G := G) o p x w} with hW
  let Y : V → Finset V := fun w =>
    {y ∈ G.neighborFinset x ∩ G.neighborFinset w | ¬ Near G y p}
  have hIsub : ∀ a ∈ I, G.Adj p a ∧ G.Adj x a ∧ G.dist o a = i ∧ Near G a a₀ := by
    intro a ha
    rw [hI₀] at ha
    have h1 := mem_cls.1 ha
    have h2 := mem_lower.1 h1.1
    exact ⟨h2.1, h2.2.1, by omega, h1.2⟩
  have hclique : ∀ x y w, G.Adj x y → G.Adj x w → G.Adj y w →
      #({z ∈ G.neighborFinset x ∩ G.neighborFinset y | Near G z w}) = q := by
    intro x y w h1 h2 h3
    rw [← h.tri x y w h1 h2 h3, ← card_insert_of_notMem (a := w) (by simp)]
    congr 1; ext z
    simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset, mem_insert]
    constructor
    · rintro ⟨h4, h5 | h5⟩
      · exact Or.inl h5
      · exact Or.inr ⟨h4, h5.symm⟩
    · rintro (rfl | ⟨h4, h5⟩)
      · exact ⟨⟨h2, h3⟩, Or.inl rfl⟩
      · exact ⟨h4, Or.inr h5.symm⟩
  have hWI : #W + #I ≤ q := by
    have ha := mem_lower.1 ha₀
    rw [← hclique p x a₀ hpx ha.1 ha.2.1, ← card_union_of_disjoint]
    · refine card_le_card fun z hz => ?_
      simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      rcases mem_union.1 hz with hz | hz
      · simp only [hW, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset] at hz
        refine ⟨hz.1, ?_⟩
        have : a₀ ∈ I := by rw [hI₀]; exact mem_cls.2 ⟨ha₀, Or.inl rfl⟩
        rw [hz.2.2] at this
        exact (mem_cls.1 this).2.symm
      · have := hIsub z hz
        exact ⟨⟨this.1, this.2.1⟩, this.2.2.2⟩
    · rw [disjoint_left]; intro z hz hz'
      have h1 := (hIsub z hz').2.2.1
      simp only [hW, mem_filter] at hz
      omega
  have hY : ∀ w ∈ W, (#(Y w) : ℝ) = k - q := by
    intro w hw
    simp only [hW, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset] at hw
    have h1 := card_filter_add_card_filter_not (s := G.neighborFinset x ∩ G.neighborFinset w)
      (fun y => Near G y p)
    rw [hclique x w p hw.1.2 hpx.symm hw.1.1.symm, h.edge x w hw.1.2] at h1
    rw [← h1]; push_cast; simp only [Y]; ring
  have hsub : {e' ∈ statesAt hc o (i + 1) d | Step G o (p, x, I) e'}
      ⊆ (W.sigma Y).image fun e => (x, e.2, cls (G := G) o x e.2 e.1) := by
    rintro ⟨x', y, B⟩ he'
    simp only [statesAt, mem_filter, mem_states] at he'
    obtain ⟨⟨⟨h1, h2, h3, -⟩, -⟩, hxx, w, w1, w2, w3, w4, w5⟩ := he'
    dsimp only at hxx w1 w2 w3 w4 w5
    subst hxx w5
    refine mem_image.2 ⟨⟨w, y⟩, mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
    · simp only [hW, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      have e1 := dist_le_succ hc o w2
      have e2 := dist_le_succ hc o w3.symm
      exact ⟨⟨w2, w1⟩, by omega, w4⟩
    · simp only [Y, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      refine ⟨⟨h2, w3.symm⟩, ?_⟩
      rintro (rfl | hyp)
      · omega
      · have := dist_le_succ hc o hyp.symm; omega
  have h1 : (#{e' ∈ statesAt hc o (i + 1) d | Step G o (p, x, I) e'} : ℝ)
      ≤ #W * (k - q) := by
    calc (#{e' ∈ statesAt hc o (i + 1) d | Step G o (p, x, I) e'} : ℝ)
        ≤ #(W.sigma Y) := by exact_mod_cast (card_le_card hsub).trans card_image_le
      _ = _ := by
        rw [card_sigma]; push_cast
        rw [sum_congr rfl hY, sum_const, nsmul_eq_mul]
  rcases W.eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · have hq : (#I : ℝ) ≤ q := by exact_mod_cast (by omega : #I ≤ q)
    have hqk : (q : ℝ) ≤ k := by
      have ha := mem_lower.1 ha₀
      rw [← hclique p x a₀ hpx ha.1 ha.2.1, ← h.edge p x hpx]
      exact_mod_cast card_le_card (filter_subset _ _)
    rw [h0] at h1
    simp only [card_empty, Nat.cast_zero, zero_mul] at h1
    exact h1.trans (mul_nonneg (by simpa using hq) (by linarith))
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by rw [← hY w hw]; positivity))
    have : (#W : ℝ) + #I ≤ q := by exact_mod_cast hWI
    simp only; linarith

/-- **The growth recurrence (3).** -/
theorem LocalLinks.card_states_succ_le (h : LocalLinks G v k q) (hc : G.Connected) (o : V)
    {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    (#(statesAt hc o (i + 1) d) : ℝ) ≤ ((q - 1) * (k - q) / 2) * #(statesAt hc o i d)
      + v * v * ∑ j ∈ range d, (#(statesAt hc o i j) : ℝ) := by
  let good : V × V × Finset V → Prop := fun e =>
    ∀ p, G.Adj p e.1 → G.dist o p = i → d ≤ defect (G := G) o p e.1
  rw [← card_filter_add_card_filter_not (s := statesAt hc o (i + 1) d) good]
  push_cast
  refine add_le_add ?_ ?_
  · calc (#{e ∈ statesAt hc o (i + 1) d | good e} : ℝ)
        = ∑ e ∈ statesAt hc o (i + 1) d with good e, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ statesAt hc o (i + 1) d with good e,
            ∑ e' ∈ statesAt hc o i d with Step G o e' e, 1 / ((#e'.2.2 : ℝ) + 1) :=
          sum_le_sum fun e he =>
            h.one_le_incoming hc hi (mem_filter.1 he).1 (mem_filter.1 he).2
      _ ≤ ∑ e ∈ statesAt hc o (i + 1) d,
            ∑ e' ∈ statesAt hc o i d with Step G o e' e, 1 / ((#e'.2.2 : ℝ) + 1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => sum_nonneg fun _ _ => by positivity
      _ = ∑ e' ∈ statesAt hc o i d,
            #{e ∈ statesAt hc o (i + 1) d | Step G o e' e} * (1 / ((#e'.2.2 : ℝ) + 1)) := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun e' _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ e' ∈ statesAt hc o i d, ((q - 1) * (k - q) / 2 : ℝ) := by
          refine sum_le_sum fun e he => ?_
          have h1 := h.outgoing_le hc he
          obtain ⟨p, x, I⟩ := e
          simp only [statesAt, mem_filter, mem_states] at he h1 ⊢
          obtain ⟨⟨hp, hpx, hx, hIt, a₀, ha₀, hI₀⟩, hd⟩ := he
          have hI : (1 : ℝ) ≤ #I := by
            have : 0 < #I := card_pos.2 ⟨a₀, by rw [hI₀]; exact mem_cls.2 ⟨ha₀, Or.inl rfl⟩⟩
            exact_mod_cast this
          have ha := mem_lower.1 ha₀
          have hq : (1 : ℝ) ≤ q := by
            rw [← h.tri p x a₀ hpx ha.1 ha.2.1]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤
              (#(G.neighborFinset p ∩ G.neighborFinset x ∩ G.neighborFinset a₀) : ℕ))]
          have hqk : (0 : ℝ) ≤ k - q := by
            rw [← h.tri p x a₀ hpx ha.1 ha.2.1, ← h.edge p x hpx, sub_nonneg]
            have : a₀ ∉ G.neighborFinset p ∩ G.neighborFinset x ∩ G.neighborFinset a₀ := by simp
            rw [← card_insert_of_notMem this]
            exact_mod_cast card_le_card (insert_subset (by simp [ha.1, ha.2.1]) inter_subset_left)
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          refine h1.trans ?_
          have h3 : (q - #I : ℝ) ≤ (q - 1) / 2 * (#I + 1) := by nlinarith
          calc (q - #I : ℝ) * (k - q) ≤ (q - 1) / 2 * (#I + 1) * (k - q) :=
                mul_le_mul_of_nonneg_right h3 hqk
            _ = _ := by ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  · have hsum : ∑ j ∈ range d, #(statesAt hc o i j)
        = #{e ∈ states hc o i | defect (G := G) o e.1 e.2.1 < d} := by
      rw [card_eq_sum_card_fiberwise (f := fun e => defect (G := G) o e.1 e.2.1) (t := range d)]
      · refine sum_congr rfl fun j hj => ?_
        rw [filter_filter]; congr 1; ext e
        simp only [statesAt, mem_filter, and_congr_right_iff]
        intro _
        exact ⟨fun hh => ⟨hh ▸ mem_range.1 hj, hh⟩, fun hh => hh.2⟩
      · intro e he; simpa using (mem_filter.1 he).2
    have hN : #{e ∈ statesAt hc o (i + 1) d | ¬ good e}
        ≤ v * v * #{e ∈ states hc o i | defect (G := G) o e.1 e.2.1 < d} := by
      have hex : ∀ e : V × V × Finset V, ∃ s : V × V × Finset V,
          e ∈ statesAt hc o (i + 1) d → ¬ good e →
            s ∈ states hc o i ∧ defect (G := G) o s.1 s.2.1 < d ∧ s.2.1 = e.1 := by
        intro e
        by_cases hh : e ∈ statesAt hc o (i + 1) d ∧ ¬ good e
        swap
        · exact ⟨e, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
        obtain ⟨h1, h2⟩ := hh
        obtain ⟨x, y, B⟩ := e
        simp only [good, not_forall, not_le, statesAt, mem_filter, mem_states] at h1 h2
        obtain ⟨p, hpx, hp, hlt⟩ := h2
        obtain ⟨I, hI⟩ := h.exists_state hc (by omega : 1 ≤ G.dist o p) hpx (by omega)
        rw [hp] at hI
        exact ⟨(p, x, I), fun _ _ => ⟨hI, hlt, rfl⟩⟩
      choose f hf using hex
      refine card_le_mul_card_image_of_maps_to (f := f) ?_ _ ?_
      · intro e he
        have he' := mem_filter.1 he
        have := hf e he'.1 he'.2
        exact mem_filter.2 ⟨this.1, this.2.1⟩
      · rintro ⟨p, x, I⟩ -
        have hsub : {e ∈ {e ∈ statesAt hc o (i + 1) d | ¬ good e} | f e = (p, x, I)}
            ⊆ (G.neighborFinset x ×ˢ G.neighborFinset x).image
              fun e => (x, e.1, cls (G := G) o x e.1 e.2) := by
          rintro ⟨x', y, B⟩ he
          simp only [mem_filter] at he
          have h1 := hf _ he.1.1 he.1.2
          rw [he.2] at h1
          simp only at h1
          obtain ⟨-, -, rfl⟩ := h1
          simp only [statesAt, mem_filter, mem_states] at he
          obtain ⟨⟨⟨⟨-, h2, -, -, w, hw, rfl⟩, -⟩, -⟩, -⟩ := he
          refine mem_image.2 ⟨(y, w), ?_, rfl⟩
          simp [h2, (mem_lower.1 hw).1]
        refine (card_le_card hsub).trans (card_image_le.trans ?_)
        rw [card_product, h.deg]
    rw [← Nat.cast_sum, hsum]
    exact_mod_cast hN

/-- Each vertex of level `i + 1` is the head of a state of level `i`, and defects are at most
`k`. -/
theorem LocalLinks.card_sphere_le (h : LocalLinks G v k q) (hc : G.Connected) (o : V)
    {i : ℕ} (hi : 1 ≤ i) :
    #(sphere hc o (i + 1)) ≤ ∑ d ∈ range (k + 1), #(statesAt hc o i d) := by
  have h1 : ∑ d ∈ range (k + 1), #(statesAt hc o i d) = #(states hc o i) := by
    rw [card_eq_sum_card_fiberwise (f := fun e => defect (G := G) o e.1 e.2.1)
      (t := range (k + 1))]
    · rfl
    · rintro ⟨x, y, B⟩ he
      have he' := (mem_states hc).1 he
      simp only [coe_range, Set.mem_Iio, defect]
      have : #(lower (G := G) o x y) ≤ k := by
        rw [← h.edge x y he'.2.1]; exact card_le_card (filter_subset _ _)
      omega
  rw [h1]
  refine card_le_card_of_surjOn (fun e => e.2.1) ?_
  intro y hy
  have hy' := (mem_sphere hc).1 hy
  obtain ⟨x, hxy, hx⟩ := exists_pred hc o (by omega : 1 ≤ G.dist o y)
  have hx' : G.dist o x = i := by omega
  obtain ⟨B, hB⟩ := h.exists_state hc (by omega : 1 ≤ G.dist o x) hxy (by omega)
  rw [hx'] at hB
  exact ⟨(x, y, B), hB, rfl⟩

/-! ### Consequences -/

omit [G.LocallyFinite] in
/-- A nonnegative sequence with `a (i + 1) ≤ L a i + b i` is summable with weights `z ^ i` if
`b` is and `L z < 1`. -/
theorem summable_of_recurrence {a b : ℕ → ℝ} {L z : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hz : 0 ≤ z) (hLz : L * z < 1) (h : ∀ i, a (i + 1) ≤ L * a i + b i)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Summable fun i => b i * z ^ i) :
    Summable fun i => a i * z ^ i := by
  set T := ∑' i, b i * z ^ i
  refine summable_of_sum_range_le (c := (a 0 + z * T) / (1 - L * z))
    (fun i => mul_nonneg (ha i) (pow_nonneg hz i)) fun n => ?_
  rw [le_div_iff₀ (by linarith)]
  have h1 : ∑ i ∈ range n, a i * z ^ i ≤ ∑ i ∈ range (n + 1), a i * z ^ i :=
    sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ)
      fun i _ _ => mul_nonneg (ha i) (pow_nonneg hz i)
  have h2 : ∑ i ∈ range (n + 1), a i * z ^ i
      ≤ z * (L * ∑ i ∈ range n, a i * z ^ i + ∑ i ∈ range n, b i * z ^ i) + a 0 := by
    rw [sum_range_succ', pow_zero, mul_one, mul_sum, ← sum_add_distrib, mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
    calc a (i + 1) * z ^ (i + 1) ≤ (L * a i + b i) * z ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (h i) (by positivity)
      _ = _ := by ring
  have h3 : ∑ i ∈ range n, b i * z ^ i ≤ T :=
    hb.sum_le_tsum _ fun i _ => mul_nonneg (hb0 i) (pow_nonneg hz i)
  have h4 := mul_le_mul_of_nonneg_left h3 hz
  linarith

/-- **The growth bound (4).** The spheres are summable with weights `z ^ i` whenever
`z (q - 1) (k - q) / 2 < 1`. -/
theorem LocalLinks.summable_sphere (h : LocalLinks G v k q) (hc : G.Connected) (o : V) {z : ℝ}
    (hz : 0 ≤ z)
    (hLz : ((q - 1) * (k - q) / 2 : ℝ) * z < 1) :
    Summable fun i => (#(sphere hc o i) : ℝ) * z ^ i := by
  have h1 : ∀ d, Summable fun i => (#(statesAt hc o (i + 1) d) : ℝ) * z ^ i := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      refine summable_of_recurrence (fun _ => Nat.cast_nonneg _) hz hLz
        (fun i => h.card_states_succ_le hc o (by omega) d) (fun i => by positivity) ?_
      simp_rw [mul_assoc, sum_mul]
      exact ((summable_sum fun j hj => ih j (mem_range.1 hj)).mul_left _).mul_left _
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((summable_sum fun d (_ : d ∈ range (k + 1)) => h1 d).mul_left (z ^ 2))
  have h2 : (#(sphere hc o (i + 2)) : ℝ)
      ≤ ∑ d ∈ range (k + 1), (#(statesAt hc o (i + 1) d) : ℝ) := by
    exact_mod_cast h.card_sphere_le hc o (by omega : 1 ≤ i + 1)
  calc (#(sphere hc o (i + 2)) : ℝ) * z ^ (i + 2)
      ≤ (∑ d ∈ range (k + 1), (#(statesAt hc o (i + 1) d) : ℝ)) * z ^ (i + 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← sum_mul]; ring

/-- When links have no triangles (`q = 1`), the recurrence has no diagonal term and the graph is
finite. -/
theorem LocalLinks.finite_of_q_eq_one (h : LocalLinks G v k 1) (hc : G.Connected) : Finite V := by
  obtain ⟨o⟩ := hc.nonempty
  have h1 : ∀ d i, d + 2 ≤ i → #(statesAt hc o i d) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h2 := h.card_states_succ_le hc o (by omega : 1 ≤ j) d
      rw [sum_eq_zero (fun a ha => by
        rw [ih a (mem_range.1 ha) j (by have := mem_range.1 ha; omega), Nat.cast_zero])] at h2
      simp only [Nat.cast_one, sub_self, zero_mul, zero_div, mul_zero, add_zero] at h2
      exact_mod_cast le_antisymm h2 (Nat.cast_nonneg _)
  have h2 : ∀ x, G.dist o x ≤ k + 2 := by
    intro x
    by_contra! hx
    obtain ⟨i, hi⟩ : ∃ i, G.dist o x = i + 1 := ⟨G.dist o x - 1, by omega⟩
    have h3 := h.card_sphere_le hc o (by omega : 1 ≤ i)
    rw [sum_eq_zero fun d hd => h1 d i (by have := mem_range.1 hd; omega)] at h3
    have : x ∈ sphere hc o (i + 1) := (mem_sphere hc).2 hi
    rw [card_eq_zero.1 (Nat.le_zero.1 h3)] at this
    simp at this
  exact Set.finite_univ_iff.1 ((finite_ball hc o (k + 2)).subset fun x _ => h2 x)

end

end WeetmanLocalFinite

-- ==== from WeetmanLocalFinite/Operator.lean ====
/-!
# The adjacency operator of an infinite graph with a local spectral bound

Let `G` be an infinite connected graph of degree `v` in which adjacent vertices have `k` common
neighbours. Suppose the adjacency form of every link is at most
`θ ‖g‖² + (k - θ) / v * (∑ g)²`. Then the adjacency operator on `ℓ²(V)` has norm at most
`ρ = v θ / (k - θ)`. The statement used later is `sum_sq_adj_le`, which speaks of
square-summable functions only.

The spectral argument is replaced by two elementary facts about symmetric operators on a real
Hilbert space, `gap_of_sq_ge` and `norm_sq_le_of_form_le`.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace WeetmanLocalFinite

/-! ### Two facts about symmetric operators -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let `K` be a positive symmetric operator with trivial kernel and `K² ≥ δ K`. Then `K ≥ δ`. -/
theorem gap_of_sq_ge [CompleteSpace H] (K : H →L[ℝ] H) (hsymm : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪K x, x⟫_ℝ) (hker : ∀ x, K x = 0 → x = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsq : ∀ x, δ * ⟪K x, x⟫_ℝ ≤ ‖K x‖ ^ 2) (x : H) : δ * ‖x‖ ^ 2 ≤ ⟪K x, x⟫_ℝ := by
  have hdense : Dense (Set.range K) := by
    have h1 : (LinearMap.range K.toLinearMap).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro y hy
      refine hker y (ext_inner_left ℝ fun z => ?_)
      rw [← hsymm, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).1 hy (K z) ⟨z, rfl⟩
    have := Submodule.dense_iff_topologicalClosure_eq_top.2 h1
    exact this
  have hclosed : IsClosed {x : H | δ * ‖x‖ ^ 2 ≤ ⟪K x, x⟫_ℝ} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hclosed.closure_subset_iff.2 ?_ (hdense x)
  rintro _ ⟨z, rfl⟩
  have h1 := hpos (K z - δ • z)
  have h2 : ⟪K (K z - δ • z), K z - δ • z⟫_ℝ
      = ⟪K (K z), K z⟫_ℝ - 2 * δ * ‖K z‖ ^ 2 + δ ^ 2 * ⟪K z, z⟫_ℝ := by
    have h3 : ⟪K (K z), z⟫_ℝ = ‖K z‖ ^ 2 := by rw [hsymm, real_inner_self_eq_norm_sq]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, h3, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; ring
  rw [h2] at h1
  have h4 := mul_le_mul_of_nonneg_left (hsq z) hδ
  change δ * ‖K z‖ ^ 2 ≤ ⟪K (K z), K z⟫_ℝ
  nlinarith

/-- A symmetric operator whose form lies between `-ρ` and `ρ` has norm at most `ρ`. -/
theorem norm_sq_le_of_form_le (A : H →L[ℝ] H) (hsymm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hle : ∀ x, ⟪A x, x⟫_ℝ ≤ ρ * ‖x‖ ^ 2) (hge : ∀ x, -(ρ * ‖x‖ ^ 2) ≤ ⟪A x, x⟫_ℝ)
    (x : H) : ‖A x‖ ^ 2 ≤ ρ ^ 2 * ‖x‖ ^ 2 := by
  have h1 := hge (ρ • x - A x)
  have h2 := hle (ρ • x + A x)
  have h3 : ⟪A (A x), x⟫_ℝ = ‖A x‖ ^ 2 := by rw [hsymm, real_inner_self_eq_norm_sq]
  have e0 : ⟪x, A x⟫_ℝ = ⟪A x, x⟫_ℝ := (hsymm x x).symm
  rw [← real_inner_self_eq_norm_sq, map_sub, map_smul] at h1
  rw [← real_inner_self_eq_norm_sq, map_add, map_smul] at h2
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, h3, e0, real_inner_self_eq_norm_sq] at h1 h2
  have h5 : 0 ≤ 2 * ρ * (ρ ^ 2 * ‖x‖ ^ 2 - ‖A x‖ ^ 2) := by nlinarith
  have := nonneg_of_mul_nonneg_right h5 (by positivity)
  linarith

end Hilbert

/-! ### Sums over directed edges -/

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Summability over all pairs `(x, y)` with `y` a neighbour of `x`. -/
def DartSummable (G : SimpleGraph V) [G.LocallyFinite] (F : V → V → ℝ) : Prop :=
  Summable fun p : (x : V) × G.neighborFinset x => F p.1 p.2

/-- Reversal of directed edges. -/
def dartSwap (G : SimpleGraph V) [G.LocallyFinite] :
    ((x : V) × G.neighborFinset x) ≃ ((x : V) × G.neighborFinset x) where
  toFun p := ⟨p.2, p.1, by
    have := p.2.2; rw [SimpleGraph.mem_neighborFinset] at this ⊢; exact this.symm⟩
  invFun p := ⟨p.2, p.1, by
    have := p.2.2; rw [SimpleGraph.mem_neighborFinset] at this ⊢; exact this.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem DartSummable.swap {F : V → V → ℝ} (h : DartSummable G F) :
    DartSummable G fun x y => F y x :=
  (dartSwap G).summable_iff.2 h

theorem DartSummable.tsum_eq {F : V → V → ℝ} (h : DartSummable G F) :
    ∑' p : (x : V) × G.neighborFinset x, F p.1 p.2 = ∑' x, ∑ y ∈ G.neighborFinset x, F x y := by
  rw [Summable.tsum_sigma' (fun _ => Summable.of_finite) h]
  refine tsum_congr fun x => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (G.neighborFinset x) fun y => F x y

theorem DartSummable.summable {F : V → V → ℝ} (h : DartSummable G F) :
    Summable fun x => ∑ y ∈ G.neighborFinset x, F x y := by
  refine (Summable.sigma h).congr fun x => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (G.neighborFinset x) fun y => F x y

/-- An edge sum may be taken from either end. -/
theorem DartSummable.tsum_swap {F : V → V → ℝ} (h : DartSummable G F) :
    ∑' x, ∑ y ∈ G.neighborFinset x, F x y = ∑' x, ∑ y ∈ G.neighborFinset x, F y x := by
  rw [← h.tsum_eq, ← h.swap.tsum_eq]
  exact ((dartSwap G).tsum_eq fun p => F p.1 p.2).symm

/-- In a graph of bounded degree, an edge function bounded by a summable function of the two ends
is summable. -/
theorem dartSummable_of_le {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {F : V → V → ℝ}
    {a b : V → ℝ} (ha : Summable a) (hb : Summable b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (h : ∀ x y, |F x y| ≤ a x + b y) : DartSummable G F := by
  have key : ∀ a : V → ℝ, Summable a → (∀ x, 0 ≤ a x) → DartSummable G fun x _ => a x := by
    intro a ha ha0
    refine (summable_sigma_of_nonneg fun p => ha0 p.1).2 ⟨fun _ => Summable.of_finite, ?_⟩
    refine (ha.mul_left (v : ℝ)).congr fun x => ?_
    rw [tsum_fintype]; simp [hdeg]
  refine Summable.of_norm_bounded ((key a ha ha0).add (key b hb hb0).swap) fun p => ?_
  exact h _ _

/-! ### The operator -/

theorem memlp_iff {f : V → ℝ} : Memℓp f 2 ↔ Summable fun x => f x ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- The sum over the neighbours. -/
def nbrSum (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, f y

theorem dartSummable_mul {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f g : V → ℝ}
    (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    DartSummable G fun x y => f x * g y := by
  refine dartSummable_of_le hdeg hf hg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun x y => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|f x| - |g y|), sq_abs (f x), sq_abs (g y)]

theorem nbrSum_sq_le {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (f : V → ℝ) (x : V) :
    nbrSum G f x ^ 2 ≤ v * ∑ y ∈ G.neighborFinset x, f y ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset x) (f := f)
  rwa [hdeg] at this

theorem dartSummable_snd {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f : V → ℝ}
    (hf : Summable fun x => f x ^ 2) : DartSummable G fun _ y => f y ^ 2 :=
  dartSummable_of_le hdeg (a := 0) summable_zero hf (fun _ => le_rfl) (fun _ => sq_nonneg _)
    fun x y => by simp

theorem summable_nbrSum_sq {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f : V → ℝ}
    (hf : Summable fun x => f x ^ 2) : Summable fun x => nbrSum G f x ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (nbrSum_sq_le hdeg f)
    ((dartSummable_snd hdeg hf).summable.mul_left _)

theorem tsum_nbrs_sq {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f : V → ℝ}
    (hf : Summable fun x => f x ^ 2) :
    ∑' x, ∑ y ∈ G.neighborFinset x, f y ^ 2 = v * ∑' x, f x ^ 2 := by
  rw [(dartSummable_snd hdeg hf).tsum_swap, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [sum_const, hdeg, nsmul_eq_mul]

theorem norm_sq_eq (f : lp (fun _ : V => ℝ) 2) : ‖f‖ ^ 2 = ∑' x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun x => by simp [sq]

theorem inner_eq (f g : lp (fun _ : V => ℝ) 2) : ⟪f, g⟫_ℝ = ∑' x, f x * g x := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun x => by simp [mul_comm]

theorem summable_sq (f : lp (fun _ : V => ℝ) 2) : Summable fun x => f x ^ 2 :=
  memlp_iff.1 (lp.memℓp f)

/-- The adjacency operator of a graph of degree `v` on `ℓ²(V)`. -/
def adjOp {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) :
    lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨nbrSum G f, memlp_iff.2 (summable_nbrSum_sq hdeg (summable_sq f))⟩
      map_add' := fun f g => by
        ext x; exact sum_add_distrib
      map_smul' := fun c f => by
        ext x; exact (mul_sum _ _ _).symm }
    v fun f => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, norm_sq_eq, norm_sq_eq]
      calc ∑' x, nbrSum G f x ^ 2
          ≤ ∑' x, v * ∑ y ∈ G.neighborFinset x, f y ^ 2 :=
            (summable_nbrSum_sq hdeg (summable_sq f)).tsum_le_tsum (nbrSum_sq_le hdeg f)
              ((dartSummable_snd hdeg (summable_sq f)).summable.mul_left _)
        _ = _ := by rw [tsum_mul_left, tsum_nbrs_sq hdeg (summable_sq f)]; ring

theorem adjOp_apply {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (f : lp (fun _ : V => ℝ) 2)
    (x : V) : adjOp hdeg f x = nbrSum G f x := rfl

theorem adjOp_symm {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (f g : lp (fun _ : V => ℝ) 2) : ⟪adjOp hdeg f, g⟫_ℝ = ⟪f, adjOp hdeg g⟫_ℝ := by
  rw [inner_eq, inner_eq]
  have h := (dartSummable_mul hdeg (summable_sq f) (summable_sq g)).tsum_swap
  calc ∑' x, adjOp hdeg f x * g x = ∑' x, ∑ y ∈ G.neighborFinset x, f y * g x :=
        tsum_congr fun x => by rw [adjOp_apply, nbrSum, sum_mul]
    _ = ∑' x, ∑ y ∈ G.neighborFinset x, f x * g y := h.symm
    _ = _ := tsum_congr fun x => by rw [adjOp_apply, nbrSum, mul_sum]

theorem adjOp_form {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (f : lp (fun _ : V => ℝ) 2) :
    ⟪adjOp hdeg f, f⟫_ℝ = ∑' x, ∑ y ∈ G.neighborFinset x, f x * f y := by
  rw [adjOp_symm, inner_eq]
  exact tsum_congr fun x => by rw [adjOp_apply, nbrSum, mul_sum]

/-- `⟨(v - A) f, f⟩` is half the sum of `(f x - f y)²` over directed edges. -/
theorem laplace_sum {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    {f : V → ℝ} (hf : Summable fun x => f x ^ 2) :
    DartSummable G (fun x y => (f x - f y) ^ 2) ∧
      ∑' x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2
        = 2 * (v * ∑' x, f x ^ 2 - ∑' x, ∑ y ∈ G.neighborFinset x, f x * f y) := by
  have h1 := dartSummable_snd hdeg hf
  have h2 := dartSummable_mul hdeg hf hf
  have h3 : DartSummable G (fun x y => f x ^ 2 + f y ^ 2 - 2 * (f x * f y)) :=
    (h1.swap.add h1).sub (h2.mul_left 2)
  have h4 : (fun x y => (f x - f y) ^ 2) = fun x y => f x ^ 2 + f y ^ 2 - 2 * (f x * f y) := by
    funext x y; ring
  have h5 : ∀ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2
      = (∑ y ∈ G.neighborFinset x, f x ^ 2 + ∑ y ∈ G.neighborFinset x, f y ^ 2)
        - 2 * ∑ y ∈ G.neighborFinset x, f x * f y := by
    intro x
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  refine ⟨by rw [h4]; exact h3, ?_⟩
  rw [tsum_congr h5, ((h1.swap.summable).add h1.summable).tsum_sub ((h2.summable).mul_left 2),
    (h1.swap.summable).tsum_add h1.summable, tsum_mul_left, ← h1.tsum_swap, tsum_nbrs_sq hdeg hf]
  ring

theorem two_mul_laplace_form {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (f : lp (fun _ : V => ℝ) 2) :
    DartSummable G (fun x y => (f x - f y) ^ 2) ∧
      ∑' x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2
        = 2 * (v * ‖f‖ ^ 2 - ⟪adjOp hdeg f, f⟫_ℝ) := by
  rw [adjOp_form, norm_sq_eq]
  exact laplace_sum hdeg (summable_sq f)

/-- On an infinite connected graph `v` is not an eigenvalue. -/
theorem eq_zero_of_eigen {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (hc : G.Connected)
    [Infinite V] (f : lp (fun _ : V => ℝ) 2) (hf : ⟪adjOp hdeg f, f⟫_ℝ = v * ‖f‖ ^ 2) : f = 0 := by
  obtain ⟨h1, h2⟩ := two_mul_laplace_form hdeg f
  rw [hf, sub_self, mul_zero] at h2
  have h3 : ∀ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 = 0 := by
    have := (h1.summable.hasSum_iff.2 h2)
    exact congrFun ((hasSum_zero_iff_of_nonneg
      (fun x => sum_nonneg fun _ _ => sq_nonneg _)).1 this)
  have h4 : ∀ x y, G.Adj x y → f x = f y := by
    intro x y hxy
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (h3 x) y (by simpa using hxy)
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  have h5 : ∀ x y, f x = f y := by
    intro x y
    obtain ⟨p⟩ := hc.preconnected x y
    induction p with
    | nil => rfl
    | cons h _ ih => exact (h4 _ _ h).trans ih
  obtain ⟨o⟩ := hc.nonempty
  have h6 : Summable fun _ : V => f o ^ 2 := (summable_sq f).congr fun x => by rw [h5 x o]
  have h7 : f o ^ 2 = 0 := (summable_const_iff _).1 h6
  ext x
  rw [h5 x o]
  simpa using h7

variable [DecidableEq V]

/-- The double count: each edge lies in `k` links. -/
theorem link_form_sum {v k : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (hedge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k)
    (f : lp (fun _ : V => ℝ) 2) :
    (Summable fun x => ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z) ∧
      ∑' x, ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z
        = k * ⟪adjOp hdeg f, f⟫_ℝ := by
  classical
  have hf := summable_sq f
  have hs : Summable fun y => (∑ z ∈ G.neighborFinset y, f z ^ 2) :=
    (dartSummable_snd hdeg hf).summable
  have h1 : DartSummable G
      fun x y => ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z := by
    refine dartSummable_of_le hdeg (a := 0)
      (b := fun y => (v : ℝ) * f y ^ 2 + ∑ z ∈ G.neighborFinset y, f z ^ 2) summable_zero
      ((hf.mul_left _).add hs) (fun _ => le_rfl)
      (fun y => add_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) fun x y => ?_
    calc |∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z|
        ≤ ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, |f y * f z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ G.neighborFinset y, |f y * f z| :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _
      _ ≤ ∑ z ∈ G.neighborFinset y, (f y ^ 2 + f z ^ 2) := sum_le_sum fun z _ => by
          rw [abs_mul]
          nlinarith [sq_nonneg (|f y| - |f z|), sq_abs (f y), sq_abs (f z)]
      _ = _ := by
          rw [sum_add_distrib, sum_const, hdeg, nsmul_eq_mul]; simp
  refine ⟨h1.summable, ?_⟩
  rw [h1.tsum_swap, adjOp_form, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [mul_sum]
  have h2 : ∀ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y ∩ G.neighborFinset x, f x * f z
      = ∑ z ∈ G.neighborFinset x, if G.Adj y z then f x * f z else 0 := by
    intro y _
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext z; simp [and_comm]
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← hedge x z (by simpa using hz)]
  congr 3
  ext y; simp [G.adj_comm]

/-- **The norm bound.** With the spectral bound for the links, the neighbour sums of a
square-summable function `f` satisfy `‖A f‖ ≤ ρ ‖f‖`, where `ρ = v θ / (k - θ)`. -/
theorem sum_sq_adj_le {v k : ℕ} {θ : ℝ} (hv : 0 < v)
    (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (hedge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k)
    (hc : G.Connected) [Infinite V] (h0 : 0 < θ) (hθ : 2 * θ < k)
    (hlink : ∀ x, ∀ g : V → ℝ, ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z
      ≤ θ * ∑ y ∈ G.neighborFinset x, g y ^ 2
        + (k - θ) / v * (∑ y ∈ G.neighborFinset x, g y) ^ 2)
    {f : V → ℝ} (hf : Summable fun x => f x ^ 2) :
    ∑' x, nbrSum G f x ^ 2 ≤ (v * (θ / (k - θ))) ^ 2 * ∑' x, f x ^ 2 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hkθ : 0 < k - θ := by linarith
  set ρ : ℝ := v * (θ / (k - θ)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρv : ρ ≤ v := by
    rw [hρ]
    have : θ / (k - θ) ≤ 1 := by rw [div_le_one hkθ]; linarith
    nlinarith
  set A := adjOp hdeg
  have hquad : ∀ f : lp (fun _ : V => ℝ) 2,
      k * ⟪A f, f⟫_ℝ ≤ θ * (v * ‖f‖ ^ 2) + (k - θ) / v * ‖A f‖ ^ 2 := by
    intro f
    obtain ⟨h1, h2⟩ := link_form_sum hdeg hedge f
    have hf := summable_sq f
    have h3 := (dartSummable_snd hdeg hf).summable
    have h4 := summable_nbrSum_sq hdeg hf
    have h5 := h1.tsum_le_tsum (fun x => hlink x f) ((h3.mul_left θ).add (h4.mul_left _))
    have h6 := (h3.mul_left θ).tsum_add (h4.mul_left ((k - θ) / v))
    rw [tsum_mul_left, tsum_mul_left, tsum_nbrs_sq hdeg hf] at h6
    rw [norm_sq_eq, norm_sq_eq, ← h2]
    exact h5.trans_eq h6
  let K : lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2 :=
    (v : ℝ) • ContinuousLinearMap.id ℝ _ - A
  have hK : ∀ f, K f = (v : ℝ) • f - A f := fun _ => rfl
  have hKf : ∀ f, ⟪K f, f⟫_ℝ = v * ‖f‖ ^ 2 - ⟪A f, f⟫_ℝ := fun f => by
    rw [hK, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  have hle : ∀ f, ⟪A f, f⟫_ℝ ≤ ρ * ‖f‖ ^ 2 := by
    intro f
    have h1 := gap_of_sq_ge K
      (fun f g => by
        rw [hK, hK, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          adjOp_symm hdeg f g]; simp [A])
      (fun f => by
        rw [hKf]
        have h2 := (two_mul_laplace_form hdeg f).2
        have h3 : 0 ≤ ∑' x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 :=
          tsum_nonneg fun x => sum_nonneg fun _ _ => sq_nonneg _
        linarith)
      (fun f hf => by
        refine eq_zero_of_eigen hdeg hc f ?_
        have h2 := hKf f
        rw [hf, inner_zero_left] at h2
        linarith)
      (δ := v - ρ) (by linarith)
      (fun f => by
        have h2 : ‖K f‖ ^ 2 = v ^ 2 * ‖f‖ ^ 2 - 2 * v * ⟪A f, f⟫_ℝ + ‖A f‖ ^ 2 := by
          rw [hK, norm_sub_sq_real, inner_smul_left, norm_smul, mul_pow, real_inner_comm]
          simp; ring
        rw [h2, hKf]
        have h3 := hquad f
        have h4 : ρ * (k - θ) = v * θ := by rw [hρ]; field_simp
        have h5 : (k * ⟪A f, f⟫_ℝ - θ * (v * ‖f‖ ^ 2)) * v ≤ (k - θ) * ‖A f‖ ^ 2 := by
          have h6 := mul_le_mul_of_nonneg_right h3 hv'.le
          have h7 : (θ * (v * ‖f‖ ^ 2) + (k - θ) / v * ‖A f‖ ^ 2) * v
              = θ * (v * ‖f‖ ^ 2) * v + (k - θ) * ‖A f‖ ^ 2 := by field_simp
          rw [h7] at h6; linarith
        refine le_of_mul_le_mul_left ?_ hkθ
        linear_combination h5 + (⟪A f, f⟫_ℝ - v * ‖f‖ ^ 2) * h4)
      f
    rw [hKf] at h1; linarith
  have hge : ∀ f, -(ρ * ‖f‖ ^ 2) ≤ ⟪A f, f⟫_ℝ := by
    intro f
    have hf := summable_sq f
    have habs : Summable fun x => |f x| ^ 2 := by simpa using hf
    let f' : lp (fun _ : V => ℝ) 2 := ⟨fun x => |f x|, memlp_iff.2 habs⟩
    have h1 := hle f'
    have h2 : ‖f'‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]; exact tsum_congr fun x => sq_abs (f x)
    rw [h2, adjOp_form] at h1
    rw [adjOp_form]
    have h3 := (dartSummable_mul hdeg (summable_sq f') (summable_sq f')).summable
    have h4 := (dartSummable_mul hdeg hf hf).summable
    have h5 : ∀ x, 0 ≤ ∑ y ∈ G.neighborFinset x, f x * f y
        + ∑ y ∈ G.neighborFinset x, f' x * f' y := fun x => by
      rw [← sum_add_distrib]
      refine sum_nonneg fun y _ => ?_
      change 0 ≤ f x * f y + |f x| * |f y|
      rw [← abs_mul]; linarith [neg_abs_le (f x * f y)]
    have h6 : 0 ≤ ∑' x, (∑ y ∈ G.neighborFinset x, f x * f y
        + ∑ y ∈ G.neighborFinset x, f' x * f' y) := tsum_nonneg h5
    rw [h4.tsum_add h3] at h6
    linarith
  have := norm_sq_le_of_form_le A (adjOp_symm hdeg) hρ0 hle hge ⟨f, memlp_iff.2 hf⟩
  rw [norm_sq_eq, norm_sq_eq] at this
  exact this

end WeetmanLocalFinite

-- ==== from WeetmanLocalFinite/Numeric.lean ====
/-!
# The numerical contradiction

`numeric` says that, for `q = 2` or `q ≥ 3` and `k ≥ q (q + 1)`, the inequality forced by an
infinite graph fails at `s = √((q - 1) (k - q) / 2)`. After clearing denominators the difference is
affine in `d = (s - 1) / k`, and `0 ≤ d ≤ 21 / 100`. At both ends of this interval it becomes a
polynomial with nonnegative coefficients in shifted variables. This replaces the monotonicity
argument of Section 5 of the written proof, and it covers `q = 2` too.
-/

namespace WeetmanLocalFinite

/-- The bound `(s - 1) / k ≤ 21 / 100`. -/
theorem d_le {q k s : ℝ} (hq : 2 ≤ q) (hk : q * (q + 1) ≤ k)
    (hs : s ^ 2 = (q - 1) * (k - q) / 2) : s ≤ 1 + 21 / 100 * k := by
  have hk0 : 0 < k := by nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hs]
  obtain ⟨w, rfl⟩ : ∃ w, k = q * (q + 1) + w := ⟨k - q * (q + 1), by ring⟩
  have hw : 0 ≤ w := by linarith
  have h1 : 0 ≤ w * (882 * q ^ 2 - 4118 * q + 9200) :=
    mul_nonneg hw (by nlinarith [sq_nonneg (q - 5 / 2)])
  have h2 : 0 ≤ q ^ 2 * (441 * q ^ 2 - 4118 * q + 9641) :=
    mul_nonneg (sq_nonneg q) (by nlinarith [sq_nonneg (441 * q - 2059)])
  nlinarith [sq_nonneg w]

/-- Positivity of the cleared difference at the two ends of the range of `d`. -/
theorem poly_pos {q k θ d v : ℝ} (hq : q = 2 ∨ 3 ≤ q) (hk : q * (q + 1) ≤ k) (h0 : 0 < θ)
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) (hv : v = 1 + k + k * (k - q))
    (hd : d = 0 ∨ d = 21 / 100) :
    0 < (31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v := by
  have hk' : k = θ ^ 2 - (q - 2) * θ + 1 := by linarith
  subst hv
  rcases hq with rfl | hq
  · have h1 : 2.2 ≤ θ := by nlinarith
    obtain ⟨y, rfl⟩ : ∃ y, θ = 2.2 + y := ⟨θ - 2.2, by ring⟩
    have hy : 0 ≤ y := by linarith
    subst hk'
    rcases hd with rfl | rfl <;> ring_nf <;> positivity
  · have h1 : 1.61 * q - 1 ≤ θ := by
      by_contra! hc
      nlinarith [mul_pos (sub_pos.2 hc) (by nlinarith : 0 < θ + (1.61 * q - 1) - (q - 2))]
    obtain ⟨x, rfl⟩ : ∃ x, q = 3 + x := ⟨q - 3, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ y, θ = 1.61 * (3 + x) - 1 + y := ⟨θ - (1.61 * (3 + x) - 1), by ring⟩
    have hy : 0 ≤ y := by linarith
    have hx : 0 ≤ x := by linarith
    subst hk'
    rcases hd with rfl | rfl <;> ring_nf <;> positivity

/-- The numerical inequality behind the contradiction. -/
theorem numeric {q k θ s v : ℝ} (hq : q = 2 ∨ 3 ≤ q) (hk : q * (q + 1) ≤ k) (h0 : 0 < θ)
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) (hθk : 2 * θ < k) (hv : v = 1 + k + k * (k - q))
    (hs1 : 1 ≤ s) (hs : s ^ 2 = (q - 1) * (k - q) / 2) :
    θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1)
      < (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ)) := by
  have hq2 : 2 ≤ q := by rcases hq with rfl | h <;> linarith
  have hk0 : 0 < k := by linarith
  have hκ : 0 < k - θ := by linarith
  have hd := d_le hq2 hk hs
  obtain ⟨d, rfl⟩ : ∃ d, s = 1 + d * k := ⟨(s - 1) / k, by field_simp; ring⟩
  have hd0 : 0 ≤ d := by
    by_contra! hc; nlinarith
  have hd1 : d ≤ 21 / 100 := by
    by_contra! hc; nlinarith
  have p0 := poly_pos hq hk h0 hθ hv (Or.inl rfl)
  have p1 := poly_pos hq hk h0 hθ hv (Or.inr rfl)
  have hP : 0 < (31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v := by
    have e : (31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v
      = (1 - d * (100 / 21)) * ((31 / 32 + 2 * 0) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - 0 * θ ^ 2 * v)
      + d * (100 / 21) * ((31 / 32 + 2 * (21 / 100)) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - 21 / 100 * θ ^ 2 * v) := by ring
    rw [e]
    rcases hd0.eq_or_lt with h | h
    · rw [← h]; simpa using p0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) p0.le) (mul_pos (by linarith) p1)
  rw [← sub_pos]
  have e : (31 / 32 * k + 2 * (1 + d * k) - 1) * (1 - θ / (k - θ))
      - (θ / (k - θ) * (1 + d * k - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (1 + d * k - 1))
      = (((31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v)
        + (k - θ) ^ 2) / (k - θ) ^ 2 := by
    rw [← hs]; field_simp; ring
  rw [e]; positivity

end WeetmanLocalFinite

-- ==== from WeetmanLocalFinite/Radial.lean ====
/-!
# The radial test function

This file puts the parts together. It assumes that `G` is infinite, connected and has the local
structure, tests the norm bound on `f x = s ^ (-dist o x)`, and derives the scalar inequality that
`numeric` contradicts. The result is `finite_of_link`.
-/

open Finset

noncomputable section

namespace WeetmanLocalFinite

variable {V : Type*} {G : SimpleGraph V}

/-! ### From the link graphs to neighbourhoods in `G` -/

section Transfer

variable [G.LocallyFinite]

theorem card_link (x : V) (p : V → Prop) [DecidablePred p] :
    #{z : G.neighborSet x | p z} = #{z ∈ G.neighborFinset x | p z} := by
  rw [card_filter, card_filter]
  exact (sum_subtype _ (fun y => by simp) fun y => if p y then 1 else 0).symm

theorem sum_link (x : V) (g : V → ℝ) :
    ∑ z : G.neighborSet x, g z = ∑ z ∈ G.neighborFinset x, g z :=
  (sum_subtype _ (fun y => by simp) g).symm

/-- Link graphs that are links in the sense of `Link` give the local structure in `G`. -/
theorem localLinks_of_link [DecidableEq V] [DecidableRel G.Adj] {v k q : ℕ}
    (hcard : ∀ x, Fintype.card (G.neighborSet x) = v)
    (h : ∀ x, Link (G.induce (G.neighborSet x)) k q) : LocalLinks G v k q where
  deg x := by rw [SimpleGraph.card_neighborFinset_eq_degree, ← hcard x,
    SimpleGraph.card_neighborSet_eq_degree]
  edge x y hxy := by
    rw [← (h x).reg ⟨y, hxy⟩]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [card_link x fun z => G.Adj y z]
    congr 1; ext z; simp
  tri x y z hxy hxz hyz := by
    rw [← (h x).adj ⟨y, hxy⟩ ⟨z, hxz⟩ hyz]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [card_link x fun w => G.Adj y w ∧ G.Adj z w]
    congr 2; ext w; simp
  ex x a b hxa hxb hne hab := by
    obtain ⟨w, hw⟩ := (h x).exists_common (u := ⟨a, hxa⟩) (w := ⟨b, hxb⟩)
      (fun hh => hne (congrArg Subtype.val hh)) hab
    exact ⟨w, w.2, hw⟩
  un x a b u w ha hb hu hw huw h1 h2 h3 h4 := by
    rcases (h x).eq_or_adj (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (u := ⟨u, hu⟩) (w := ⟨w, hw⟩)
      (fun hh => huw (congrArg Subtype.val hh)) h1 h2 h3 h4 with h5 | h5
    · exact Or.inl (congrArg Subtype.val h5)
    · exact Or.inr h5

end Transfer

/-! ### Radial sums -/

section Radial

open scoped Classical

variable [G.LocallyFinite]

/-- The neighbours of `x` one step closer to `o`. -/
def preds (G : SimpleGraph V) [G.LocallyFinite] (o x : V) : Finset V :=
  {y ∈ G.neighborFinset x | G.dist o y + 1 = G.dist o x}

/-- The neighbours of `x` one step farther from `o`. -/
def succs (G : SimpleGraph V) [G.LocallyFinite] (o x : V) : Finset V :=
  {y ∈ G.neighborFinset x | G.dist o y = G.dist o x + 1}

theorem summable_radial (hc : G.Connected) (o : V) {z : ℝ} (hz : 0 ≤ z)
    (h : Summable fun i => (#(sphere hc o i) : ℝ) * z ^ i) :
    Summable fun x => z ^ G.dist o x := by
  refine summable_of_sum_le (c := ∑' i, (#(sphere hc o i) : ℝ) * z ^ i)
    (fun x => by positivity) fun T => ?_
  rw [← sum_fiberwise_of_maps_to (t := T.image (G.dist o)) (g := G.dist o)
    fun x hx => mem_image_of_mem _ hx]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (h.sum_le_tsum (T.image (G.dist o)) fun i _ => by positivity)
  rw [sum_congr rfl (g := fun _ => z ^ i) fun x hx => by rw [(mem_filter.1 hx).2], sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun x hx => (mem_sphere hc).2 (mem_filter.1 hx).2

variable {v k q : ℕ}

/-- The neighbour sum of the radial function `t ^ dist o x`. -/
theorem nbrSum_radial (hc : G.Connected) (hdeg : ∀ x, #(G.neighborFinset x) = v) (o : V) {t : ℝ}
    (ht : 0 < t) (x : V) :
    nbrSum G (fun x => t ^ G.dist o x) x
      = t ^ G.dist o x * (v - #(succs G o x) + (1 / t - 1) * #(preds G o x)
          + t * #(succs G o x)) := by
  have h1 : ∀ y ∈ G.neighborFinset x, t ^ G.dist o y
      = t ^ G.dist o x * (1 + (t - 1) * (if G.dist o y = G.dist o x + 1 then 1 else 0)
        + (1 / t - 1) * (if G.dist o y + 1 = G.dist o x then 1 else 0)) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have e1 := dist_le_succ hc o hy
    have e2 := dist_le_succ hc o hy.symm
    rcases (by omega : G.dist o y = G.dist o x + 1 ∨ G.dist o y + 1 = G.dist o x
      ∨ G.dist o y = G.dist o x) with h | h | h
    · have h' : ¬ (G.dist o x + 1 + 1 = G.dist o x) := by omega
      rw [h]; simp only [h', ite_true, ite_false, pow_succ]; ring
    · rw [← h]
      have : ¬ (G.dist o y = G.dist o y + 1 + 1) := by omega
      simp only [this, ite_true, ite_false, pow_succ]; field_simp; ring
    · rw [h]; simp
  rw [nbrSum, sum_congr rfl h1, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← card_filter_cast, ← card_filter_cast, sum_const, hdeg, nsmul_eq_mul]
  simp only [succs, preds]; ring
where
  card_filter_cast {s : Finset V} {p : V → Prop} [DecidablePred p] :
      ((#{y ∈ s | p y} : ℕ) : ℝ) = ∑ y ∈ s, if p y then 1 else 0 := by
    rw [card_filter]; push_cast; rfl

/-- Each outward edge is counted at both of its ends. -/
theorem sum_succs_eq (hdeg : ∀ x, #(G.neighborFinset x) = v) (o : V) {t : ℝ} (ht : 0 < t)
    (hf : Summable fun x => (t ^ G.dist o x) ^ 2) :
    (Summable fun x => (#(succs G o x) : ℝ) * (t ^ G.dist o x) ^ 2) ∧
    (Summable fun x => (#(preds G o x) : ℝ) * (t ^ G.dist o x) ^ 2) ∧
    t ^ 2 * ∑' x, (#(succs G o x) : ℝ) * (t ^ G.dist o x) ^ 2
      = ∑' x, (#(preds G o x) : ℝ) * (t ^ G.dist o x) ^ 2 := by
  have h1 : DartSummable G fun x y =>
      if G.dist o y = G.dist o x + 1 then (t ^ G.dist o x) ^ 2 else 0 := by
    refine dartSummable_of_le hdeg hf (b := 0) summable_zero (fun _ => sq_nonneg _)
      (fun _ => le_rfl) fun x y => ?_
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]; simp
    · simp; positivity
  have h2 : ∀ x, ∑ y ∈ G.neighborFinset x,
      (if G.dist o y = G.dist o x + 1 then (t ^ G.dist o x) ^ 2 else 0)
        = (#(succs G o x) : ℝ) * (t ^ G.dist o x) ^ 2 := by
    intro x; rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have h3 : ∀ x, ∑ y ∈ G.neighborFinset x,
      (if G.dist o x = G.dist o y + 1 then (t ^ G.dist o y) ^ 2 else 0)
        = (1 / t ^ 2) * ((#(preds G o x) : ℝ) * (t ^ G.dist o x) ^ 2) := by
    intro x
    rw [← sum_filter, sum_congr rfl (g := fun _ => 1 / t ^ 2 * (t ^ G.dist o x) ^ 2), sum_const,
      nsmul_eq_mul]
    · have : ({y ∈ G.neighborFinset x | G.dist o x = G.dist o y + 1} : Finset V)
          = preds G o x := filter_congr fun y _ => eq_comm
      rw [this]; ring
    · intro y hy
      rw [(mem_filter.1 hy).2, pow_succ]; field_simp; ring
  have h4 := h1.tsum_swap
  rw [tsum_congr h2, tsum_congr h3, tsum_mul_left] at h4
  refine ⟨h1.summable.congr h2, ?_, ?_⟩
  · refine ((h1.swap.summable.congr h3).mul_left (t ^ 2)).congr fun x => ?_
    field_simp
  · rw [h4]; field_simp

/-- Elimination of the edge counts from the two averaged inequalities. -/
theorem scalar_elim {k v ℓ s t S B C : ℝ} (hk0 : 0 < k) (hv : 0 < v) (hs1 : 1 < s) (hS : 0 < S)
    (ht : t = 1 / s) (hBC : t ^ 2 * B = C)
    (m1 : v * S - B + (s - 1) * C + t * B ≤ v * ℓ * S)
    (m2 : 31 / 32 * k * C ≤ v * S - B + (v * ℓ) ^ 2 / (k * (s - 1)) * S) :
    (31 / 32 * k + 2 * s - 1) * (1 - ℓ)
      ≤ ℓ * (s - 1) ^ 2 + ℓ ^ 2 * v / k * (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hs1' : 0 < s - 1 := by linarith
  have hB : B = s ^ 2 * C := by rw [← hBC, ht]; field_simp
  have htB : t * B = s * C := by rw [hB, ht]; field_simp
  rw [htB, hB] at m1
  rw [hB] at m2
  obtain ⟨e, he⟩ : ∃ e, e = (v * ℓ) ^ 2 / (k * (s - 1)) := ⟨_, rfl⟩
  rw [← he] at m2
  have n1 : (v - v * ℓ) * S ≤ (s - 1) ^ 2 * C := by linarith
  have n2 : (31 / 32 * k + 2 * s - 1) * C ≤ (v * ℓ + e) * S := by linarith
  have hcoef : 0 < 31 / 32 * k + 2 * s - 1 := by linarith
  have n3 : (31 / 32 * k + 2 * s - 1) * (v - v * ℓ) * S ≤ (s - 1) ^ 2 * (v * ℓ + e) * S := by
    calc _ = (31 / 32 * k + 2 * s - 1) * ((v - v * ℓ) * S) := by ring
      _ ≤ (31 / 32 * k + 2 * s - 1) * ((s - 1) ^ 2 * C) := mul_le_mul_of_nonneg_left n1 hcoef.le
      _ = (s - 1) ^ 2 * ((31 / 32 * k + 2 * s - 1) * C) := by ring
      _ ≤ (s - 1) ^ 2 * ((v * ℓ + e) * S) := mul_le_mul_of_nonneg_left n2 (sq_nonneg _)
      _ = _ := by ring
  have n4 := le_of_mul_le_mul_right n3 hS
  refine le_of_mul_le_mul_left (a := v) ?_ hv
  calc v * ((31 / 32 * k + 2 * s - 1) * (1 - ℓ))
      = (31 / 32 * k + 2 * s - 1) * (v - v * ℓ) := by ring
    _ ≤ _ := n4
    _ = _ := by rw [he]; field_simp

/-- The scalar inequality that an infinite graph would satisfy for every `s` above the growth
rate. -/
theorem scalar_of_infinite [Infinite V] (h : LocalLinks G v k q) (hc : G.Connected)
    {θ : ℝ} (h0 : 0 < θ) (hθk : 2 * θ < k) (hv : 0 < v)
    (hlink : ∀ x, ∀ g : V → ℝ, ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z
      ≤ θ * ∑ y ∈ G.neighborFinset x, g y ^ 2
        + (k - θ) / v * (∑ y ∈ G.neighborFinset x, g y) ^ 2)
    (o : V) (hexp : ∀ x, 31 / 32 * (k : ℝ) * #(preds G o x)
      ≤ (v - #(succs G o x)) * (1 + 4 * #(preds G o x) / k))
    {s : ℝ} (hs1 : 1 < s) (hs : ((q - 1) * (k - q) / 2 : ℝ) < s ^ 2) :
    (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ))
      ≤ θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ : (0 : ℝ) < k - θ := by linarith
  have hs0 : 0 < s := by linarith
  have ht : 0 < 1 / s := by positivity
  set t := 1 / s with htdef
  have hf : Summable fun x => (t ^ G.dist o x) ^ 2 := by
    have h1 := summable_radial hc o (z := t ^ 2) (by positivity)
      (h.summable_sphere hc o (by positivity) (by
        rw [htdef, one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]; exact hs))
    refine h1.congr fun x => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hnorm := sum_sq_adj_le hv h.deg h.edge hc h0 hθk hlink hf
  have hsZ := summable_nbrSum_sq h.deg hf
  obtain ⟨sB, sC, hBC⟩ := sum_succs_eq h.deg o ht hf
  set f : V → ℝ := fun x => t ^ G.dist o x with hfdef
  set ℓ := θ / (k - θ) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ < 1 := by rw [hℓ, div_lt_one hκ]; linarith
  set ρ : ℝ := v * ℓ with hρ
  have hρ0 : 0 < ρ := by positivity
  set S := ∑' x, f x ^ 2
  set B := ∑' x, (#(succs G o x) : ℝ) * f x ^ 2
  set C := ∑' x, (#(preds G o x) : ℝ) * f x ^ 2
  have hS : 0 < S := hf.tsum_pos (fun x => sq_nonneg _) o (by simp)
  have hB0 : 0 ≤ B := tsum_nonneg fun x => by positivity
  have hZ : ∀ x, nbrSum G f x = f x * (v - #(succs G o x) + (s - 1) * #(preds G o x)
      + t * #(succs G o x)) := by
    intro x
    have := nbrSum_radial hc h.deg o ht x
    rw [htdef, one_div_one_div] at this
    rw [hfdef, htdef]; exact this
  have hU : ∀ x, (0 : ℝ) ≤ v - #(succs G o x) := by
    intro x
    rw [← h.deg x, sub_nonneg]
    exact_mod_cast card_le_card (filter_subset _ _)
  -- the first moment
  have m1 : v * S - B + (s - 1) * C + t * B ≤ ρ * S := by
    have h1 : ∀ x, 2 * ρ * (v * f x ^ 2 - #(succs G o x) * f x ^ 2
        + (s - 1) * (#(preds G o x) * f x ^ 2) + t * (#(succs G o x) * f x ^ 2))
        ≤ nbrSum G f x ^ 2 + ρ ^ 2 * f x ^ 2 := by
      intro x
      rw [hZ]
      nlinarith [mul_nonneg (sq_nonneg (f x)) (sq_nonneg (v - #(succs G o x)
        + (s - 1) * #(preds G o x) + t * #(succs G o x) - ρ))]
    have e1 := (((hf.mul_left (v : ℝ)).sub sB).add (sC.mul_left (s - 1))).add (sB.mul_left t)
    have h2 := (e1.mul_left (2 * ρ)).tsum_le_tsum h1 (hsZ.add (hf.mul_left (ρ ^ 2)))
    rw [tsum_mul_left, (((hf.mul_left (v : ℝ)).sub sB).add (sC.mul_left (s - 1))).tsum_add
      (sB.mul_left t), ((hf.mul_left (v : ℝ)).sub sB).tsum_add (sC.mul_left (s - 1)),
      (hf.mul_left (v : ℝ)).tsum_sub sB, hsZ.tsum_add (hf.mul_left (ρ ^ 2)), tsum_mul_left,
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at h2
    refine le_of_mul_le_mul_left (a := 2 * ρ) ?_ (by positivity)
    calc _ ≤ _ := h2
      _ ≤ _ := by linarith
  -- the averaged expansion inequality
  have m2 : 31 / 32 * k * C ≤ v * S - B + ρ ^ 2 / (k * (s - 1)) * S := by
    have hks : 0 < k * (s - 1) := mul_pos hk0 (by linarith)
    have h1 : ∀ x, 31 / 32 * k * (#(preds G o x) * f x ^ 2)
        ≤ v * f x ^ 2 - #(succs G o x) * f x ^ 2 + 1 / (k * (s - 1)) * nbrSum G f x ^ 2 := by
      intro x
      have h2 := hexp x
      have h3 := hU x
      rw [hZ]
      set U : ℝ := v - #(succs G o x) with hUdef
      set c : ℝ := (#(preds G o x) : ℝ)
      have hc0 : 0 ≤ c := Nat.cast_nonneg _
      have h4 : 0 ≤ t * (#(succs G o x) : ℝ) := by positivity
      have h5 : 4 * ((s - 1) * (U * c)) ≤ (U + (s - 1) * c + t * #(succs G o x)) ^ 2 := by
        have h6 : 0 ≤ (s - 1) * c := mul_nonneg (by linarith) hc0
        nlinarith [sq_nonneg (U - (s - 1) * c), mul_nonneg h4 (add_nonneg h3 h6)]
      have h7 : 4 * (U * c) / k
          ≤ 1 / (k * (s - 1)) * (U + (s - 1) * c + t * #(succs G o x)) ^ 2 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hk0 hks]
        nlinarith
      have h8 : U * (1 + 4 * c / k) = U + 4 * (U * c) / k := by ring
      rw [h8] at h2
      have h9 := mul_le_mul_of_nonneg_right (h2.trans (add_le_add_right h7 U)) (sq_nonneg (f x))
      have h10 : (v : ℝ) * f x ^ 2 - #(succs G o x) * f x ^ 2 = U * f x ^ 2 := by
        rw [hUdef]; ring
      rw [h10]
      linarith
    have h2 := (sC.mul_left (31 / 32 * (k : ℝ))).tsum_le_tsum h1
      (((hf.mul_left (v : ℝ)).sub sB).add (hsZ.mul_left _))
    rw [tsum_mul_left, ((hf.mul_left (v : ℝ)).sub sB).tsum_add (hsZ.mul_left _),
      (hf.mul_left (v : ℝ)).tsum_sub sB, tsum_mul_left, tsum_mul_left] at h2
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 1 / (k * (s - 1)))
    have h4 : 1 / (k * (s - 1)) * (ρ ^ 2 * S) = ρ ^ 2 / (k * (s - 1)) * S := by ring
    rw [← h4]; linarith
  exact scalar_elim hk0 hv' hs1 hS (by rw [htdef]) hBC m1 m2

end Radial

/-! ### The conclusion -/

section Final

open scoped Classical

variable [G.LocallyFinite]

/-- **Finiteness for links with parameters `(v, k, q - 1, 1)`.** -/
theorem finite_of_link {v k q : ℕ} (hq : 1 ≤ q) (hc : G.Connected)
    (hcard : ∀ x, Fintype.card (G.neighborSet x) = v)
    (hH : ∀ x, G.induce (G.neighborSet x) ≠ ⊤)
    (h : ∀ x, Link (G.induce (G.neighborSet x)) k q) : Finite V := by
  have hL := localLinks_of_link hcard h
  rcases hq.eq_or_lt with rfl | hq2
  · exact hL.finite_of_q_eq_one hc
  by_contra hfin
  have : Infinite V := not_finite_iff_infinite.1 hfin
  obtain ⟨o⟩ := hc.nonempty
  have hk := (h o).degree_lower_bound (hH o)
  have hw : ∀ x, Nonempty (G.neighborSet x) := by
    intro x
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hH x (by ext a; exact hne.elim a)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hk' : (q : ℝ) * (q + 1) ≤ k := by exact_mod_cast hk
  have hk6 : (6 : ℝ) ≤ k := by nlinarith
  have hv : (v : ℝ) = 1 + k + k * (k - q) := by
    rw [← hcard o]; exact (h o).card_eq (hw o).some
  have hvpos : 0 < v := by rw [← hcard o]; exact Fintype.card_pos_iff.2 (hw o)
  -- the positive nonprincipal eigenvalue
  obtain ⟨θ, h0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ^ 2 = (q - 2) * θ + (k - 1) := by
    set r := Real.sqrt ((q - 2) ^ 2 + 4 * (k - 1)) with hr
    have hr2 : r ^ 2 = (q - 2) ^ 2 + 4 * (k - 1) := Real.sq_sqrt (by nlinarith)
    have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
    exact ⟨((q - 2) + r) / 2, by linarith, by nlinarith⟩
  have hθq : (q : ℝ) - 2 < 2 * θ := by nlinarith
  have hθk : 2 * θ < k := by
    by_contra! hcon
    rcases (by omega : q = 2 ∨ 3 ≤ q) with h2 | h3
    · subst h2; norm_num at hθ; nlinarith
    · have h3' : (3 : ℝ) ≤ q := by exact_mod_cast h3
      have := Link.theta_sq_le hk h0 hθ
      nlinarith
  have hlink : ∀ x, ∀ g : V → ℝ, ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z
      ≤ θ * ∑ y ∈ G.neighborFinset x, g y ^ 2
        + (k - θ) / v * (∑ y ∈ G.neighborFinset x, g y) ^ 2 := by
    intro x g
    have h1 := (h x).quadratic_form_le (hw x).some hθ hθq (fun z => g z)
    rw [hcard x, sum_link x fun z => g z ^ 2, sum_link x g] at h1
    refine le_of_eq_of_le ?_ h1
    rw [← sum_link x fun y => ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_filter]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [sum_link x fun z => if G.Adj y z then g y * g z else 0, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext z; simp
  have hexp : ∀ x, 31 / 32 * (k : ℝ) * #(preds G o x)
      ≤ (v - #(succs G o x)) * (1 + 4 * #(preds G o x) / k) := by
    intro x
    have h1 := (h x).expansion hq2 hk h0 hθ
      ({z : G.neighborSet x | G.dist o z + 1 = G.dist o x} : Finset (G.neighborSet x))
    rw [card_link x fun z => G.dist o z + 1 = G.dist o x] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h2 := hL.deg x
    rw [← card_filter_add_card_filter_not (fun y => G.dist o y = G.dist o x + 1)] at h2
    have h3 : (v : ℝ) - #(succs G o x)
        = #{y ∈ G.neighborFinset x | ¬ G.dist o y = G.dist o x + 1} := by
      rw [← h2]; push_cast; simp only [succs]; ring
    rw [h3, ← card_link x fun y => ¬ G.dist o y = G.dist o x + 1]
    refine Nat.cast_le.2 (card_le_card fun z hz => ?_)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rcases hz with hz | ⟨u, hu, huz⟩
    · omega
    · have := dist_le_succ hc o (show G.Adj u z from huz); omega
  set L : ℝ := (q - 1) * (k - q) / 2 with hLdef
  have hL1 : 1 < L := by rw [hLdef]; nlinarith
  have key : ∀ s ∈ Set.Ioi (Real.sqrt L), (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ))
      ≤ θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1) := by
    intro s hs
    have h1 : 1 < Real.sqrt L := by rw [Real.lt_sqrt zero_le_one]; simpa using hL1
    exact scalar_of_infinite hL hc h0 hθk hvpos hlink o hexp (h1.trans hs)
      ((Real.sqrt_lt' (by linarith [Set.mem_Ioi.1 hs])).1 hs)
  have hclosed : IsClosed {s : ℝ | (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ))
      ≤ θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hlim := hclosed.closure_subset_iff.2 key
    (by rw [closure_Ioi]; exact Set.self_mem_Ici : Real.sqrt L ∈ closure (Set.Ioi (Real.sqrt L)))
  rw [Set.mem_ofPred_eq] at hlim
  refine absurd hlim (not_le.2 ?_)
  refine numeric ?_ hk' h0 hθ hθk hv ?_ (Real.sq_sqrt (by linarith))
  · rcases (by omega : q = 2 ∨ 3 ≤ q) with h2 | h3
    · exact Or.inl (by exact_mod_cast h2)
    · exact Or.inr (by exact_mod_cast h3)
  · exact (Real.one_le_sqrt).2 hL1.le

end Final

end WeetmanLocalFinite

open Prove2MeWeetmanLocal

namespace WeetmanBridge

lemma srG_of_localParams {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {v k l : ℕ} (hl : Prove2MeWeetmanLocal.localParams H v k l) :
    H.IsSRGWith v k l 1 := by
  rcases hl with ⟨hfin, hcard, hconn, hnoncomp, hdeg, hcommon⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]; exact hcard
  · intro u
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    exact hdeg u
  · intro u w huw
    rw [Set.fintypeCard_eq_ncard, SimpleGraph.commonNeighbors_eq, hcommon u w huw.ne]
    simp [huw]
  · intro u w hne hna
    rw [Set.fintypeCard_eq_ncard, SimpleGraph.commonNeighbors_eq, hcommon u w hne]
    simp [hna]

end WeetmanBridge

theorem solution {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (v k l : ℕ) (hl : 0 < l)
    (h : ∀ x, localParams (G.induce (G.neighborSet x)) v k l) :
    Finite V := by
  classical
  letI : G.LocallyFinite := fun x => by
    haveI : Finite (G.neighborSet x) := (h x).1
    exact Fintype.ofFinite _
  have hcard : ∀ x, Fintype.card (G.neighborSet x) = v := by
    intro x
    rw [← Nat.card_eq_fintype_card]
    exact (h x).2.1
  have hH : ∀ x, G.induce (G.neighborSet x) ≠ ⊤ := fun x =>
    (SimpleGraph.ne_top_iff_exists_not_adj).2 (h x).2.2.2.1
  have hlink : ∀ x, WeetmanLocalFinite.Link (G.induce (G.neighborSet x)) k (l+1) := by
    intro x
    exact WeetmanLocalFinite.Link.of_isSRGWith
      (WeetmanBridge.srG_of_localParams (h x))
  exact WeetmanLocalFinite.finite_of_link (v := v) (k := k) (q := l+1)
    (by omega) hc hcard hH hlink
