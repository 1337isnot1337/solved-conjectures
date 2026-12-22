import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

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
