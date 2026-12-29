import Conjectures.UpeHigherMixing.Construction
import Conjectures.UpeHigherMixing.Entropy

/-!
# Minimal systems with uniformly positive entropy that are not mixing of higher order

S. Zhang and X. Zhou, *Uniformly positive entropy and mixing in minimal systems*
(arXiv:2611.24665), prove that minimal systems with uniformly positive entropy (UPE) of order two
are topologically mixing. Problem 7.4 asks whether `U₀ ∩ T⁻ᵃ U₁ ∩ T⁻⁽ᵃ⁺ᵇ⁾ U₂` is nonempty for all
nonempty open sets `U₀, U₁, U₂` and all large `a, b`.

For every `k ≥ 2` this file constructs a minimal subshift on the letters `0, 1, …, k` in which every
`k`-tuple is an IE-tuple, while for waiting times `a₀ < a₁ < ⋯` no point has the letters
`0, 1, …, k` at the places `0, aₙ, …, k aₙ` (`exists_minimal_subshift`). It has UPE of order `k` and
not of order `k + 1`. The case `k = 2` gives a negative answer to the problem (`problem_7_4_false`).

The written proof uses the theorem of Kerr and Li that IE-tuples with at least two different entries
are the entropy tuples. Here UPE is defined by the entropy of open covers, and no hypothesis is
needed. The direction from independence to entropy is `hasUPE_of_isIETuple`. That UPE of order
`k + 1` fails is proved from the count in Section 6, which bounds the number of names of the cover
by the complements of the `k + 1` cylinders (`coverCount_le_types`).
-/

namespace UpeHigherMixing

open Filter Topology SymbolicDynamics.FullShift IndependentPairsMinimal

variable {k : ℕ}

/-- The set `[j]` of the points of a subshift that have the letter `j` at the origin. -/
def cylinder {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) (j : A) : Set X.carrier :=
  {x | x.1 0 = j}

lemma isClopen_cylinder {A : Type*} [TopologicalSpace A] [DiscreteTopology A] (X : Subshift A ℤ)
    (j : A) : IsClopen (cylinder X j) :=
  (isClopen_discrete {j}).preimage ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)

namespace Tower

variable (T : Tower k)

/-- The levels of the construction form a block system. -/
def blockSystem : BlockSystem (Fin (k + 1)) where
  words n := (T.M n).words
  finite n := (T.M n).finite_words
  nonempty n := ⟨_, (T.M n).b_mem_words⟩
  ne_nil n w hw := by
    have h1 := ((T.M n).length_bounds hw).1
    have h2 := (T.M n).two_le
    exact List.ne_nil_of_length_pos (by omega)
  blocks n := (T.next n).blocks

/-- The subshift of the example. -/
def X : Subshift (Fin (k + 1)) ℤ := T.blockSystem.subshift

lemma lt_ℓ (n : ℕ) : n < (T.M n).ℓ := by
  induction n with
  | zero => have := (T.M 0).two_le; omega
  | succ n ih =>
    have h := (T.next n).size
    have h1 : 1 * (4 * (T.M n).ℓ ^ 2) ≤ 2 ^ (n + 2) * (4 * (T.M n).ℓ ^ 2) :=
      Nat.mul_le_mul_right _ Nat.one_le_two_pow
    nlinarith

/-! ### The forbidden pattern -/

/-- Proposition 3 for the points of the subshift. -/
theorem not_pattern {x : ℤ → Fin (k + 1)} (hx : x ∈ T.X.carrier) (n : ℕ) (p : ℤ) :
    ¬ ∀ i : Fin (k + 1), x (p + i * T.a n) = i := by
  intro h
  obtain ⟨L, hL, s, hs⟩ := BlockSystem.exists_concat_of_mem hx (n + 1) p (k * T.a n + 1)
  refine (T.next n).noPattern L hL ⟨s, fun i => ?_⟩
  have h1 : (i : ℕ) * T.a n ≤ k * T.a n := Nat.mul_le_mul_right _ (by omega)
  rw [window_prefix_drop_iff.1 hs _ (by omega)]
  push_cast
  rw [h i]

/-- Every letter occurs at the origin of a point of the subshift. -/
lemma nonempty_cylinder (j : Fin (k + 1)) : (cylinder T.X j).Nonempty := by
  obtain ⟨w, hw, hj⟩ := T.letters j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  obtain ⟨x, hx, h⟩ := T.blockSystem.exists_mem_subshift (n := 0) (β := w) hw
  exact ⟨(i : ℤ) +ᵥ ⟨x, hx⟩, by
    change (_ : T.X.carrier).1 0 = _
    rw [vadd_apply, add_zero]
    exact h i hi⟩

/-! ### Independence of `k` points -/

/-- The set `G` of the claim in Section 5. In the words of a suitable type of level `n + 1 + d` the
places in `G` can be filled with the words `κ i` in all possible ways, and `G` has positive density.
The bound contains the factor `1 / 2 + 2 ^ (-(n + 2 + d))`, which makes the induction work. -/
lemma exists_free_places (hk : 0 < k) {n : ℕ} {κ : Fin k → List (Fin (k + 1))}
    (hκ : ∀ i, κ i ∈ (T.M n).C) (d : ℕ) : ∃ (τ : (T.M (n + 1 + d)).Θ) (G : Finset ℕ),
      (∀ g ∈ G, g < (T.M (n + 1 + d)).ℓ) ∧
      (1 / 2 + (1 / 2 : ℝ) ^ (n + 2 + d)) * (T.M (n + 1 + d)).ℓ ≤ G.card * (T.M (n + 1)).ℓ ∧
      ∀ φ : ℕ → Fin k, ∃ w ∈ (T.M (n + 1 + d)).B false τ, ∀ g ∈ G, κ (φ g) <+: w.drop g := by
  classical
  induction d with
  | zero =>
    obtain ⟨f, -, hf⟩ := (T.next n).free
    obtain ⟨τ, ⟨g, hg⟩, -⟩ := hf (Classical.arbitrary _) κ hκ
    refine ⟨τ, {g}, ?_, ?_, fun φ => ?_⟩
    · intro g' hg'
      rw [Finset.mem_singleton.1 hg']
      obtain ⟨w, hw, h⟩ := hg ⟨0, hk⟩
      have h1 := h.length_le
      rw [List.length_drop, (T.M (n + 1)).length_false hw, (hκ _).2] at h1
      have h2 := (T.M n).two_le
      have h3 : 0 < (T.M n).ℓ ^ 2 := by positivity
      change g < (T.M (n + 1)).ℓ
      omega
    · have h : (1 / 2 : ℝ) ^ (n + 2 + 0) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h1 : (0 : ℝ) ≤ (T.M (n + 1)).ℓ := Nat.cast_nonneg _
      simp only [Finset.card_singleton, Nat.cast_one, Nat.add_zero] at *
      nlinarith
    · obtain ⟨w, hw, h⟩ := hg (φ g)
      exact ⟨w, hw, by simpa using h⟩
  | succ d ih =>
    obtain ⟨τ, G, hG, hc, hφ⟩ := ih
    obtain ⟨f, hf1, hf⟩ := (T.next (n + 1 + d)).free
    obtain ⟨τ', -, s, hs, hz⟩ := hf τ (fun _ => Classical.arbitrary (T.M (n + 1 + d)).C)
      fun _ => Subtype.property _
    set ℓ := (T.M (n + 1 + d)).ℓ with hℓ
    set ℓ' := (T.M (n + 1 + d + 1)).ℓ with hℓ'
    have hinj : Set.InjOn (fun q : ℕ × ℕ => s + q.1 * ℓ + q.2)
        ((Finset.range f ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨i, g⟩ hq ⟨i', g'⟩ hq' h
      have h1 := hG g (Finset.mem_product.1 hq).2
      have h2 := hG g' (Finset.mem_product.1 hq').2
      have h3 : i * ℓ + g = i' * ℓ + g' := by simp only at h; omega
      have h4 : i = i' := by
        have := congrArg (· / ℓ) h3
        simpa [Nat.add_div_of_dvd_right, Nat.mul_div_cancel _ (show 0 < ℓ by omega),
          Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] using this
      subst h4
      simpa using h3
    refine ⟨τ', (Finset.range f ×ˢ G).image fun q => s + q.1 * ℓ + q.2, ?_, ?_, fun φ => ?_⟩
    · intro g hg
      obtain ⟨⟨i, g⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have h1 := hG g (Finset.mem_product.1 hq).2
      have h2 := Finset.mem_range.1 (Finset.mem_product.1 hq).1
      have h3 : (i + 1) * ℓ ≤ f * ℓ := Nat.mul_le_mul_right _ h2
      have h4 : (i + 1) * ℓ = i * ℓ + ℓ := by ring
      change s + i * ℓ + g < ℓ'
      omega
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
      change (1 / 2 + (1 / 2 : ℝ) ^ (n + 2 + d + 1)) * ℓ' ≤ _
      set t : ℝ := (1 / 2 : ℝ) ^ (n + 2 + d + 1) with ht
      have ht0 : 0 < t := by positivity
      have ht4 : t ≤ 1 / 4 := by
        calc t ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have h2t : (1 / 2 : ℝ) ^ (n + 2 + d) = 2 * t := by rw [ht, pow_succ]; ring
      rw [h2t] at hc
      have hpow : t * 2 ^ (n + 1 + d + 2) = 1 := by
        rw [ht, show n + 2 + d + 1 = n + 1 + d + 2 by omega, ← mul_pow]; norm_num
      have h1 : (2 : ℝ) ^ (n + 1 + d + 2) * ℓ' ≤ 2 ^ (n + 1 + d + 2) * (f * ℓ) + ℓ' := by
        exact_mod_cast hf1
      have h2 : (1 - t) * ℓ' ≤ f * ℓ := by
        have := mul_le_mul_of_nonneg_left h1 ht0.le
        rw [mul_add, ← mul_assoc, ← mul_assoc, hpow] at this
        linarith
      have h3 : (0 : ℝ) ≤ ℓ' := Nat.cast_nonneg _
      calc (1 / 2 + t) * ℓ' ≤ (1 / 2 + 2 * t) * ((1 - t) * ℓ') := by
            have : 0 ≤ t * (1 / 2 - 2 * t) * ℓ' :=
              mul_nonneg (mul_nonneg ht0.le (by linarith)) h3
            nlinarith
        _ ≤ (1 / 2 + 2 * t) * (f * ℓ) := by gcongr
        _ = f * ((1 / 2 + 2 * t) * ℓ) := by ring
        _ ≤ f * (G.card * (T.M (n + 1)).ℓ) := by gcongr
        _ = _ := by push_cast; ring
    · choose z hzB hzG using fun i : Fin f => hφ fun g => φ (s + i * ℓ + g)
      obtain ⟨w, hw, h⟩ := hz z hzB
      refine ⟨w, hw, fun g hg => ?_⟩
      obtain ⟨⟨i, g⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have h2 := Finset.mem_range.1 (Finset.mem_product.1 hq).1
      exact prefix_drop_trans (hzG ⟨i, h2⟩ g (Finset.mem_product.1 hq).2) (h ⟨i, h2⟩)

end Tower

/-- A word that occurs in a word of the level stands at the offset `ℓ ^ 2 + ℓ` in an element of
`𝒞`. -/
lemma Level.exists_mem_C (M : Level k) {ω γ : List (Fin (k + 1))} (hγ : γ ∈ M.words)
    (hω : ω <:+: γ) (hω0 : ω ≠ []) : ∃ κ ∈ M.C, ω <+: κ.drop (M.ℓ ^ 2 + M.ℓ) := by
  obtain ⟨o, ho⟩ := infix_iff_exists_prefix_drop.1 hω
  have h1 := (M.length_bounds hγ).2
  have h2 := M.two_le
  have h3 : o < γ.length := by
    have h4 := ho.length_le
    have h5 := List.length_pos_iff.2 hω0
    rw [List.length_drop] at h4
    omega
  have h6 : 2 * M.ℓ ≤ M.ℓ ^ 2 := by nlinarith
  obtain ⟨u, hu, hul⟩ := M.exists_concat_length (m := M.ℓ ^ 2 + M.ℓ - o) (by omega)
  obtain ⟨v, hv, hvl⟩ := M.exists_concat_length
    (m := 4 * M.ℓ ^ 2 - (M.ℓ ^ 2 + M.ℓ - o) - γ.length) (by omega)
  refine ⟨u ++ (γ ++ v), ⟨hu.append ((IsConcat.of_mem hγ).append hv), ?_⟩, ?_⟩
  · simp only [List.length_append, hul, hvl]
    omega
  · have h7 := prefix_drop_trans ho (prefix_drop_append u γ v)
    rwa [hul, show M.ℓ ^ 2 + M.ℓ - o + o = M.ℓ ^ 2 + M.ℓ by omega] at h7

namespace Tower

variable (T : Tower k)

/-- Part 1 of the theorem: every `k`-tuple is an IE-tuple. -/
theorem isIETuple (hk : 2 ≤ k) (x : Fin k → T.X.carrier) : IsIETuple ℤ x := by
  classical
  intro U hU
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  choose R₀ hR₀ using fun i => exists_window_subset_subtype (hU i)
  set R := Finset.univ.sup R₀ with hR
  have hRU : ∀ i, ∀ y : T.X.carrier, (∀ n : ℤ, |n| ≤ R → y.1 n = (x i).1 n) → y ∈ U i :=
    fun i y hy => hR₀ i y fun n hn => hy n (hn.trans (by
      exact_mod_cast Finset.le_sup (f := R₀) (Finset.mem_univ i)))
  -- a common level for the words of the `k` points
  choose N₀ γ₀ hγ₀ hω₀ using fun i => (x i).2 (-R) (2 * R + 1)
  set n := Finset.univ.sup N₀ with hn
  choose γ hγ hωγ using fun i =>
    T.blockSystem.exists_infix (Finset.le_sup (f := N₀) (Finset.mem_univ i)) (γ₀ i) (hγ₀ i)
  choose κ hκ hωκ using fun i => (T.M n).exists_mem_C (hγ i) ((hω₀ i).trans (hωγ i))
    (List.ne_nil_of_length_pos (by simp))
  set h := (T.M n).ℓ ^ 2 + (T.M n).ℓ with hh
  have hℓ : 0 < (T.M (n + 1)).ℓ := by have := (T.M (n + 1)).two_le; omega
  have hℓ' : (0 : ℝ) < (T.M (n + 1)).ℓ := by exact_mod_cast hℓ
  refine hasPositiveIndependenceDensity_of_intervals (d := 1 / (2 * (T.M (n + 1)).ℓ))
    (by positivity) fun K₀ => ?_
  obtain ⟨τ, G, hG, hc, hφ⟩ := T.exists_free_places (by omega) hκ K₀
  set ℓ := (T.M (n + 1 + K₀)).ℓ with hℓdef
  have hinj : Function.Injective fun g : ℕ => (g + (h + R : ℕ) : ℤ) := fun g g' hg => by
    simp only at hg; omega
  refine ⟨ℓ, by have := T.lt_ℓ (n + 1 + K₀); omega, (h + R : ℕ), G.map ⟨_, hinj⟩, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hs
    have := hG g hg
    simp only [Function.Embedding.coeFn_mk, Finset.mem_Ico]
    omega
  · intro I _ hIJ φ
    let φ' : ℕ → Fin k := fun g =>
      if hg : (g + (h + R : ℕ) : ℤ) ∈ I then φ ⟨_, hg⟩ else Classical.arbitrary _
    obtain ⟨w, hw, hwG⟩ := hφ φ'
    obtain ⟨y, hy, hyw⟩ := T.blockSystem.exists_mem_subshift (n := n + 1 + K₀)
      (β := w) ⟨false, τ, hw⟩
    refine ⟨⟨y, hy⟩, ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 (hIJ hs)
    simp only [Function.Embedding.coeFn_mk] at hs ⊢
    have h1 : φ' g = φ ⟨_, hs⟩ := dite_eq_left hs
    refine hRU _ _ fun m hm => ?_
    rw [abs_le] at hm
    have h2 := window_prefix_drop_iff.1 (prefix_drop_trans (hωκ (φ' g)) (hwG g hg))
      (m + R).toNat (by omega)
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
    rw [vadd_apply, ← h1]
    change y _ = _
    rw [show ((g : ℤ) + (h + R : ℕ) + m) = ((g + h + (m + R).toNat : ℕ) : ℤ) by omega,
      hyw _ h3, h4]
    exact congrArg (x (φ' g)).1 (by omega)
  · rw [Finset.card_map, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2 + K₀) * ℓ := by positivity
    nlinarith

/-! ### No entropy of the `k + 1` letters -/

/-- The count of Section 6: the cover by the complements of the cylinders `[0], …, [k]` has at most
`4 |Θ| ^ 2 (ℓ + 1)` names of length `ℓ`, because in the words of one type every place misses a
letter. -/
theorem coverCount_le_types (n : ℕ) :
    coverCount (fun x : T.X.carrier => (1 : ℤ) +ᵥ x) (fun j => (cylinder T.X j)ᶜ) (T.M n).ℓ ≤
      4 * Nat.card (T.M n).Θ ^ 2 * ((T.M n).ℓ + 1) := by
  classical
  set M := T.M n with hM
  have := Fintype.ofFinite M.Θ
  have h2 := M.two_le
  choose miss hmiss using fun ε τ => (M.columns ε τ).2
  let name : (Bool × M.Θ) × (Bool × M.Θ) × Fin (M.ℓ + 1) → Fin M.ℓ → Fin (k + 1) := fun q s =>
    if (q.2.2 : ℕ) + (s : ℕ) < M.ℓ + q.1.1.toNat then miss q.1.1 q.1.2 ((q.2.2 : ℕ) + (s : ℕ))
    else miss q.2.1.1 q.2.1.2 ((q.2.2 : ℕ) + (s : ℕ) - (M.ℓ + q.1.1.toNat))
  refine (coverCount_le (S := Finset.univ.image name) fun x => ?_).trans
    (Finset.card_image_le.trans ?_)
  · obtain ⟨L, hL, s, hs⟩ := BlockSystem.exists_concat_of_mem x.2 n 0 M.ℓ
    have hlen : s + M.ℓ ≤ L.flatten.length := by
      have := hs.length_le
      simp only [length_window, List.length_drop] at this
      omega
    obtain ⟨v, hv, v', hv', c, hc, h⟩ := exists_two_blocks (by omega) L
      (fun v hv => (M.length_bounds (hL v hv)).1) s hlen
    obtain ⟨ε, τ, hvB⟩ : v ∈ M.words := hL v hv
    obtain ⟨ε', τ', hvB'⟩ : v' ∈ M.words := hL v' hv'
    have hvl := (M.columns ε τ).1 v hvB
    have hεt : ε.toNat ≤ 1 := Bool.toNat_le ε
    refine ⟨_, Finset.mem_image_of_mem name
      (Finset.mem_univ ((ε, τ), (ε', τ'), ⟨c, by omega⟩)), fun i => ?_⟩
    rw [iterate_one_vadd]
    have h3 := window_prefix_drop_iff.1 hs i i.2
    rw [h i i.2] at h3
    change ¬ ((i : ℤ) +ᵥ x).1 0 = _
    rw [vadd_apply, add_zero]
    rw [zero_add] at h3
    intro h4
    rw [h4] at h3
    simp only [name] at h3
    split_ifs at h3 with h5
    · rw [List.getElem?_append_left (by omega)] at h3
      exact hmiss ε τ _ v hvB h3
    · rw [List.getElem?_append_right (by omega), hvl] at h3
      exact hmiss ε' τ' _ v' hvB' h3
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.card_eq_fintype_card]
    apply le_of_eq
    ring

/-- The bound for the number of types: it is at most `(k + 1) ^ e` with `e ≤ C ℓ / 2 ^ n`. -/
lemma exists_card_types_le (hk : 0 < k) : ∃ C : ℕ, ∀ n, ∃ e : ℕ, Nat.card (T.M n).Θ ≤ (k + 1) ^ e ∧
    2 ^ n * e ≤ C * (T.M n).ℓ := by
  set e₀ := Nat.card (T.M 0).Θ
  refine ⟨e₀ + k, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨e₀, (Nat.lt_pow_self (by omega)).le, ?_⟩
    have := (T.M 0).two_le
    nlinarith
  | succ n ih =>
    obtain ⟨e, h1, h2⟩ := ih
    have h3 := (T.next n).size
    refine ⟨e + k * (4 * (T.M n).ℓ ^ 2), ?_, ?_⟩
    · rw [pow_add]
      exact (T.next n).card_types.trans (Nat.mul_le_mul_right _ h1)
    · have h4 := (T.M n).two_le
      have h5 : 4 * (T.M n).ℓ ≤ (T.M (n + 1)).ℓ := by
        refine le_trans ?_ h3
        calc 4 * (T.M n).ℓ ≤ 1 * (4 * (T.M n).ℓ ^ 2) := by nlinarith
          _ ≤ _ := Nat.mul_le_mul_right _ Nat.one_le_two_pow
      have h6 := Nat.mul_le_mul_left k h3
      have h7 := Nat.mul_le_mul_left (e₀ + k) h5
      have h8 : 2 ^ (n + 1) * (e + k * (4 * (T.M n).ℓ ^ 2)) * 2 =
          4 * (2 ^ n * e) + k * (2 ^ (n + 2) * (4 * (T.M n).ℓ ^ 2)) := by ring
      nlinarith

/-- The cover by the complements of the cylinders `[0], …, [k]` has entropy `0`. -/
theorem coverEntropy_cylinder (hk : 2 ≤ k) :
    coverEntropy (fun x : T.X.carrier => (1 : ℤ) +ᵥ x) (fun j => (cylinder T.X j)ᶜ) = 0 := by
  have hcov : ∀ x : T.X.carrier, ∃ j, x ∈ (cylinder T.X j)ᶜ := fun x => by
    have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne (x.1 0)
    exact ⟨j, fun h => hj (Eq.symm h)⟩
  have hℓ : Tendsto (fun n => (T.M n).ℓ) atTop atTop :=
    tendsto_atTop_mono (fun n => (T.lt_ℓ n).le) tendsto_id
  have hlim := (tendsto_coverEntropy hcov fun x : T.X.carrier => (1 : ℤ) +ᵥ x).comp hℓ
  refine tendsto_nhds_unique hlim ?_
  obtain ⟨C, hC⟩ := T.exists_card_types_le (by omega)
  have hℓR : Tendsto (fun n => ((T.M n).ℓ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hℓ
  have hup : Tendsto (fun n : ℕ => Real.log 8 / ((T.M n).ℓ : ℝ) +
      Real.log ((T.M n).ℓ : ℝ) / ((T.M n).ℓ : ℝ) + 2 * C * Real.log (k + 1) * (1 / 2) ^ n) atTop
      (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := Real.log 8)).div_atTop hℓR
    have h2 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hℓR
    have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * C * Real.log (k + 1))
    simpa using (h1.add h2).add h3
  refine squeeze_zero (fun n => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (fun n => ?_) hup
  obtain ⟨e, he, heC⟩ := hC n
  have h2 := (T.M n).two_le
  have hℓ0 : (0 : ℝ) < (T.M n).ℓ := by exact_mod_cast (by omega : 0 < (T.M n).ℓ)
  have hcount := T.coverCount_le_types n
  simp only [Function.comp_apply]
  set N := coverCount (fun x : T.X.carrier => (1 : ℤ) +ᵥ x) (fun j => (cylinder T.X j)ᶜ) (T.M n).ℓ
  set ℓ := (T.M n).ℓ
  have hlogk : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hNle : N ≤ 8 * ℓ * (k + 1) ^ (2 * e) := by
    calc N ≤ 4 * Nat.card (T.M n).Θ ^ 2 * (ℓ + 1) := hcount
      _ ≤ 4 * ((k + 1) ^ e) ^ 2 * (2 * ℓ) := by gcongr; omega
      _ = _ := by ring
  have hlogN : Real.log N ≤ Real.log 8 + Real.log ℓ + 2 * e * Real.log (k + 1) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have := Real.log_natCast_nonneg ℓ
      have := Real.log_nonneg (show (1 : ℝ) ≤ 8 by norm_num)
      positivity
    · have h3 : (N : ℝ) ≤ 8 * ℓ * (k + 1) ^ (2 * e) := by exact_mod_cast hNle
      refine (Real.log_le_log (by exact_mod_cast h0) h3).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hℓ0.ne',
        Real.log_pow]
      push_cast
      ring
  have heC' : (e : ℝ) ≤ C * ℓ * (1 / 2) ^ n := by
    have h3 : (2 : ℝ) ^ n * e ≤ C * ℓ := by exact_mod_cast heC
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  rw [div_le_iff₀ hℓ0]
  calc Real.log N ≤ _ := hlogN
    _ ≤ Real.log 8 + Real.log ℓ + 2 * (C * ℓ * (1 / 2) ^ n) * Real.log (k + 1) := by gcongr
    _ = _ := by field_simp

end Tower

/-! ### The theorem -/

/-- **Theorem.** For every `k ≥ 2` there are a minimal subshift `X` on the letters `0, 1, …, k` and
integers `1 ≤ a 0 < a 1 < ⋯` such that

1. every tuple in `X ^ k` is an IE-tuple, and `X` has UPE of order `k`,
2. for every `n` the sets `[0], σ^{-a n} [1], …, σ^{-k a n} [k]` have empty intersection,
3. `([0], …, [k])` does not have positive independence density, and `X` does not have UPE of order
   `k + 1`.

The sets `[j]` are open and nonempty. Minimality is stated for the action of `ℤ` and also in the
form that every forward orbit is dense. -/
theorem exists_minimal_subshift (k : ℕ) (hk : 2 ≤ k) :
    ∃ (X : Subshift (Fin (k + 1)) ℤ) (a : ℕ → ℕ),
      AddAction.IsMinimal ℤ X.carrier ∧
      (∀ x : X.carrier, Dense (Set.range fun n : ℕ => (n : ℤ) +ᵥ x)) ∧
      StrictMono a ∧ (∀ n, 1 ≤ a n) ∧
      (∀ j, IsOpen (cylinder X j) ∧ (cylinder X j).Nonempty) ∧
      (∀ x : Fin k → X.carrier, IsIETuple ℤ x) ∧
      HasUPE (fun x : X.carrier => (1 : ℤ) +ᵥ x) k ∧
      (∀ n, ⋂ i : Fin (k + 1), {x : X.carrier | ((i * a n : ℕ) : ℤ) +ᵥ x ∈ cylinder X i} = ∅) ∧
      ¬ HasPositiveIndependenceDensity ℤ (cylinder X) ∧
      ¬ HasUPE (fun x : X.carrier => (1 : ℤ) +ᵥ x) (k + 1) := by
  obtain ⟨T⟩ := exists_tower hk
  have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hne : ∀ x : T.X.carrier, ∃ j, x ∉ cylinder T.X j := fun x =>
    (exists_ne (x.1 0)).imp fun j hj h => hj (Eq.symm h)
  have h0 := T.coverEntropy_cylinder hk
  refine ⟨T.X, T.a, T.blockSystem.isMinimal, T.blockSystem.dense_forward_orbit, T.strictMono, T.pos,
    fun j => ⟨(isClopen_cylinder _ j).isOpen, T.nonempty_cylinder j⟩, T.isIETuple hk,
    hasUPE_of_isIETuple hk fun x _ => T.isIETuple hk x, fun n => ?_, fun h => ?_, fun h => ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => T.not_pattern x.2 n 0 fun i => ?_
    have h1 : (((i * T.a n : ℕ) : ℤ) +ᵥ x).1 0 = i := Set.mem_iInter.1 hx i
    have h2 : (0 : ℤ) + i * T.a n = (i * T.a n : ℕ) + 0 := by push_cast; ring
    rw [h2]
    exact h1
  · exact (coverEntropy_pos_of_independent hne h).ne' h0
  · refine (h (fun j => (cylinder T.X j)ᶜ) (fun j => (isClopen_cylinder _ j).isClosed.isOpen_compl)
      (fun j hd => ?_) hne).ne' h0
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ (isClopen_cylinder _ j).isOpen
      (T.nonempty_cylinder j)
    exact hx' hx

/-- The end of Section 6: when `([0], …, [k])` does not have positive independence density, no tuple
with one point in each of the sets `[0], …, [k]` is an IE-tuple. -/
theorem not_isIETuple_of_mem_cylinder {X : Subshift (Fin (k + 1)) ℤ}
    (hX : ¬ HasPositiveIndependenceDensity ℤ (cylinder X)) {x : Fin (k + 1) → X.carrier}
    (hx : ∀ j, x j ∈ cylinder X j) : ¬ IsIETuple ℤ x := fun h =>
  hX (h _ fun j => (isClopen_cylinder X j).isOpen.mem_nhds (hx j))

/-- For minimal systems, UPE of order `k ≥ 2` does not imply UPE of order `k + 1`. The system is a
homeomorphism of a compact metrizable space all of whose forward orbits are dense. -/
theorem exists_minimal_hasUPE_not_succ (k : ℕ) (hk : 2 ≤ k) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      (∀ x, Dense (Set.range fun n : ℕ => T^[n] x)) ∧ HasUPE T k ∧ ¬ HasUPE T (k + 1) := by
  obtain ⟨X, a, -, hd, -, -, hc, -, hU, -, -, hU'⟩ := exists_minimal_subshift k hk
  refine ⟨X.carrier, inferInstance, isCompact_iff_compactSpace.1 X.isClosed.isCompact,
    inferInstance, (hc 0).2.to_type, Homeomorph.vadd (1 : ℤ), fun x => ?_, hU, hU'⟩
  have h : ∀ n : ℕ, (Homeomorph.vadd (1 : ℤ) : X.carrier ≃ₜ X.carrier)^[n] x = (n : ℤ) +ᵥ x :=
    fun n => iterate_one_vadd n x
  simpa only [h] using hd x

/-- **Problem 7.4 of Zhang and Zhou has a negative answer**, already for homeomorphisms of compact
metrizable spaces: a minimal system with UPE of order two need not satisfy
`U₀ ∩ T⁻ᵃ U₁ ∩ T⁻⁽ᵃ⁺ᵇ⁾ U₂ ≠ ∅` for all nonempty open sets and all sufficiently large `a, b`. -/
theorem problem_7_4_false :
    ¬ ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
        [Nonempty X] (T : X ≃ₜ X), (∀ x, Dense (Set.range fun n : ℕ => T^[n] x)) → HasUPE T 2 →
        ∀ U₀ U₁ U₂ : Set X, IsOpen U₀ → IsOpen U₁ → IsOpen U₂ →
          U₀.Nonempty → U₁.Nonempty → U₂.Nonempty →
          ∃ N : ℕ, 1 ≤ N ∧ ∀ a ≥ N, ∀ b ≥ N,
            (U₀ ∩ T^[a] ⁻¹' U₁ ∩ T^[a + b] ⁻¹' U₂).Nonempty := by
  intro h
  obtain ⟨X, a, -, hd, ha, -, hc, -, hU, hemp, -, -⟩ := exists_minimal_subshift 2 le_rfl
  have : CompactSpace X.carrier := isCompact_iff_compactSpace.1 X.isClosed.isCompact
  have : Nonempty X.carrier := (hc 0).2.to_type
  have hT : ∀ (n : ℕ) (x : X.carrier),
      (Homeomorph.vadd (1 : ℤ) : X.carrier ≃ₜ X.carrier)^[n] x = (n : ℤ) +ᵥ x :=
    fun n x => iterate_one_vadd n x
  obtain ⟨N, -, hN⟩ := h X.carrier (Homeomorph.vadd (1 : ℤ))
    (fun x => by simpa only [hT] using hd x) hU _ _ _ (hc 0).1 (hc 1).1 (hc 2).1
    (hc 0).2 (hc 1).2 (hc 2).2
  obtain ⟨x, ⟨h0, h1⟩, h2⟩ := hN (a N) ha.le_apply (a N) ha.le_apply
  rw [Set.mem_preimage, hT] at h1 h2
  refine Set.eq_empty_iff_forall_notMem.1 (hemp N) x (Set.mem_iInter.2 fun i => ?_)
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa [two_mul] using h2

open Filter Topology SymbolicDynamics.FullShift IndependentPairsMinimal

/-- UPE of order `s` implies UPE of every smaller order `r ≥ 1`. -/
theorem HasUPE.mono {X : Type*} [TopologicalSpace X] {T : X → X} {r s : ℕ} (h : HasUPE T s)
    (hr : 0 < r) (hrs : r ≤ s) : HasUPE T r := by
  intro V hVo hVd hV
  let g : Fin s → Fin r := fun j => ⟨min j (r - 1), by omega⟩
  have hg : ∀ i : Fin r, g (i.castLE hrs) = i := fun i => Fin.ext (by simp [g]; omega)
  refine (h (fun j => V (g j)) (fun j => hVo _) (fun j => hVd _) fun x => ?_).trans_le
    (coverEntropy_mono hV (Fin.castLE hrs) fun i => by rw [hg])
  obtain ⟨i, hi⟩ := hV x
  exact ⟨i.castLE hrs, by rwa [hg]⟩

/-- For every `k ≥ 2` there is a minimal homeomorphism of a compact metrizable space that has UPE of
the orders `1, …, k` and of no larger order. -/
theorem exists_minimal_hasUPE_iff_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      (∀ x, Dense (Set.range fun n : ℕ => T^[n] x)) ∧ ∀ r, 0 < r → (HasUPE T r ↔ r ≤ k) := by
  obtain ⟨X, i₁, i₂, i₃, i₄, T, hT, h, h'⟩ := exists_minimal_hasUPE_not_succ k hk
  refine ⟨X, i₁, i₂, i₃, i₄, T, hT, fun r hr => ⟨fun hU => ?_, fun hrk => h.mono hr hrk⟩⟩
  by_contra hcon
  exact h' (hU.mono (by omega) (by omega))

/-- Every finite cover has entropy `0` for the identity map. -/
theorem coverEntropy_id {X ι : Type*} [Finite ι] {V : ι → Set X} (hV : ∀ x, ∃ i, x ∈ V i) :
    coverEntropy id V = 0 := by
  classical
  have := Fintype.ofFinite ι
  refine tendsto_nhds_unique (tendsto_coverEntropy hV id) (squeeze_zero
    (fun n => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
    ((tendsto_const_nhds (x := Real.log (Fintype.card ι))).div_atTop
      tendsto_natCast_atTop_atTop))
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h : coverCount id V n ≤ Fintype.card ι :=
    (coverCount_le (S := Finset.univ.image fun (i : ι) (_ : Fin n) => i) fun x => by
      obtain ⟨i, hi⟩ := hV x
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun j => by simpa using hi⟩).trans
      Finset.card_image_le
  rcases Nat.eq_zero_or_pos (coverCount id V n) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)

/-- Lemma 2 of the written proof with its constant: if arbitrarily long intervals of `K` integers
contain independence sets with at least `d * K` elements, then every nonempty finite set `F` of
integers contains an independence set with at least `d * |F|` elements. -/
theorem exists_independenceSet_of_intervals {X ι : Type*} [AddAction ℤ X] {U : ι → Set X}
    {d : ℝ}
    (h : ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : ℤ, ∃ J : Finset ℤ, J ⊆ Finset.Ico a (a + K) ∧
      IsIndependenceSet U (J : Set ℤ) ∧ d * K ≤ J.card) :
    ∀ F : Finset ℤ, F.Nonempty →
      ∃ J ⊆ F, IsIndependenceSet U (J : Set ℤ) ∧ d * F.card ≤ J.card := by
  classical
  intro F hF
  by_contra hcon
  push Not at hcon
  -- the largest size of an independence set in `F`
  let S : Finset (Finset ℤ) := F.powerset.filter fun J : Finset ℤ => IsIndependenceSet U (J : Set ℤ)
  have hS : S.Nonempty := ⟨∅, by simp [S, isIndependenceSet_empty]⟩
  obtain ⟨J₀, hJ₀, hmax⟩ := S.exists_max_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset, and_imp] at hJ₀ hmax
  have h0 := hcon J₀ hJ₀.1 hJ₀.2
  set m₀ : ℝ := ((J₀.card : ℕ) : ℝ) with hm₀
  set R : ℕ := F.sup Int.natAbs with hR
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * R * m₀ / (d * F.card - m₀))
  obtain ⟨K, hK, a, J, hJa, hJ, hc⟩ := h K₀
  have hpos : 0 < d * F.card - m₀ := by linarith
  -- double counting
  set I : Finset ℤ := Finset.Ico (a - R) (a + K + R) with hI
  have hcount : ∑ g ∈ I, (F.filter fun f => f + g ∈ J).card = F.card * J.card := by
    calc ∑ g ∈ I, (F.filter fun f => f + g ∈ J).card
        = ∑ f ∈ F, (I.filter fun g => f + g ∈ J).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ _f ∈ F, J.card := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hfR : f.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hf
          refine Finset.card_bij (fun g _ => f + g) (fun g hg => (Finset.mem_filter.1 hg).2)
            (fun g _ g' _ hgg => by simpa using hgg) fun j hj => ?_
          have := Finset.mem_Ico.1 (hJa hj)
          refine ⟨j - f, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, by simpa⟩,
            by simp⟩
      _ = F.card * J.card := by simp
  have hle : ∀ g ∈ I, (F.filter fun f => f + g ∈ J).card ≤ J₀.card := by
    intro g _
    refine hmax _ (Finset.filter_subset _ _) (hJ.translate g fun s hs => ?_)
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
  have hsum := Finset.sum_le_card_nsmul I _ _ hle
  have hIc : I.card = K + 2 * R := by rw [hI, Int.card_Ico]; omega
  rw [hcount, hIc, smul_eq_mul] at hsum
  have hsum' : (F.card : ℝ) * J.card ≤ (K + 2 * R) * m₀ := by
    rw [hm₀]; exact_mod_cast hsum
  rw [div_lt_iff₀ hpos] at hK₀
  have hKK : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (F.card : ℝ) * (d * K) ≤ F.card * J.card :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : (K₀ : ℝ) * (d * F.card - m₀) ≤ K * (d * F.card - m₀) :=
    mul_le_mul_of_nonneg_right hKK hpos.le
  nlinarith

end UpeHigherMixing
