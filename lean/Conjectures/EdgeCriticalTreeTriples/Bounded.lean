import Conjectures.EdgeCriticalTreeTriples.Classes

/-!
# The cost of the exceptional vertices
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj]
  {M t : ℕ}

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of heavy pairs of `x` with the members of `W`. -/
def hW (H : Finset (Finset V)) (M : ℕ) (W : Finset V) (x : V) : ℕ := #{w ∈ W | Hv H M x w}

/-- The triples at an exceptional vertex with one vertex in `W` and one in `Y`. -/
lemma sum_mixed_le {H : Finset (Finset V)} (M : ℕ) (W Y : Finset V) (x : V) :
    ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} ≤
        (#W - 1) * #{y ∈ Y | (x, y) ∈ oShadow H} + #{y ∈ Y | (x, y) ∈ full H W} ∧
      ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} ≤
        hW H M W x * #{y ∈ Y | (x, y) ∈ oShadow H} + #W * M := by
  have hsub : ∀ w, ({y ∈ Y | {x, w, y} ∈ H} : Finset V) ⊆ {y ∈ Y | (x, y) ∈ oShadow H} := by
    intro w y hy
    obtain ⟨hy, h⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨hy, mem_oShadow.2 ⟨w, by rwa [Finset.pair_comm]⟩⟩
  constructor
  · have h1 := sum_card_le_union_inter W {y ∈ Y | (x, y) ∈ oShadow H}
      (fun w => ({y ∈ Y | {x, w, y} ∈ H} : Finset V)) fun w _ => hsub w
    refine h1.trans (Nat.add_le_add_left (card_le_card fun y hy => ?_) _)
    obtain ⟨hy, h⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨(mem_filter.1 hy).1, mem_full.2 fun w hw => ?_⟩
    rw [Finset.pair_comm]; exact (mem_filter.1 (h w hw)).2
  · calc ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H}
        ≤ ∑ w ∈ W, ((if Hv H M x w then #{y ∈ Y | (x, y) ∈ oShadow H} else 0) + M) := by
          refine sum_le_sum fun w _ => ?_
          split_ifs with h
          · exact (card_le_card (hsub w)).trans (Nat.le_add_right _ _)
          · rw [zero_add]
            refine (card_le_card fun y hy => ?_).trans (not_le.1 h).le
            simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2
      _ = _ := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]; rfl

/-- The hypotheses on the position of `W` and `Y`: the graph of pairs completed by all of `W` has
about `c n` partners at the vertices of `Y`, and no exceptional vertex sees more than that. -/
structure Position (H : Finset (Finset V)) (M : ℕ) (W Y : Finset V) (d : ℕ) (c ε ε₁ : ℝ) :
    Prop where
  dom : Dominated H M W Y d
  two : (∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} : ℕ) ≤ #W * c * (#Y : ℝ) ^ 2
  cap : ∀ x ∈ (W ∪ Y)ᶜ, (#{y ∈ Y | (x, y) ∈ oShadow H} : ℝ) ≤ (c + ε₁) * Fintype.card V
  low : ∀ x ∈ (W ∪ Y)ᶜ, (#{y ∈ Y | (x, y) ∈ full H W} : ℝ) ≤ (c - ε) * Fintype.card V

end

/-- The inequality between real numbers behind `count_core`. -/
lemma count_arith {b σ N τ y m C k c ε ε₁ g i h a₁ a₂ a₃ a₄ : ℝ} (hσ : 0 ≤ σ) (hy : 0 ≤ y)
    (hm : 0 ≤ m) (hC : 0 ≤ C) (hk : 0 ≤ k) (hτ : 1 ≤ τ) (hσb : σ ≤ b) (hbN : b ≤ N)
    (hyN : y ≤ N - b) (hgi : 2 * g + i ≤ 2 * τ) (hc : c ≤ 1) (hεc : ε ≤ c) (hε : 0 < ε)
    (hε₁ : 0 < ε₁) (hε₁t : 8 * τ * ε₁ ≤ ε)
    (h1 : 2 * h ≤ 2 * (τ * τ * N) + a₁ + 2 * a₂ + 2 * (τ * b * b) + a₃ + 2 * a₄)
    (h2 : a₄ ≤ k * k * N + b * b * m)
    (h3 : a₂ ≤ σ * ((g - 1) * (c + ε₁) * N + τ * m) +
      (b - σ) * ((τ - 1) * (c + ε₁) * N + (c - ε) * N))
    (h4 : a₁ ≤ τ * c * y ^ 2) (h5 : a₃ ≤ (i * (c + ε₁) + ε / 2) * σ * N + C * (N + b ^ 2)) :
    h ≤ τ * c / 2 * N ^ 2 - ε / 2 * b * N + (C + (τ * τ + τ * m + τ + k * k + m)) *
      (N + b ^ 2) := by
  have hb : 0 ≤ b := hσ.trans hσb
  have hN : 0 ≤ N := hb.trans hbN
  have hτ0 : 0 < τ := by linarith
  have hc0 : 0 < c := by linarith
  have q1 : τ * c * y ^ 2 ≤ τ * c * (N - b) ^ 2 := by gcongr
  have q2 : 0 ≤ σ * N := by positivity
  have q3 : (2 * g + i) * ((c + ε₁) * (σ * N)) ≤ 2 * τ * ((c + ε₁) * (σ * N)) := by gcongr
  have q4 : 8 * τ * ε₁ * (σ * N) ≤ ε * (σ * N) := by gcongr
  have q5 : 0 ≤ (b - σ) * N := mul_nonneg (by linarith) hN
  have q6 : 8 * τ * ε₁ * ((b - σ) * N) ≤ ε * ((b - σ) * N) := by gcongr
  have q7 : 0 ≤ ε₁ * ((b - σ) * N) := by positivity
  have q8 : 0 ≤ ε₁ * (σ * N) := by positivity
  have q9 : ε * (σ * N) ≤ c * (σ * N) := by gcongr
  have q10 : τ * m * σ ≤ τ * m * N := by gcongr; linarith
  have q11 : c * (τ * b ^ 2) ≤ 1 * (τ * b ^ 2) := by gcongr
  have q12 : 0 ≤ m * N := by positivity
  have q13 : 0 ≤ k * k * b ^ 2 := by positivity
  have q14 : 1 * (τ * b ^ 2) ≤ τ * (τ * b ^ 2) := by gcongr
  have q15 : 0 ≤ τ * m * b ^ 2 := by positivity
  have q16 : 0 ≤ τ * N := by positivity
  have q17 : 0 ≤ C * N := by positivity
  have q18 : 0 ≤ C * b ^ 2 := by positivity
  have q19 : 0 ≤ ε * (σ * N) := by positivity
  have q20 : 0 ≤ ε * ((b - σ) * N) := by positivity
  have q21 : 0 ≤ τ * b ^ 2 := by positivity
  linarith

omit [DecidableRel T.Adj] in
/-- The arithmetic of the count.  Here `g` bounds the number of heavy pairs with `W` of a vertex
that lies in a triple with a member of `Y` off `W`. -/
theorem count_core {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} (hT : T.IsTree)
    (hfree : ExpansionFree T H) (hM : Big α M) (ht : 1 ≤ t) {W Y : Finset V} (hWt : #W = t) {d : ℕ}
    {c ε ε₁ : ℝ} (hc : c ≤ 1) (hεc : ε ≤ c) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₁t : 8 * t * ε₁ ≤ ε)
    (P : Position H M W Y d c ε ε₁) (g i C₀ : ℕ) (hgi : 2 * g + i ≤ 2 * t)
    (hoff : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → hW H M W x < g)
    (hsum : ((∑ y ∈ Y, ∑ x ∈ (W ∪ Y)ᶜ, #{z ∈ (W ∪ Y)ᶜ | {x, z, y} ∈ H} : ℕ) : ℝ) ≤
      (i * (c + ε₁) + ε / 2) * #{x ∈ (W ∪ Y)ᶜ | hW H M W x < g} * Fintype.card V +
        C₀ * (Fintype.card V + (#(W ∪ Y)ᶜ : ℝ) ^ 2)) :
    (#H : ℝ) ≤ t * c / 2 * (Fintype.card V : ℝ) ^ 2 - ε / 2 * #(W ∪ Y)ᶜ * Fintype.card V +
      (C₀ + (t * t + t * M + t + Fintype.card α * Fintype.card α + M) : ℕ) *
        (Fintype.card V + (#(W ∪ Y)ᶜ : ℝ) ^ 2) := by
  set B := (W ∪ Y)ᶜ with hB
  set n := Fintype.card V
  have hdis : Disjoint W Y := disjoint_right.2 P.dom.notMem
  have hcard : #W + #Y + #B = n := by
    rw [← card_union_of_disjoint hdis, add_comm]; exact card_compl_add_card _
  have hp : ∀ v, v ∈ W ∨ v ∈ Y ∨ v ∈ B := by
    intro v; simp only [hB, mem_compl, mem_union]; tauto
  have hYW : ∀ y ∈ Y, hW H M W y = t := by
    intro y hy
    rw [hW, filter_true_of_mem fun w hw => P.dom.heavy y hy w hw, hWt]
  have hoff' : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → x ∈ B ∧ z ∈ B := by
    intro x z y h hy hx hz
    have h1 := hoff x z y h hy hx hz
    have h2 := hoff z x y (by rwa [Finset.insert_comm]) hy hz hx
    constructor
    · refine ((hp x).resolve_left hx).resolve_left fun hxY => ?_
      rw [hYW x hxY] at h1; omega
    · refine ((hp z).resolve_left hz).resolve_left fun hzY => ?_
      rw [hYW z hzY] at h2; omega
  have h1 := card_le_classes hfree.1 W Y B hp hoff'
  have h2 := card_inside_le hT hfree hM B
  set s := #{x ∈ B | hW H M W x < g}
  have hsB : s + #{x ∈ B | ¬ hW H M W x < g} = #B := card_filter_add_card_filter_not _
  -- the mixed triples
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hcε : 0 < c + ε₁ := by linarith
  have h3 : ((∑ x ∈ B, ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} : ℕ) : ℝ) ≤
      s * ((g - 1) * (c + ε₁) * n + t * M) + (#B - s) * ((t - 1) * (c + ε₁) * n + (c - ε) * n) := by
    rw [← sum_filter_add_sum_filter_not B fun x => hW H M W x < g, Nat.cast_add]
    refine add_le_add ?_ ?_
    · rw [Nat.cast_sum, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      obtain ⟨hxB, hxg⟩ := mem_filter.1 hx
      have a1 := (sum_mixed_le (H := H) M W Y x).2
      have a2 : ((∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} : ℕ) : ℝ) ≤
          hW H M W x * #{y ∈ Y | (x, y) ∈ oShadow H} + t * M := by
        rw [← hWt]; exact_mod_cast a1
      have a3 : (hW H M W x : ℝ) ≤ g - 1 := by
        have : (hW H M W x + 1 : ℝ) ≤ g := by exact_mod_cast hxg
        linarith
      have a4 : (hW H M W x : ℝ) * #{y ∈ Y | (x, y) ∈ oShadow H} ≤ (g - 1) * ((c + ε₁) * n) :=
        mul_le_mul a3 (P.cap x hxB) (by positivity) (le_trans (by positivity) a3)
      linarith
    · have e : ((#{x ∈ B | ¬ hW H M W x < g} : ℕ) : ℝ) = #B - s := by
        rw [← hsB]; push_cast; ring
      rw [← e, Nat.cast_sum, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      have hxB := (mem_filter.1 hx).1
      have a1 := (sum_mixed_le (H := H) M W Y x).1
      have a0 : ((#W - 1 : ℕ) : ℝ) = t - 1 := by rw [hWt, Nat.cast_sub ht, Nat.cast_one]
      have a2 : ((∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} : ℕ) : ℝ) ≤
          (t - 1) * #{y ∈ Y | (x, y) ∈ oShadow H} + #{y ∈ Y | (x, y) ∈ full H W} := by
        rw [← a0]; exact_mod_cast a1
      have a3 : (0 : ℝ) ≤ t - 1 := by rw [← a0]; positivity
      have a4 := mul_le_mul_of_nonneg_left (P.cap x hxB) a3
      have a5 := P.low x hxB
      linarith
  have h4 := P.two
  rw [hWt] at h1 h4
  have h1' : (2 * #H : ℝ) ≤ 2 * (t * t * n) + (∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} : ℕ) +
      2 * (∑ x ∈ B, ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} : ℕ) + 2 * (t * #B * #B) +
      (∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} : ℕ) + 2 * #{h ∈ H | h ⊆ B} := by
    exact_mod_cast h1
  have h2' : (#{h ∈ H | h ⊆ B} : ℝ) ≤ Fintype.card α * Fintype.card α * n + #B * #B * M := by
    exact_mod_cast h2
  have hτ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hσb : (s : ℝ) ≤ #B := by exact_mod_cast (by omega : s ≤ #B)
  have hbN : (#B : ℝ) ≤ n := by exact_mod_cast (by omega : #B ≤ n)
  have hY : (#Y : ℝ) ≤ n - #B := by
    have h5 : (#W + #Y + #B : ℝ) = n := by exact_mod_cast hcard
    have h6 : (0 : ℝ) ≤ #W := by positivity
    linarith
  have hgi' : 2 * (g : ℝ) + i ≤ 2 * t := by exact_mod_cast hgi
  have h5 := count_arith (by positivity : (0 : ℝ) ≤ s) (by positivity : (0 : ℝ) ≤ #Y)
    (by positivity : (0 : ℝ) ≤ M) (by positivity : (0 : ℝ) ≤ C₀)
    (by positivity : (0 : ℝ) ≤ Fintype.card α) hτ hσb hbN hY hgi' hc hεc hε hε₁ hε₁t h1' h2' h3
    h4 hsum
  push_cast; linarith

omit [Fintype α] [DecidableEq α] [DecidableRel T.Adj] in
lemma sum_card_filter_comm {V : Type*} [DecidableEq V] (A B : Finset V) (P : V → V → Prop)
    [∀ x y, Decidable (P x y)] :
    ∑ y ∈ A, #{x ∈ B | P x y} = ∑ x ∈ B, #{y ∈ A | P x y} := by
  simp only [card_filter]; exact sum_comm

/-- The triples with one vertex in `Y` and none in `W`, bounded with the forest lemma. -/
theorem TreeData.exceptional_sum (D : TreeData T t) (hM : Big α M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      ExpansionFree T H → ∀ W Y : Finset V, #W = t →
      Dominated H M W Y (2 * Fintype.card α + 4) → ∀ (g : ℕ) (U : ℝ),
      (∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → hW H M W x < g) →
      (∀ x ∈ (W ∪ Y)ᶜ, (#{y ∈ Y | (x, y) ∈ oShadow H} : ℝ) ≤ U) →
      ((∑ y ∈ Y, ∑ x ∈ (W ∪ Y)ᶜ, #{z ∈ (W ∪ Y)ᶜ | {x, z, y} ∈ H} : ℕ) : ℝ) ≤
        #D.I * (#{x ∈ (W ∪ Y)ᶜ | hW H M W x < g} * U) +
          δ * #{x ∈ (W ∪ Y)ᶜ | hW H M W x < g} * Fintype.card V +
          C₀ * (Fintype.card V + (#(W ∪ Y)ᶜ : ℝ) ^ 2) := by
  classical
  obtain ⟨C, hC⟩ := D.forest_sum.{u} hM (Fintype.card α) δ hδ
  set k := Fintype.card α with hk
  refine ⟨C + (2 * k + 4), fun V _ _ H hfree W Y hW' hY g U hoff hcap => ?_⟩
  set B := (W ∪ Y)ᶜ with hB
  set n := Fintype.card V
  set Z := {x ∈ B | hW H M W x < g}
  have hBn : ∀ x ∈ B, x ∉ W ∧ x ∉ Y := by
    intro x hx; simpa [hB] using hx
  let N : V → Finset V := fun x => {z ∈ B | x ∈ B ∧ 2 * k + 4 ≤ #{y ∈ Y | {x, z, y} ∈ H}}
  have hNsym : ∀ x z, z ∈ N x → x ∈ N z := by
    intro x z h
    simp only [N, mem_filter] at h ⊢
    refine ⟨h.2.1, h.1, ?_⟩
    have e : ∀ y, ({z, x, y} : Finset V) = {x, z, y} := fun y => Finset.insert_comm _ _ _
    simp only [e]; exact h.2.2
  have hNZ : ∀ x z, z ∈ N x → x ∈ Z := by
    intro x z h
    simp only [N, mem_filter] at h
    obtain ⟨y, hy⟩ := card_pos.1 (lt_of_lt_of_le (by omega) h.2.2)
    obtain ⟨hy, hxy⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h.2.1, hoff x z y hxy hy (hBn x h.2.1).1 (hBn z h.1).1⟩
  have hNk : ∀ x, #(N x) ≤ k := by
    intro x
    by_contra! hcon
    obtain ⟨z, hz⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hcon)
    have hx := (mem_filter.1 (hNZ x z hz)).1
    refine hfree.2 (D.of_large_partners hM hW' hY (hBn x hx).1 (hBn x hx).2 (N x) hcon.le ?_ ?_)
    · intro p hp
      have hp' := mem_filter.1 hp
      refine ⟨(hBn p hp'.1).1, (hBn p hp'.1).2, ?_⟩
      rintro rfl
      obtain ⟨y, hy⟩ := card_pos.1 (lt_of_lt_of_le (by omega) hp'.2.2)
      exact (triple_ne hfree.1 (mem_filter.1 hy).2).1 rfl
    · exact fun p hp => (mem_filter.1 hp).2.2
  let G : V → V → Finset V := fun y x => if y ∈ Y then {z ∈ N x | {x, z, y} ∈ H} else ∅
  have hGmem : ∀ y x z, z ∈ G y x ↔ y ∈ Y ∧ z ∈ N x ∧ {x, z, y} ∈ H := by
    intro y x z
    by_cases h : y ∈ Y <;> simp [G, h]
  have hG : LinkFam H N G := by
    refine ⟨hNsym, ?_, fun y x z h => ((hGmem y x z).1 h).2⟩
    intro y x z h
    rw [hGmem] at h ⊢
    exact ⟨h.1, hNsym _ _ h.2.1, by rw [Finset.insert_comm]; exact h.2.2⟩
  have h1 := hC V H hfree N G hG hNk Z fun y x ⟨z, hz⟩ => hNZ x z ((hGmem y x z).1 hz).2.1
  -- the supports
  have h2 : ((∑ y, #{x | (G y x).Nonempty} : ℕ) : ℝ) ≤ #Z * U := by
    rw [sum_card_filter_comm univ univ fun x y => (G y x).Nonempty]
    have h3 : ∑ x, #{y | (G y x).Nonempty} ≤ ∑ x ∈ Z, #{y ∈ Y | (x, y) ∈ oShadow H} := by
      rw [← sum_subset (subset_univ Z)]
      · refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
        obtain ⟨z, hz⟩ := (mem_filter.1 hy).2
        have := (hGmem y x z).1 hz
        exact mem_filter.2 ⟨this.1, mem_oShadow.2 ⟨z, by rw [Finset.pair_comm]; exact this.2.2⟩⟩
      · intro x _ hx
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro y - ⟨z, hz⟩
        exact hx (hNZ x z ((hGmem y x z).1 hz).2.1)
    refine (Nat.cast_le.2 h3).trans ?_
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => hcap x (mem_filter.1 hx).1
  -- the pairs with few completions
  have h4 : ∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} ≤
      ∑ y, ∑ x, #(G y x) + #B * #B * (2 * k + 4) := by
    have e1 : ∀ y ∈ Y, ∀ x, #{z ∈ B | {x, z, y} ∈ H} ≤
        #(G y x) + #{z ∈ B | {x, z, y} ∈ H ∧ z ∉ N x} := by
      intro y hy x
      refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
      obtain ⟨hz, h⟩ := mem_filter.1 hz
      by_cases hN : z ∈ N x
      · exact mem_union_left _ ((hGmem y x z).2 ⟨hy, hN, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hz, h, hN⟩)
    calc ∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H}
        ≤ ∑ y ∈ Y, ∑ x ∈ B, (#(G y x) + #{z ∈ B | {x, z, y} ∈ H ∧ z ∉ N x}) :=
          sum_le_sum fun y hy => sum_le_sum fun x _ => e1 y hy x
      _ = ∑ y ∈ Y, ∑ x ∈ B, #(G y x) +
            ∑ x ∈ B, ∑ z ∈ B, #{y ∈ Y | {x, z, y} ∈ H ∧ z ∉ N x} := by
          simp only [sum_add_distrib]
          congr 1
          rw [sum_comm]
          exact sum_congr rfl fun x _ =>
            sum_card_filter_comm Y B fun z y => {x, z, y} ∈ H ∧ z ∉ N x
      _ ≤ _ := by
          refine Nat.add_le_add ?_ ?_
          · exact (sum_le_sum fun y _ => sum_le_sum_of_subset (subset_univ _)).trans
              (sum_le_sum_of_subset (subset_univ _))
          · calc _ ≤ ∑ x ∈ B, ∑ z ∈ B, (2 * k + 4) := by
                  refine sum_le_sum fun x hx => sum_le_sum fun z hz => ?_
                  by_cases hN : z ∈ N x
                  · simp [hN]
                  · refine (card_le_card (t := {y ∈ Y | {x, z, y} ∈ H}) fun y hy => ?_).trans ?_
                    · simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩
                    · by_contra! hcon
                      exact hN (mem_filter.2 ⟨hz, hx, hcon.le⟩)
              _ = _ := by simp [mul_assoc]
  have h4' : ((∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} : ℕ) : ℝ) ≤
      (∑ y, ∑ x, #(G y x) : ℕ) + #B * #B * (2 * k + 4) := by exact_mod_cast h4
  have h5 : (#D.I : ℝ) * (∑ y, #{x | (G y x).Nonempty} : ℕ) ≤ #D.I * (#Z * U) := by gcongr
  have h6 : (0 : ℝ) ≤ C * (#B : ℝ) ^ 2 := by positivity
  have h7 : (0 : ℝ) ≤ (2 * k + 4) * (n : ℝ) := by positivity
  push_cast at h1 h4' h5 ⊢
  linarith

/-- **The exceptional vertices are expensive.** For a tree with a critical edge every vertex
outside `W ∪ Y` costs a fixed positive multiple of `n`, up to an error linear in `n` and quadratic
in the number of these vertices. -/
theorem exceptional_cost (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) (hM : Big α M)
    {c ε : ℝ} (hc : c ≤ 1) (hεc : ε ≤ c) (hε : 0 < ε) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ C : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (H : Finset (Finset V)), ExpansionFree T H → ∀ W Y : Finset V, #W = t →
      Position H M W Y (2 * Fintype.card α + 4) c ε ε₁ →
      (#H : ℝ) ≤ t * c / 2 * (Fintype.card V : ℝ) ^ 2 - ε / 2 * #(W ∪ Y)ᶜ * Fintype.card V +
        C * (Fintype.card V + (#(W ∪ Y)ᶜ : ℝ) ^ 2) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hε₁t : 8 * t * (ε / (8 * t)) ≤ ε := by
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨ε / (8 * t), by positivity, ?_⟩
  rcases critical_cases hT ht hτ hσ he with ⟨D, hr⟩ | ⟨I, x, z, hI, hIt, hx, hz, hxz, hxI, hcov⟩
  · obtain ⟨C₀, hC₀⟩ := D.exceptional_sum.{u} hM (ε / 2) (by positivity)
    refine ⟨C₀ + (t * t + t * M + t + Fintype.card α * Fintype.card α + M),
      fun V _ _ H hfree W Y hWt P => ?_⟩
    -- an end of a matching edge with the smallest demand
    obtain ⟨x₁, hx₁, hmin⟩ := exists_min_image ({x | x ∉ D.I ∧ D.mate x ≠ x} : Finset α)
      (fun x => #(D.dg x)) (by
        obtain ⟨e, he, -⟩ := TreeData.exists_order D.u
        have h1 := D.heads_card e he
        obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_eq hr h1.symm)
        have hx' : x ∈ D.heads e := hx
        exact ⟨x, by simpa using ⟨(TreeData.mem_heads.1 hx').1, TreeData.mate_ne hx'⟩⟩)
    simp only [mem_filter, mem_univ, true_and] at hx₁ hmin
    have hgi : 2 * #(D.dg x₁) + #D.I ≤ 2 * t := by
      have h1 := D.dg_mate_card_le hx₁
      have h2 := hmin (D.mate x₁) ⟨D.mate_notMem _ hx₁.1, by
        rw [D.mate_mate _ hx₁.1]; exact hx₁.2.symm⟩
      have h3 := D.card_eq
      omega
    have hoff : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → hW H M W x < #(D.dg x₁) := by
      intro x z y h hy hx hz
      by_contra! hcon
      exact hfree.2 (D.of_offCover hM hWt P.dom hx₁.1 hx₁.2 hfree.1 h hx hz (P.dom.notMem y hy)
        (P.dom.heavy y hy) hcon)
    refine count_core hT hfree hM ht hWt hc hεc hε (by positivity) hε₁t P _ #D.I C₀ hgi hoff ?_
    have h1 := hC₀ V H hfree W Y hWt P.dom _ _ hoff P.cap
    linarith
  · refine ⟨0 + (t * t + t * M + t + Fintype.card α * Fintype.card α + M),
      fun V _ _ H hfree W Y hWt P => ?_⟩
    have hno : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → False := by
      intro a b y h hy ha hb
      exact hfree.2 (of_offCover_leaf hM hI hIt hx hz hxz hxI hcov hWt P.dom hfree.1 h ha hb
        (P.dom.notMem y hy) (P.dom.heavy y hy))
    refine count_core hT hfree hM ht hWt hc hεc hε (by positivity) hε₁t P 0 0 0 (by omega)
      (fun x z y h hy hx hz => (hno x z y h hy hx hz).elim) ?_
    have h1 : ∑ y ∈ Y, ∑ x ∈ (W ∪ Y)ᶜ, #{z ∈ (W ∪ Y)ᶜ | {x, z, y} ∈ H} = 0 := by
      refine sum_eq_zero fun y hy => sum_eq_zero fun x hx => ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z hz h
      simp only [mem_compl, mem_union, not_or] at hx hz
      exact hno x z y h hy hx.1 hz.1
    rw [h1]; simp

end EdgeCriticalTreeTriples
