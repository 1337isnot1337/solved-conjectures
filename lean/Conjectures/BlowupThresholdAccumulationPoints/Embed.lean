import Conjectures.BlowupThresholdAccumulationPoints.Objects
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Step 2 of the upper bound: the embedding

A graph with `K = m(k-1)+1` pairwise disjoint objects contains `H m k`. All new vertices are found
by one greedy choice.
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph Finset

/-- The assembly of `H m k` from its pieces. -/
lemma assemble {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    (u : Fin (m - 1) × Fin (2 * K m k + 1) → V) (f : Fin k → Bool → V)
    (q : Fin ((m - 1) * (k - 1)) → Fin (m + 1) → V)
    (hu : Function.Injective u) (huu : ∀ p p', p.1 ≠ p'.1 → G.Adj (u p) (u p'))
    (hf : ∀ j, G.Adj (f j false) (f j true)) (hfd : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b)
    (huf : ∀ p j b, G.Adj (u p) (f j b)) (hq : ∀ i x y, x ≠ y → G.Adj (q i x) (q i y))
    (hqd : ∀ i j, i ≠ j → ∀ x y, q i x ≠ q j y) (huq : ∀ p i x, u p ≠ q i x)
    (hfq : ∀ j b i x, f j b ≠ q i x)
    (hw : ∀ p i, p.1.val = 0 → p.2.val = 0 → G.Adj (u p) (q i 0)) : H m k ⊑ G := by
  let g : HV m k → V
    | .u i a => u (i, a)
    | .f j b => f j b
    | .q i x => q i x
  have hfb : ∀ j b b', b ≠ b' → G.Adj (f j b) (f j b') := by
    intro j b b' h
    cases b <;> cases b'
    exacts [(h rfl).elim, hf j, (hf j).symm, (h rfl).elim]
  refine H_isContained g ?_ ?_
  · rintro (⟨i, a⟩ | ⟨j, b⟩ | ⟨i, x⟩) (⟨i', a'⟩ | ⟨j', b'⟩ | ⟨i', x'⟩) hx <;> simp only [g] at hx
    · have := hu hx
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exact ((huf _ _ _).ne hx).elim
    · exact (huq _ _ _ hx).elim
    · exact ((huf _ _ _).ne hx.symm).elim
    · have hj : j = j' := by by_contra h; exact hfd _ _ h _ _ hx
      subst hj
      have hb : b = b' := by by_contra h; exact (hfb j _ _ h).ne hx
      rw [hb]
    · exact (hfq _ _ _ _ hx).elim
    · exact (huq _ _ _ hx.symm).elim
    · exact (hfq _ _ _ _ hx.symm).elim
    · have hj : i = i' := by by_contra h; exact hqd _ _ h _ _ hx
      subst hj
      have hb : x = x' := by by_contra h; exact (hq i _ _ h).ne hx
      rw [hb]
  · rintro (⟨i, a⟩ | ⟨j, b⟩ | ⟨i, x⟩) (⟨i', a'⟩ | ⟨j', b'⟩ | ⟨i', x'⟩) hx <;>
      simp only [HRel] at hx <;> simp only [g]
    · exact huu _ _ hx
    · exact huf _ _ _
    · have : x' = 0 := Fin.ext hx.2.2
      rw [this]
      exact hw _ _ hx.1 hx.2.1
    · obtain ⟨rfl, h⟩ := hx; exact hfb _ _ _ h
    · obtain ⟨rfl, h⟩ := hx; exact hq _ _ _ h

/-- An enumeration of a finite set that starts with a given element. -/
lemma exists_enum {V : Type*} {l : ℕ} {S : Finset V} (hS : #S = l + 1) {ρ : V} (hρ : ρ ∈ S) :
    ∃ q : Fin (l + 1) → V, Function.Injective q ∧ q 0 = ρ ∧ ∀ x, q x ∈ S := by
  let e := (S.equivFinOfCardEq hS).symm
  refine ⟨fun x => e (Equiv.swap 0 (e.symm ⟨ρ, hρ⟩) x), ?_, ?_, fun x => (e _).2⟩
  · intro x y h
    exact (Equiv.swap _ _).injective (e.injective (Subtype.ext h))
  · simp

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Fin m} {T : Finset V} {β ξ n : ℝ}

/-- One greedy choice: large sets `A i` of vertices with few missing edges have distinct
representatives such that those from different parts are adjacent. -/
lemma greedy {ι : Type*} [Fintype ι] (A : ι → Finset V) {X : ℝ} (hX : 0 ≤ X)
    (hA : ∀ i, ∀ v ∈ A i, (#(miss G c v) : ℝ) ≤ X)
    (hc : ∀ i, (Fintype.card ι : ℝ) * (X + 1) ≤ #(A i)) :
    ∃ a : ι → V, (∀ i, a i ∈ A i) ∧ Function.Injective a ∧
      ∀ i j, c (a i) ≠ c (a j) → G.Adj (a i) (a j) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ a : ι → V, (∀ i, a i ∈ A i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≠ a j ∧ (c (a i) ≠ c (a j) → G.Adj (a i) (a j)) by
    obtain ⟨a, h1, h2⟩ := h univ
    refine ⟨a, h1, fun i j hij => ?_, fun i j hij => ?_⟩
    · by_contra hne
      exact (h2 i (Finset.mem_univ _) j (Finset.mem_univ _) hne).1 hij
    · exact (h2 i (Finset.mem_univ _) j (Finset.mem_univ _) fun e => hij (e ▸ rfl)).2 hij
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : ∀ i, ∃ v, v ∈ A i := by
      intro i
      have h1 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
      have h2 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h1
      have h3 : (0 : ℝ) < #(A i) := lt_of_lt_of_le (by positivity) (hc i)
      exact Finset.card_pos.1 (by exact_mod_cast h3)
    choose a ha using this
    exact ⟨a, ha, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i0 s hi0 ih =>
    obtain ⟨a, h1, h2⟩ := ih
    let F : Finset V := s.biUnion fun j => insert (a j) (miss G c (a j))
    have hF : (#F : ℝ) ≤ #s * (X + 1) := by
      have h3 : (#F : ℝ) ≤ ∑ j ∈ s, (#(insert (a j) (miss G c (a j))) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine h3.trans ?_
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
      have h4 : (#(insert (a j) (miss G c (a j))) : ℝ) ≤ #(miss G c (a j)) + 1 := by
        exact_mod_cast Finset.card_insert_le _ _
      linarith [hA j _ (h1 j)]
    have hs : #s < Fintype.card ι := Finset.card_lt_univ_of_notMem hi0
    have hs' : (#s : ℝ) < Fintype.card ι := by exact_mod_cast hs
    have hlt : (#F : ℝ) < #(A i0) := by
      have := hc i0
      nlinarith
    obtain ⟨v, hv, hvF⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by exact_mod_cast hlt : #F < #(A i0))
    have hv' : ∀ j ∈ s, v ≠ a j ∧ (c v ≠ c (a j) → G.Adj (a j) v) := by
      intro j hj
      have h3 : v ∉ insert (a j) (miss G c (a j)) := fun h =>
        hvF (Finset.mem_biUnion.2 ⟨j, hj, h⟩)
      rw [Finset.mem_insert, not_or] at h3
      refine ⟨h3.1, fun h4 => ?_⟩
      by_contra h5
      exact h3.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, h5⟩)
    have hup : ∀ j ∈ s, Function.update a i0 v j = a j := fun j hj =>
      Function.update_of_ne (fun e : j = i0 => hi0 (e ▸ hj)) _ _
    refine ⟨Function.update a i0 v, fun i => ?_, ?_⟩
    · by_cases h : i = i0
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact h1 i
    · intro i hi j hj hij
      rw [Finset.mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact (hij rfl).elim
      · rw [Function.update_self, hup j hj]
        exact ⟨(hv' j hj).1, fun h => ((hv' j hj).2 h).symm⟩
      · rw [Function.update_self, hup i hi]
        exact ⟨(hv' i hi).1.symm, fun h => (hv' i hi).2 (Ne.symm h)⟩
      · rw [hup i hi, hup j hj]
        exact h2 i hi j hj hij

omit [Fintype V] [DecidableRel G.Adj] in
/-- The complete graph on `m+1` vertices that contains a given object and new vertices, one in
each part (one in each other part if the object is an edge). It has a vertex adjacent to `w`. -/
lemma exists_clique {o : Bool → V} (ho : IsObj G c T o) (y : Fin m → V) (hyc : ∀ j, c (y j) = j)
    (hyo : ∀ j b, y j ≠ o b) (hya : ∀ i j, i ≠ j → G.Adj (y i) (y j))
    (hoy : ∀ j b, ¬ (o false ∉ T ∧ c (o false) = j) → G.Adj (o b) (y j)) {w : V} {r : Fin m}
    (hr : r ≠ c w) (hwy : ∀ j, j ≠ c w → G.Adj w (y j))
    (hwo : o false ∉ T → c (o false) ≠ c w → G.Adj w (o false)) :
    ∃ q : Fin (m + 1) → V, (∀ x x', x ≠ x' → G.Adj (q x) (q x')) ∧ G.Adj w (q 0) ∧
      ∀ x, (∃ b, q x = o b) ∨ ∃ j, q x = y j := by
  have hyi : Function.Injective y := fun i j h => by rw [← hyc i, ← hyc j, h]
  -- it suffices to find the vertex set
  suffices h : ∃ S : Finset V, #S = m + 1 ∧ (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → G.Adj x x') ∧
      (∃ ρ ∈ S, G.Adj w ρ) ∧ ∀ x ∈ S, (∃ b, x = o b) ∨ ∃ j, x = y j by
    obtain ⟨S, h1, h2, ⟨ρ, h3, h4⟩, h5⟩ := h
    obtain ⟨q, q1, q2, q3⟩ := exists_enum h1 h3
    exact ⟨q, fun x x' h => h2 _ (q3 x) _ (q3 x') fun e => h (q1 e), q2 ▸ h4, fun x => h5 _ (q3 x)⟩
  rcases ho with ⟨he, hT⟩ | ⟨hadj, hc, h0, h1⟩
  · have hoy' : ∀ j, G.Adj (o true) (y j) := fun j =>
      hoy j true fun h => h.1 (he ▸ hT)
    refine ⟨insert (o true) (univ.image y), ?_, ?_, ⟨y r, ?_, hwy r hr⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hyi]
      · simp
      · simpa using fun j => hyo j true
    · intro x hx x' hx' hne
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hx' with rfl | ⟨j, rfl⟩
      · exact (hne rfl).elim
      · exact hoy' j
      · exact (hoy' i).symm
      · exact hya i j fun e => hne (e ▸ rfl)
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [Or.inl ⟨true, rfl⟩, Or.inr ⟨i, rfl⟩]
  · have hoy' : ∀ j b, j ≠ c (o false) → G.Adj (o b) (y j) := fun j b h =>
      hoy j b fun h' => h h'.2.symm
    refine ⟨insert (o false) (insert (o true) ((univ.erase (c (o false))).image y)),
      ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_image_of_injective _ hyi, Finset.card_erase_of_mem (Finset.mem_univ _)]
      · have := (c (o false)).isLt
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      · simp only [Finset.mem_image, not_exists, not_and]
        exact fun j _ => hyo j true
      · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨hadj.ne, fun j _ => hyo j false⟩
    · intro x hx x' hx' hne
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true] at hx hx'
      rcases hx with rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases hx' with rfl | rfl | ⟨j, hj, rfl⟩
      · exact (hne rfl).elim
      · exact hadj
      · exact hoy' j _ hj
      · exact hadj.symm
      · exact (hne rfl).elim
      · exact hoy' j _ hj
      · exact (hoy' i _ hi).symm
      · exact (hoy' i _ hi).symm
      · exact hya i j fun e => hne (e ▸ rfl)
    · by_cases h : c (o false) = c w
      · refine ⟨y r, ?_, hwy r hr⟩
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
        exact Finset.mem_erase.2 ⟨h ▸ hr, Finset.mem_univ _⟩
      · exact ⟨o false, Finset.mem_insert_self _ _, hwo h0 h⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true] at hx
      rcases hx with rfl | rfl | ⟨i, -, rfl⟩
      exacts [Or.inl ⟨false, rfl⟩, Or.inl ⟨true, rfl⟩, Or.inr ⟨i, rfl⟩]

/-- The new vertices: those of the sets `U_i`, one for each edge `f_j`, and `m` for each `Q_i`. -/
abbrev New (m k : ℕ) : Type :=
  (Fin (m - 1) × Fin (2 * K m k + 1)) ⊕ Fin k ⊕ (Fin ((m - 1) * (k - 1)) × Fin m)

/-- **Step 2.** A graph with `K m k` pairwise disjoint objects contains `H m k`. -/
theorem Setup.contains_of_objects (h : Setup G c T β ξ n) (hm : 2 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (hβ : 48 * m ^ 2 * (K m k) * β ≤ 1)
    (hβ' : (6 * K m k + 1) * β ≤ c0 m (K m k) / (2 * m))
    (hlarge : (Fintype.card (New m k) : ℝ) * (ξ * n + 1) + (ξ * n + 2 * K m k) ≤ β * n)
    (o : Fin (K m k) → Bool → V) (ho : ∀ i, IsObj G c T (o i))
    (hdis : ∀ i j, i ≠ j → ∀ a b, o i a ≠ o j b) : H m k ⊑ G := by
  classical
  have hn := h.pos
  have hβ0 := h.β_pos
  have hξ0 := h.ξ_pos
  have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hKe : K m k = m * (k - 1) + 1 := K_eq (by omega) (by omega)
  have hK1 : (1 : ℝ) ≤ K m k := by exact_mod_cast (by omega : 1 ≤ K m k)
  obtain ⟨r, S, W, hS, hWc, hWp, hWb⟩ := h.common_sets hm hKe hβ o ho
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hS
  have hSc : #(Sᶜ) = (m - 1) * (k - 1) := by
    rw [Finset.card_compl, hS, Fintype.card_fin]; unfold K; omega
  let e := (S.equivFinOfCardEq hS).symm
  let g := (Sᶜ.equivFinOfCardEq hSc).symm
  have hei : ∀ i j, i ≠ j → (e i : Fin (K m k)) ≠ e j := fun i j hij he =>
    hij (e.injective (Subtype.ext he))
  have hgi : ∀ i j, i ≠ j → (g i : Fin (K m k)) ≠ g j := fun i j hij he =>
    hij (g.injective (Subtype.ext he))
  have heg : ∀ i j, (e i : Fin (K m k)) ≠ g j := fun i j hij =>
    Finset.mem_compl.1 (g j).2 (hij ▸ (e i).2)
  -- the parts of the sets `U_i`
  have hrc : #((univ : Finset (Fin m)).erase r) = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let σ := (Finset.equivFinOfCardEq hrc).symm
  have hσr : ∀ i, (σ i : Fin m) ≠ r := fun i => Finset.ne_of_mem_erase (σ i).2
  have hσi : ∀ i j, i ≠ j → (σ i : Fin m) ≠ σ j := fun i j hij he =>
    hij (σ.injective (Subtype.ext he))
  -- the forbidden vertices
  let O : Finset V := univ.image fun p : Fin (K m k) × Bool => o p.1 p.2
  have hO : (#O : ℝ) ≤ 2 * K m k := by
    have : #O ≤ 2 * K m k := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      simp [mul_comm]
    exact_mod_cast this
  have hoO : ∀ i b, o i b ∈ O := fun i b => Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩
  let X : Finset V := ({v | v ∈ T ∨ ξ * n < #(miss G c v)} : Finset V) ∪ O
  have hX : (#X : ℝ) ≤ ξ * n + 2 * K m k := by
    have h1 : (#X : ℝ) ≤ #({v | v ∈ T ∨ ξ * n < #(miss G c v)} : Finset V) + #O := by
      exact_mod_cast Finset.card_union_le _ _
    linarith [h.good]
  have hX1 : ∀ v, v ∉ X → (#(miss G c v) : ℝ) ≤ ξ * n ∧ ∀ i b, v ≠ o i b := by
    intro v hv
    simp only [X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hv
    exact ⟨hv.1.2, fun i b he => hv.2 (he ▸ hoO i b)⟩
  -- the candidates
  let Z : Finset V := univ.biUnion fun p : Fin (K m k) × Bool =>
    if o p.1 p.2 ∈ T then ∅ else miss G c (o p.1 p.2)
  have hZ : (#Z : ℝ) ≤ 6 * K m k * β * n := by
    have h1 : (#Z : ℝ) ≤ ∑ p : Fin (K m k) × Bool,
        (#(if o p.1 p.2 ∈ T then (∅ : Finset V) else miss G c (o p.1 p.2)) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_card_nsmul _ _ (3 * β * n) fun p _ => ?_).trans (le_of_eq ?_))
    · split_ifs with hp
      · simp; positivity
      · exact h.not_mem_T _ hp
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast; ring
  let A0 : New m k → Finset V
    | .inl p => W (σ p.1) \ Z
    | .inr (.inl j) => {x | c x = r ∧ (o (e j) true ∈ T → G.Adj (o (e j) true) x)}
    | .inr (.inr (i, j)) => {x | c x = j ∧
        (¬ (o (g i) false ∉ T ∧ c (o (g i) false) = j) → ∀ b, G.Adj (o (g i) b) x)}
  have hpart : ∀ j, 7 * β * n ≤ #({x | c x = j} : Finset V) := by
    intro j
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hn.le) (h.size_lo j)
    have h1 : 48 * m ^ 2 * β ≤ 1 := by
      refine le_trans ?_ hβ
      have : 0 ≤ 48 * (m : ℝ) ^ 2 * β := by positivity
      nlinarith
    have h2 : 8 * β ≤ 1 / m := by
      rw [le_div_iff₀ (by linarith)]
      have : 8 * β * m ≤ 48 * m ^ 2 * β := by
        have : 0 ≤ β * m := by positivity
        nlinarith
      linarith
    linarith
  have hA0 : ∀ z, β * n ≤ #(A0 z) := by
    have hβn : 0 < β * n := by positivity
    rintro (p | j | ⟨i, j⟩)
    · have h1 : (#(W (σ p.1)) : ℝ) ≤ #(W (σ p.1) \ Z) + #Z := by
        exact_mod_cast Nat.sub_le_iff_le_add.1 (Finset.le_card_sdiff Z (W (σ p.1)))
      have h2 := mul_le_mul_of_nonneg_right hβ' hn.le
      have h3 := hWc (σ p.1)
      change β * n ≤ (#(W (σ p.1) \ Z) : ℝ)
      linarith
    · by_cases hT : o (e j) true ∈ T
      · refine (h.mem_T _ hT r).trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          simp only [nb, A0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, fun _ => hx.2⟩
      · refine le_trans (by linarith) ((hpart r).trans ?_)
        exact_mod_cast Finset.card_le_card fun x hx => by
          simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx, fun h => (hT h).elim⟩
    · rcases ho (g i) with ⟨he, hT⟩ | ⟨-, hc, h0, h1⟩
      · refine (h.mem_T _ hT j).trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          simp only [nb, A0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨hx.1, fun _ b => ?_⟩
          cases b
          · rw [he]; exact hx.2
          · exact hx.2
      · by_cases hj : c (o (g i) false) = j
        · refine le_trans (by linarith) ((hpart j).trans ?_)
          exact_mod_cast Finset.card_le_card fun x hx => by
            simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨hx, fun h => (h ⟨h0, hj⟩).elim⟩
        · have h2 : ({x | c x = j} : Finset V) ⊆
              A0 (.inr (.inr (i, j))) ∪ (miss G c (o (g i) false) ∪ miss G c (o (g i) true)) := by
            intro x hx
            simp only [A0, miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and] at hx ⊢
            by_cases h3 : G.Adj (o (g i) false) x
            · by_cases h4 : G.Adj (o (g i) true) x
              · refine Or.inl ⟨hx, fun _ b => ?_⟩
                cases b
                exacts [h3, h4]
              · exact Or.inr (Or.inr ⟨by rw [← hc, hx]; exact Ne.symm hj, h4⟩)
            · exact Or.inr (Or.inl ⟨by rw [hx]; exact Ne.symm hj, h3⟩)
          have h3 : (#({x | c x = j} : Finset V) : ℝ) ≤ #(A0 (.inr (.inr (i, j)))) +
              (#(miss G c (o (g i) false)) + #(miss G c (o (g i) true))) := by
            exact_mod_cast (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left (Finset.card_union_le _ _) _))
          linarith [h.not_mem_T _ h0, h.not_mem_T _ h1, hpart j]
  -- the choice of the new vertices
  obtain ⟨a, ha, hai, haa⟩ := greedy (G := G) (c := c) (fun z => A0 z \ X)
    (X := ξ * n) (by positivity)
    (fun z v hv => (hX1 v (Finset.mem_sdiff.1 hv).2).1) (fun z => by
      have h1 : (#(A0 z) : ℝ) ≤ #(A0 z \ X) + #X := by
        exact_mod_cast Nat.sub_le_iff_le_add.1 (Finset.le_card_sdiff X (A0 z))
      linarith [hA0 z])
  have haA : ∀ z, a z ∈ A0 z := fun z => (Finset.mem_sdiff.1 (ha z)).1
  have hao : ∀ z i b, a z ≠ o i b := fun z => (hX1 _ (Finset.mem_sdiff.1 (ha z)).2).2
  have hU : ∀ p, a (.inl p) ∈ W (σ p.1) ∧ a (.inl p) ∉ Z := fun p =>
    Finset.mem_sdiff.1 (haA (.inl p))
  have hUc : ∀ p, c (a (.inl p)) = σ p.1 := fun p => hWp _ _ (hU p).1
  have hF : ∀ j, c (a (.inr (.inl j))) = r ∧
      (o (e j) true ∈ T → G.Adj (o (e j) true) (a (.inr (.inl j)))) := fun j => by
    simpa only [A0, Finset.mem_filter, Finset.mem_univ, true_and] using haA (.inr (.inl j))
  have hY : ∀ i j, c (a (.inr (.inr (i, j)))) = j ∧
      (¬ (o (g i) false ∉ T ∧ c (o (g i) false) = j) →
        ∀ b, G.Adj (o (g i) b) (a (.inr (.inr (i, j))))) := fun i j => by
    simpa only [A0, Finset.mem_filter, Finset.mem_univ, true_and] using haA (.inr (.inr (i, j)))
  -- the vertices of the sets `U_i` see the edges among the objects that lie in other parts
  have hUZ : ∀ p i, o i false ∉ T → c (o i false) ≠ c (a (.inl p)) →
      G.Adj (a (.inl p)) (o i false) := by
    intro p i hT hc
    by_contra hcon
    refine (hU p).2 (Finset.mem_biUnion.2 ⟨(i, false), Finset.mem_univ _, ?_⟩)
    simp only [hT, ite_false]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hc, fun h => hcon h.symm⟩
  -- and both ends of the objects in `S`
  have hUS : ∀ p j b, G.Adj (a (.inl p)) (o (e j) b) := by
    intro p j b
    by_contra hcon
    refine hWb _ (e j).2 _ (hσr p.1) _ (hU p).1 ?_
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hUc p, Or.inr ?_⟩
    cases b
    · exact Or.inl fun h => hcon h.symm
    · exact Or.inr fun h => hcon h.symm
  -- the complete graphs `Q_i`
  have hQ : ∀ i, ∃ q : Fin (m + 1) → V, (∀ x x', x ≠ x' → G.Adj (q x) (q x')) ∧
      (∀ p : Fin (m - 1) × Fin (2 * K m k + 1), p.1.val = 0 → p.2.val = 0 →
        G.Adj (a (.inl p)) (q 0)) ∧
      ∀ x, (∃ b, q x = o (g i) b) ∨ ∃ j, q x = a (.inr (.inr (i, j))) := by
    intro i
    let w : Fin (m - 1) × Fin (2 * K m k + 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
    obtain ⟨q, q1, q2, q3⟩ := exists_clique (ho (g i)) (fun j => a (.inr (.inr (i, j))))
      (fun j => (hY i j).1) (fun j b => hao _ _ _)
      (fun j j' hj => haa _ _ (by rw [(hY i j).1, (hY i j').1]; exact hj))
      (fun j b hb => (hY i j).2 hb b) (w := a (.inl w)) (r := r)
      (by rw [hUc]; exact (hσr _).symm)
      (fun j hj => haa _ _ (by rw [(hY i j).1]; exact hj.symm)) (hUZ w (g i))
    refine ⟨q, q1, fun p hp1 hp2 => ?_, q3⟩
    have : p = w := Prod.ext (Fin.ext hp1) (Fin.ext hp2)
    rw [this]; exact q2
  choose q hq1 hq2 hq3 using hQ
  -- the edges `f_j`
  let f : Fin k → Bool → V := fun j b =>
    if o (e j) true ∈ T then (if b then a (.inr (.inl j)) else o (e j) true) else o (e j) b
  have hf : ∀ j b, (∃ b', f j b = o (e j) b') ∨ f j b = a (.inr (.inl j)) := by
    intro j b
    simp only [f]
    split_ifs
    exacts [Or.inr rfl, Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]
  refine assemble (fun p => a (.inl p)) f q (fun p p' hp => Sum.inl_injective (hai hp))
    (fun p p' hp => haa _ _ (by rw [hUc, hUc]; exact hσi _ _ hp)) ?_ ?_ ?_ hq1 ?_ ?_ ?_
    (fun p i => hq2 i p)
  · intro j
    simp only [f]
    split_ifs with hT
    · simp_all
    · exact (hF j).2 hT
    · rcases ho (e j) with ⟨-, h1⟩ | ⟨h1, -⟩
      exacts [(hT h1).elim, h1]
  · intro i j hij b b' he
    rcases hf i b with ⟨b1, h1⟩ | h1 <;> rcases hf j b' with ⟨b2, h2⟩ | h2 <;> rw [h1, h2] at he
    · exact hdis _ _ (hei _ _ hij) _ _ he
    · exact hao _ _ _ he.symm
    · exact hao _ _ _ he
    · have := hai he
      simp only [Sum.inr.injEq, Sum.inl.injEq] at this
      exact hij this
  · intro p j b
    rcases hf j b with ⟨b1, h1⟩ | h1 <;> rw [h1]
    · exact hUS _ _ _
    · exact haa _ _ (by rw [hUc, (hF j).1]; exact hσr _)
  · intro i j hij x y he
    rcases hq3 i x with ⟨b1, h1⟩ | ⟨j1, h1⟩ <;> rcases hq3 j y with ⟨b2, h2⟩ | ⟨j2, h2⟩ <;>
      rw [h1, h2] at he
    · exact hdis _ _ (hgi _ _ hij) _ _ he
    · exact hao _ _ _ he.symm
    · exact hao _ _ _ he
    · have := hai he
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact hij this.1
  · intro p i x he
    rcases hq3 i x with ⟨b1, h1⟩ | ⟨j1, h1⟩ <;> rw [h1] at he
    · exact hao _ _ _ he
    · simpa using hai he
  · intro j b i x he
    rcases hf j b with ⟨b1, h1⟩ | h1 <;> rcases hq3 i x with ⟨b2, h2⟩ | ⟨j2, h2⟩ <;>
      rw [h1, h2] at he
    · exact hdis _ _ (heg _ _) _ _ he
    · exact hao _ _ _ he.symm
    · exact hao _ _ _ he
    · simpa using hai he

end BlowupThresholdAccumulationPoints
