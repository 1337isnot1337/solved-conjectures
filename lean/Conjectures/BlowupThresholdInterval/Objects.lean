import Conjectures.BlowupThresholdInterval.Embed

/-!
# Step 3 of the upper bound: the embedding

The pieces found in the previous file are put together to a copy of `H (κ+1) N`.
-/

set_option linter.unusedSectionVars false

namespace BlowupThresholdInterval

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The proportion of vertices that is still available after all choices. -/
noncomputable def eta (β : ℝ) (κ K : ℕ) : ℝ := (β ^ 3 / 2) ^ (κ + 1) * (β / 2 / 2 ^ K)

lemma eta_pos {β : ℝ} (hβ : 0 < β) (κ K : ℕ) : 0 < eta β κ K := by unfold eta; positivity

lemma eta_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 1000) (κ K : ℕ) : eta β κ K ≤ β ^ 3 / 10 := by
  have h3 : 0 < β ^ 3 := pow_pos hβ 3
  have h31 : β ^ 3 ≤ 1 := pow_le_one₀ hβ.le (by linarith)
  have h1 : (β ^ 3 / 2) ^ (κ + 1) ≤ β ^ 3 / 2 :=
    pow_le_of_le_one (by positivity) (by linarith) (by omega)
  have h2 : β / 2 / 2 ^ K ≤ 1 / 5 := by
    refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans (by linarith)
  calc eta β κ K ≤ β ^ 3 / 2 * (1 / 5) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = β ^ 3 / 10 := by ring

namespace Cut

variable {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {T : Finset V} {d β n : ℝ}

/-- `k = κ+1` objects of `K` and a linear number of points in all their sets for one part. -/
lemma common_set (h : Cut G c T d β n) {κ K : ℕ} (hκ : κ ≤ K)
    (hbig : 100 * K * β < d * (3 * K - 2 * κ) - K) (o : Fin K → Bool → V)
    (ho : ∀ i, IsObj G c T (o i)) :
    ∃ s : Bool, ∃ S : Finset (Fin K), #S = κ + 1 ∧ ∃ W : Finset V,
      β / 2 / 2 ^ K * n ≤ #W ∧ (∀ u ∈ W, u ∉ T) ∧ ∀ i ∈ S, W ⊆ C G c β n (o i) s := by
  obtain ⟨s, hs⟩ := h.many_common hκ hbig o ho
  have hn := h.pos
  have hβ := h.β_pos
  let I : V → Finset (Fin K) := fun u => {i | u ∈ C G c β n (o i) s}
  set P : Finset V := {u | κ + 1 ≤ #(I u)} with hP
  have hPT : β / 2 * n ≤ #(P \ T) := by
    have e1 : (#P : ℝ) ≤ #(P \ T) + #T := by
      have := Finset.le_card_sdiff T P
      exact_mod_cast (by omega : #P ≤ #(P \ T) + #T)
    have e2 := h.T_small'
    have e3 : β * n < #P := hs
    nlinarith [mul_pos hβ hn]
  obtain ⟨J, -, hJ⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := P \ T) (t := (univ : Finset (Finset (Fin K)))) (f := I) (b := β / 2 / 2 ^ K * n)
    (fun _ _ => Finset.mem_univ _) ⟨∅, Finset.mem_univ _⟩ (by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      calc (2 : ℝ) ^ K * (β / 2 / 2 ^ K * n) = β / 2 * n := by field_simp
        _ ≤ _ := hPT)
  have hpos : 0 < β / 2 / 2 ^ K * n := by positivity
  have hne : 0 < #{u ∈ P \ T | I u = J} := by
    have := hpos.trans_le hJ
    exact_mod_cast this
  obtain ⟨u0, hu0⟩ := Finset.card_pos.1 hne
  rw [Finset.mem_filter, Finset.mem_sdiff, hP, Finset.mem_filter] at hu0
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (hu0.2 ▸ hu0.1.1.2 : κ + 1 ≤ #J)
  refine ⟨s, S, hSc, _, hJ, fun u hu => ?_, fun i hi u hu => ?_⟩
  · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hu).1).2
  · have e1 := (Finset.mem_filter.1 hu).2
    have e2 : i ∈ I u := e1 ▸ hS hi
    exact (Finset.mem_filter.1 e2).2

/-- The assembly of `H (κ+1) N` from its pieces. -/
lemma assemble {κ N : ℕ} (u : Fin (2 * N + 2 * (κ + 1) + 1) → V) (f : Fin (κ + 1) → Bool → V)
    (e : Fin N → Fin 5 → V) (hu : Function.Injective u) (hf : ∀ j, G.Adj (f j false) (f j true))
    (hfd : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b) (huf : ∀ i j b, G.Adj (u i) (f j b))
    (he : ∀ i, TriPath G (u 0) (e i)) (hed : ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b)
    (hue : ∀ i j a, u i ≠ e j a) (hfe : ∀ i b j a, f i b ≠ e j a) : H (κ + 1) N ⊑ G := by
  let g : HV (κ + 1) N → V
    | .u i => u i
    | .f j b => f j b
    | .tri i r => e i (r.castLE (by norm_num))
    | .y i => e i 3
    | .z i => e i 4
  have hfi : ∀ i a j b, f i a = f j b → i = j ∧ a = b := by
    intro i a j b h
    have hij : i = j := by by_contra hij; exact hfd i j hij a b h
    subst hij
    refine ⟨rfl, ?_⟩
    have := (hf i).ne
    cases a <;> cases b <;> simp_all
  have hei : ∀ i a j b, e i a = e j b → i = j ∧ a = b := by
    intro i a j b h
    have hij : i = j := by by_contra hij; exact hed i j hij a b h
    subst hij
    exact ⟨rfl, (he i).1 h⟩
  refine H_isContained g ?_ ?_
  · rintro (i | ⟨j, b⟩ | ⟨i, r⟩ | i | i) (i' | ⟨j', b'⟩ | ⟨i', r'⟩ | i' | i') hx <;>
      simp only [g] at hx
    · rw [hu hx]
    · exact ((huf _ _ _).ne hx).elim
    · exact (hue _ _ _ hx).elim
    · exact (hue _ _ _ hx).elim
    · exact (hue _ _ _ hx).elim
    · exact ((huf _ _ _).ne hx.symm).elim
    · obtain ⟨rfl, rfl⟩ := hfi _ _ _ _ hx; rfl
    · exact (hfe _ _ _ _ hx).elim
    · exact (hfe _ _ _ _ hx).elim
    · exact (hfe _ _ _ _ hx).elim
    · exact (hue _ _ _ hx.symm).elim
    · exact (hfe _ _ _ _ hx.symm).elim
    · obtain ⟨rfl, h2⟩ := hei _ _ _ _ hx
      rw [Fin.castLE_inj.1 h2]
    · have := congrArg Fin.val (hei _ _ _ _ hx).2; simp at this; omega
    · have := congrArg Fin.val (hei _ _ _ _ hx).2; simp at this; omega
    · exact (hue _ _ _ hx.symm).elim
    · exact (hfe _ _ _ _ hx.symm).elim
    · have := congrArg Fin.val (hei _ _ _ _ hx).2; simp at this; omega
    · rw [(hei _ _ _ _ hx).1]
    · exact absurd (hei _ _ _ _ hx).2 (by decide)
    · exact (hue _ _ _ hx.symm).elim
    · exact (hfe _ _ _ _ hx.symm).elim
    · have := congrArg Fin.val (hei _ _ _ _ hx).2; simp at this; omega
    · exact absurd (hei _ _ _ _ hx).2 (by decide)
    · rw [(hei _ _ _ _ hx).1]
  · rintro (i | ⟨j, b⟩ | ⟨i, r⟩ | i | i) (i' | ⟨j', b'⟩ | ⟨i', r'⟩ | i' | i') hx <;>
      simp only [HRel] at hx
    · exact huf _ _ _
    · subst hx; exact (he _).2.2.2.2.1
    · obtain ⟨rfl, hne⟩ := hx
      cases b <;> cases b'
      · exact (hne rfl).elim
      · exact hf j
      · exact (hf j).symm
      · exact (hne rfl).elim
    · obtain ⟨rfl, hne⟩ := hx
      obtain ⟨-, h01, h02, h12, -⟩ := he i
      fin_cases r <;> fin_cases r' <;>
        first
          | exact (hne rfl).elim
          | exact h01
          | exact h02
          | exact h12
          | exact h01.symm
          | exact h02.symm
          | exact h12.symm
    · subst hx; exact (he _).2.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := hx; exact (he _).2.2.2.2.2.2

/-- **Step 3.** A graph with `K = κ+1+N` pairwise disjoint objects contains `H (κ+1) N`. -/
theorem contains_of_objects (h : Cut G c T d β n) {κ N K : ℕ} (hK : K = κ + 1 + N)
    (hbig : 100 * K * β < d * (3 * K - 2 * κ) - K)
    (hlarge : (20 * K + 20 : ℝ) ≤ eta β κ K * n)
    (o : Fin K → Bool → V) (ho : ∀ i, IsObj G c T (o i))
    (hdis : ∀ i j, i ≠ j → Disjoint (univ.image (o i)) (univ.image (o j))) :
    H (κ + 1) N ⊑ G := by
  have hn := h.pos
  have hβ := h.β_pos
  have hT := h.T_small
  have hη : eta β κ K * n ≤ β ^ 3 / 10 * n :=
    mul_le_mul_of_nonneg_right (eta_le hβ h.β_le κ K) hn.le
  obtain ⟨s, S, hS, W, hWc, hWT, hW⟩ := h.common_set (by omega) hbig o ho
  have hWn : W.Nonempty := by
    have : (0 : ℝ) < #W := (by positivity : 0 < β / 2 / 2 ^ K * n).trans_le hWc
    exact Finset.card_pos.1 (by exact_mod_cast this)
  -- all ends of objects
  let E : Finset V := univ.biUnion fun i => univ.image (o i)
  have hE : #E ≤ 2 * K := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => Finset.card_image_le).trans ?_
    simp [mul_comm]
  have hEi : ∀ i, univ.image (o i) ⊆ E := fun i =>
    Finset.subset_biUnion_of_mem (fun i => univ.image (o i)) (Finset.mem_univ i)
  have hTE : #(T ∪ E) ≤ #T + 2 * K := (Finset.card_union_le _ _).trans (by omega)
  have hTE' : (#(T ∪ E) : ℝ) ≤ #T + 2 * K := by exact_mod_cast hTE
  obtain ⟨f, W', hW', hW'c, hf, hfd⟩ := h.edges o ho hdis s S W hWn hW (T ∪ E)
    (fun i => (hEi i).trans Finset.subset_union_right) (by linarith)
  -- the independent set `U`
  have hUc : 2 * N + 2 * (κ + 1) + 1 ≤ #(W' \ E) := by
    have e1 : eta β κ K * n ≤ #W' := by
      refine le_trans ?_ hW'c
      rw [hS, eta, mul_assoc]
      exact mul_le_mul_of_nonneg_left hWc (by positivity)
    have e2 : 20 * K + 20 ≤ #W' := by exact_mod_cast hlarge.trans e1
    have := Finset.le_card_sdiff E W'
    omega
  obtain ⟨U, hU, hUt⟩ := Finset.exists_subset_card_eq hUc
  let u : Fin (2 * N + 2 * (κ + 1) + 1) → V := fun i =>
    (U.equivFinOfCardEq hUt).symm i
  have huinj : Function.Injective u := fun i j hij =>
    (U.equivFinOfCardEq hUt).symm.injective (Subtype.ext hij)
  have huU : ∀ i, u i ∈ U := fun i => ((U.equivFinOfCardEq hUt).symm i).2
  have huW : ∀ i, u i ∈ W' ∧ u i ∉ E := fun i => Finset.mem_sdiff.1 (hU (huU i))
  -- the triangles with their paths
  let F : Finset V := (S ×ˢ (univ : Finset Bool)).image fun p => f p.1 p.2
  have hF : #F ≤ 2 * K := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, hS, Finset.card_univ, Fintype.card_bool]
    omega
  let X0 := (T ∪ E) ∪ (F ∪ U)
  have hX0 : #X0 ≤ #T + 6 * K + 1 := by
    have e1 := Finset.card_union_le (T ∪ E) (F ∪ U)
    have e2 := Finset.card_union_le F U
    have : #X0 ≤ #(T ∪ E) + #(F ∪ U) := e1
    omega
  have hSc : #(Sᶜ) = N := by
    rw [Finset.card_compl, hS, Fintype.card_fin]; omega
  have : Nonempty V := ⟨u 0⟩
  obtain ⟨e, he, hed⟩ := greedy Sᶜ (fun i => univ.image (o i)) X0 (fun _ => TriPath G (u 0))
    (fun i => (hEi i).trans (Finset.subset_union_right.trans Finset.subset_union_left)) hdis (by
      intro i _ X hX hXc
      refine h.triPath (ho i) (hWT _ (hW' (huW 0).1)) X
        ((Finset.subset_union_left.trans Finset.subset_union_left).trans hX) ?_
      rw [hSc, Fintype.card_fin] at hXc
      have e1 : #X + 4 ≤ #T + 11 * K + 5 := by omega
      have e2 : (#X : ℝ) + 4 ≤ #T + 11 * K + 5 := by exact_mod_cast e1
      have e3 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have e4 : 0 < β ^ 3 * n := by positivity
      linarith)
  let σ := (S.equivFinOfCardEq hS).symm
  let τ := (Sᶜ.equivFinOfCardEq hSc).symm
  have hστ : ∀ i j, (σ i : Fin K) ≠ τ j := fun i j hij =>
    Finset.mem_compl.1 (τ j).2 (hij ▸ (σ i).2)
  refine assemble u (fun j => f (σ j)) (fun j => e (τ j)) huinj (fun j => (hf _ (σ j).2).1)
    (fun i j hij => hfd _ (σ i).2 _ (σ j).2 fun h => hij (σ.injective (Subtype.ext h)))
    (fun i j b => (hf _ (σ j).2).2.2 _ (huW i).1 b) (fun i => (he _ (τ i).2).1)
    (fun i j hij => hed _ (τ i).2 _ (τ j).2 fun h => hij (τ.injective (Subtype.ext h))) ?_ ?_
  · intro i j a hij
    rcases (he _ (τ j).2).2 a with h1 | h1
    · exact (huW i).2 (hij ▸ hEi _ h1)
    · exact h1 (hij ▸ Finset.mem_union_right _ (Finset.mem_union_right _ (huU i)))
  · intro i b j a hij
    rcases (he _ (τ j).2).2 a with h1 | h1
    · rcases (hf _ (σ i).2).2.1 b with h2 | h2
      · exact Finset.disjoint_left.1 (hdis _ _ (hστ i j)) h2 (hij ▸ h1)
      · exact h2 (Finset.mem_union_right _ (hij ▸ hEi _ h1))
    · refine h1 (hij ▸ Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
      exact Finset.mem_image.2 ⟨(σ i, b), Finset.mem_product.2 ⟨(σ i).2, Finset.mem_univ _⟩, rfl⟩

end Cut

end BlowupThresholdInterval
