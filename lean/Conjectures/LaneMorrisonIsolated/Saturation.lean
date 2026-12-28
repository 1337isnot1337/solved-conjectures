import Conjectures.LaneMorrisonIsolated.Extension
import Mathlib.Order.Preorder.Finite

/-!
# Linear growth of the proper rainbow saturation number of a clique
-/

namespace LaneMorrisonIsolated

open Finset Function SimpleGraph

/-- Every finite graph which does not force `H` lies in a properly rainbow `H`-saturated graph. -/
lemma exists_isSaturated_ge {V W : Type*} [Finite V] {H : SimpleGraph W} {G₀ : SimpleGraph V}
    (h : ¬ Forces G₀ H) : ∃ G, G₀ ≤ G ∧ IsSaturated G H := by
  obtain ⟨G, hG₀, hG⟩ := (Set.toFinite {G : SimpleGraph V | ¬ Forces G H}).exists_le_maximal h
  refine ⟨G, hG₀, hG.prop, fun u v huv hadj => ?_⟩
  by_contra hF
  have h1 : G ⊔ edge u v ≤ G := hG.le_of_ge hF le_sup_left
  exact hadj (h1 (Or.inr (by simp [edge_adj, huv])))

/-- The empty graph does not force a clique of order at least two. -/
lemma not_forces_bot {V : Type*} {k : ℕ} (hk : 2 ≤ k) :
    ¬ Forces (⊥ : SimpleGraph V) (⊤ : SimpleGraph (Fin k)) := by
  intro h
  obtain ⟨φ, hφ⟩ := h (fun _ => 0) fun _ _ _ h => absurd h (by simp)
  have := hφ.adj (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp)
  simp at this

theorem saturatedSizes_nonempty {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (saturatedSizes n (⊤ : SimpleGraph (Fin k))).Nonempty := by
  obtain ⟨G, -, hG⟩ := exists_isSaturated_ge (not_forces_bot (V := Fin n) hk)
  exact ⟨_, G, hG, rfl⟩

/-- Large complete graphs force `K_k`. -/
lemma forces_top {V : Type*} [Fintype V] {k : ℕ} (hV : k ^ 3 + k ≤ Fintype.card V) :
    Forces (⊤ : SimpleGraph V) (⊤ : SimpleGraph (Fin k)) := by
  classical
  intro c hc
  obtain ⟨Z, -, hZc, hZ⟩ := exists_rainbowOn hc (Y := univ) (h := k)
    (fun x _ y _ hxy => hxy) hV
  let e : Fin k ≃ Z := (Fintype.equivFinOfCardEq (by simpa using hZc)).symm
  have hi : Injective fun i => (e i : V) := Subtype.val_injective.comp e.injective
  refine ⟨fun i => e i, isRainbowCopy_top.2 ⟨hi, fun a b hab => hi.ne hab, ?_⟩⟩
  intro a b a' b' hab hab' hcc
  have := hZ _ (e a).2 _ (e b).2 _ (e a').2 _ (e b').2 (hi.ne hab) (hi.ne hab') hcc
  exact Sym2.map.injective hi (by simpa using this)

/-- In a saturated graph of order at least `k` every vertex has degree at least `k - 2`. -/
lemma IsSaturated.le_degree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsSaturated G (⊤ : SimpleGraph (Fin k)))
    (hV : k ≤ Fintype.card V) (x : V) : k - 2 ≤ G.degree x := by
  by_cases hx : ∀ y, y ≠ x → G.Adj x y
  · have h1 : univ.erase x ⊆ G.neighborFinset x := fun y hy => by
      rw [mem_neighborFinset]
      exact hx y (ne_of_mem_erase hy)
    have h2 := card_le_card h1
    rw [card_erase_of_mem (mem_univ _), card_univ, card_neighborFinset_eq_degree] at h2
    omega
  push Not at hx
  obtain ⟨y, hyx, hxy⟩ := hx
  obtain ⟨hno, hF⟩ := hG
  unfold Forces at hno
  push Not at hno
  obtain ⟨c, hc, hcφ⟩ := hno
  -- the missing edge gets a fresh colour
  let c' : Sym2 V → Option ℕ := fun e => if e = s(x, y) then none else some (c e)
  have hadj : ∀ {a b}, (G ⊔ edge x y).Adj a b → s(a, b) ≠ s(x, y) → G.Adj a b := by
    intro a b hab hne
    rcases hab with h | h
    · exact h
    · rw [edge_adj] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact absurd Sym2.eq_swap hne
  have hc' : IsProper (G ⊔ edge x y) c' := by
    intro u v w huv huw hvw h
    have hne : s(u, v) ≠ s(u, w) := fun h => hvw (Sym2.congr_right.1 h)
    by_cases h1 : s(u, v) = s(x, y) <;> by_cases h2 : s(u, w) = s(x, y)
    · exact hne (h1.trans h2.symm)
    · simp [c', h1, h2] at h
    · simp [c', h1, h2] at h
    · simp only [c', h1, h2, ite_false, Option.some.injEq] at h
      exact hc u v w (hadj huv h1) (hadj huw h2) hvw h
  obtain ⟨φ, hφ⟩ := (hF x y hyx.symm hxy).exists_copy c' hc'
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i ≠ j ∧ s(φ i, φ j) = s(x, y) := by
    by_contra h
    push Not at h
    refine hcφ φ ⟨hφ.inj, fun a b hab => hadj (hφ.adj hab) (h a b hab),
      fun a b a' b' hab hab' hcc => hφ.rainbow hab hab' ?_⟩
    simp only [c', h a b hab, h a' b' hab', ite_false, hcc]
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i ≠ j ∧ φ i = x ∧ φ j = y := by
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, j, hij, h1, h2⟩
    · exact ⟨j, i, hij.symm, h2, h1⟩
  have hsub : ((univ.erase i).erase j).image φ ⊆ G.neighborFinset x := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hz
    have hlj := ne_of_mem_erase hl
    have hli := ne_of_mem_erase (mem_of_mem_erase hl)
    rw [mem_neighborFinset, ← hi]
    refine hadj (hφ.adj (Ne.symm hli)) fun h => ?_
    rw [← hi, ← hj, Sym2.congr_right] at h
    exact hlj (hφ.inj h)
  have h := card_le_card hsub
  rw [card_image_of_injective _ hφ.inj, card_erase_of_mem (mem_erase.2 ⟨hij.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    card_neighborFinset_eq_degree] at h
  omega

/-- The lower bound `(k - 2) n / 2`. -/
theorem le_satNumber {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (k - 2) * n ≤ 2 * satNumber n (⊤ : SimpleGraph (Fin k)) := by
  classical
  obtain ⟨G, hG, hm⟩ := Nat.sInf_mem (saturatedSizes_nonempty hk n)
  rw [satNumber, ← hm, ← G.coe_edgeFinset, Set.ncard_coe_finset,
    ← G.sum_degrees_eq_twice_card_edges]
  have h := card_nsmul_le_sum univ (fun v => G.degree v) (k - 2) fun x _ => hG.le_degree (by simpa using hn) x
  rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at h
  exact h

/-- The join of `K_m` with `N` isolated vertices. -/
def joinGraph (m N : ℕ) : SimpleGraph (Fin m ⊕ Fin N) where
  Adj a b := a ≠ b ∧ (a.isLeft ∨ b.isLeft)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The linear upper bound.  Take the largest `m` such that no join of `K_m` with isolated
vertices forces `K_k`.  In a saturated graph containing such a join the other vertices span a
graph of bounded degree. -/
theorem exists_satNumber_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℕ, ∀ n, satNumber n (⊤ : SimpleGraph (Fin k)) ≤ C * n := by
  classical
  have hex : ∃ m N, Forces (joinGraph m N) (⊤ : SimpleGraph (Fin k)) := by
    refine ⟨k ^ 3 + k, 0, (forces_top (V := Fin (k ^ 3 + k)) (by simp)).of_embedding Sum.inl
      Sum.inl_injective fun a b hab => ⟨fun h => hab (Sum.inl_injective h), by simp⟩⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hN
    refine not_forces_bot hk (hN.mono fun a b hab => ?_)
    rcases a with a | a
    · exact a.elim0
    rcases b with b | b
    · exact b.elim0
    · simpa using hab.2
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hm] at hN
  have hmin : ∀ N, ¬ Forces (joinGraph m N) (⊤ : SimpleGraph (Fin k)) := fun N h =>
    Nat.find_min hex (by omega : m < Nat.find hex) ⟨N, h⟩
  refine ⟨2 * m + N, fun n => ?_⟩
  -- the join on `Fin n`
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun a b => a ≠ b ∧ ((a : ℕ) < m ∨ (b : ℕ) < m)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hG₀ : ¬ Forces G₀ (⊤ : SimpleGraph (Fin k)) := by
    intro h
    let f : Fin n → Fin m ⊕ Fin n := fun a => if h : (a : ℕ) < m then Sum.inl ⟨a, h⟩ else Sum.inr a
    have hf : Injective f := by
      intro a b hab
      simp only [f] at hab
      split_ifs at hab
      · exact Fin.ext (by simpa using hab)
      · exact Sum.inr_injective hab
    refine hmin n (h.of_embedding f hf fun a b hab => ⟨hf.ne hab.1, ?_⟩)
    refine hab.2.imp ?_ ?_ <;> intro h <;> simp [f, h]
  obtain ⟨G, hle, hG⟩ := exists_isSaturated_ge hG₀
  have hmem : G.edgeSet.ncard ∈ saturatedSizes n (⊤ : SimpleGraph (Fin k)) := ⟨G, hG, rfl⟩
  refine (Nat.sInf_le hmem).trans ?_
  have hdeg : ∀ v : Fin n, m ≤ v → G.degree v ≤ m + N := by
    intro v hv
    by_contra hlt
    push Not at hlt
    let S : Finset (Fin n) := {w ∈ G.neighborFinset v | m ≤ (w : ℕ)}
    have hS : N ≤ #S := by
      have h1 := card_filter_add_card_filter_not (s := G.neighborFinset v)
        (fun w : Fin n => m ≤ (w : ℕ))
      have h2 : #((G.neighborFinset v).filter fun w : Fin n => ¬ m ≤ (w : ℕ)) ≤ m := by
        refine (card_le_card_of_injOn (t := range m) (fun w : Fin n => (w : ℕ)) ?_
          (Fin.val_injective.injOn)).trans (card_range m).le
        intro w hw
        have := (mem_filter.1 hw).2
        simpa using this
      rw [card_neighborFinset_eq_degree] at h1
      change N ≤ #((G.neighborFinset v).filter fun w : Fin n => m ≤ (w : ℕ))
      omega
    obtain ⟨ι⟩ : Nonempty (Fin N ↪ S) := by
      apply Function.Embedding.nonempty_of_card_le
      simpa using hS
    have hιm : ∀ j, m ≤ ((ι j : Fin n) : ℕ) := fun j => (mem_filter.1 (ι j).2).2
    have hιv : ∀ j, G.Adj v (ι j) := fun j => by
      simpa using (mem_filter.1 (ι j).2).1
    let f : Fin (m + 1) ⊕ Fin N → Fin n := Sum.elim
      (fun i => if h : (i : ℕ) < m then ⟨i, h.trans_le (hv.trans v.2.le)⟩ else v) fun j => ι j
    have hf1 : ∀ i : Fin (m + 1), (h : (i : ℕ) < m) → (f (Sum.inl i) : ℕ) = i := fun i h => by
      simp [f, h]
    have hf2 : ∀ i : Fin (m + 1), ¬ (i : ℕ) < m → f (Sum.inl i) = v := fun i h => by
      simp only [f, Sum.elim_inl, h, dite_false]
    have hadj : ∀ a b, (joinGraph (m + 1) N).Adj a b → a.isLeft → G.Adj (f a) (f b) := by
      rintro (i | i) b hab hl
      swap
      · simp at hl
      by_cases hi : (i : ℕ) < m
      · refine hle ⟨fun h => ?_, Or.inl (by rw [hf1 i hi]; exact hi)⟩
        have h' : (f (Sum.inl i) : ℕ) = f b := congrArg Fin.val h
        rw [hf1 i hi] at h'
        rcases b with j | j
        · by_cases hj : (j : ℕ) < m
          · rw [hf1 j hj] at h'
            exact hab.1 (congrArg _ (Fin.ext h'))
          · rw [hf2 j hj] at h'
            omega
        · have := hιm j
          change (i : ℕ) = (ι j : Fin n) at h'
          omega
      · rw [hf2 i hi]
        rcases b with j | j
        · by_cases hj : (j : ℕ) < m
          · have h3 := hf1 j hj
            exact hle ⟨fun h => by rw [← h] at h3; omega, Or.inr (by rw [h3]; exact hj)⟩
          · exact absurd (congrArg Sum.inl (Fin.ext (by omega : (i : ℕ) = j))) hab.1
        · exact hιv j
    have hadj' : ∀ a b, (joinGraph (m + 1) N).Adj a b → G.Adj (f a) (f b) := fun a b hab =>
      hab.2.elim (hadj a b hab) fun h => (hadj b a hab.symm h).symm
    have hfi : Injective f := by
      intro a b hab
      by_contra hne
      by_cases hl : a.isLeft ∨ b.isLeft
      · exact (hadj' a b ⟨hne, hl⟩).ne hab
      · rcases a with a | a <;> rcases b with b | b <;> simp at hl
        exact hne (congrArg _ (ι.injective (Subtype.val_injective hab)))
    exact hG.1 (hN.of_embedding f hfi fun a b hab => hadj' a b hab)
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hdn : ∀ v, G.degree v ≤ n := fun v => by simpa using (G.degree_lt_card_verts v).le
  rcases le_total n m with hnm | hnm
  · have := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n))) => (hdn v).trans hnm
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  · have h1 : ∀ v : Fin n, G.degree v ≤ (m + N) + if (v : ℕ) < m then n else 0 := by
      intro v
      split_ifs with h
      · exact (hdn v).trans (by omega)
      · exact (hdeg v (by omega)).trans (by omega)
    have h2 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n))) => h1 v
    have h3 : #{v : Fin n | (v : ℕ) < m} ≤ m := by
      refine (card_le_card_of_injOn (t := range m) (fun w : Fin n => (w : ℕ)) ?_
        (Fin.val_injective.injOn)).trans (card_range m).le
      intro w hw
      simpa using hw
    rw [sum_add_distrib, ← sum_filter] at h2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    nlinarith

end LaneMorrisonIsolated
