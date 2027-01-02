import Conjectures.ChenPrescribedParityMarker.Paths

/-!
# Meshes

A mesh consists of disjoint rows and of disjoint gates, such that any two rows are joined by a gate.
A large haven controls a large mesh.  Doubling the graph turns the rows and the gates into pairwise
adjacent disjoint connected sets.
-/

namespace ChenPrescribedParityMarker

/-- Rows `A i` for `i < M` and gates `B k`.  The gate of two rows `u, f` is `B (key u f)`. -/
structure Mesh {V : Type} (G : SimpleGraph V) (M : ℕ) where
  A : ℕ → List V
  B : ℕ × ℕ → List V
  key : ℕ → ℕ → ℕ × ℕ
  rowPath : ∀ i < M, (A i).Nodup ∧ (A i).IsChain G.Adj
  rowNe : ∀ i < M, A i ≠ []
  rowDisj : ∀ i < M, ∀ j < M, i ≠ j → ∀ v ∈ A i, v ∉ A j
  gatePath : ∀ u < M, ∀ f < M, u ≠ f → (B (key u f)).Nodup ∧ (B (key u f)).IsChain G.Adj
  gateDisj : ∀ u < M, ∀ f < M, u ≠ f → ∀ u' < M, ∀ f' < M, u' ≠ f' → key u f ≠ key u' f' →
    ∀ v ∈ B (key u f), v ∉ B (key u' f')
  meet1 : ∀ u < M, ∀ f < M, u ≠ f → ∃ v ∈ B (key u f), v ∈ A u
  meet2 : ∀ u < M, ∀ f < M, u ≠ f → ∃ v ∈ B (key u f), v ∈ A f
  inj : ∀ u < M, ∀ f < M, u ≠ f → ∀ f' < M, u ≠ f' → key u f = key u f' → f = f'
  own : ∀ u < M, ∀ f < M, u ≠ f → (key u f).1 = u ∨ (key u f).1 = f

/-- All rows but at most `S.card` meet the value of the haven at `S`. -/
def Mesh.Compat {V : Type} {G G' : SimpleGraph V} {M θ : ℕ} (m : Mesh G M) (h : Haven G' θ)
    (q : ℕ) : Prop :=
  ∀ S : Finset V, S.card < q → ∀ T : Finset ℕ,
    (∀ i ∈ T, i < M ∧ ∀ v ∈ m.A i, v ∉ h.β S) → T.card ≤ S.card

/-- A connected set that contains a path on which the disjointness can be tested. -/
lemma conn_list {V : Type} {G : SimpleGraph V} {K P : Set V} (hK : Conn G K) {x : V} (hx : x ∈ K)
    (hP : ∃ z ∈ P, z ∈ K) : ∃ l : List V, (l.Nodup ∧ l.IsChain G.Adj) ∧ x ∈ l ∧ (∃ z ∈ P, z ∈ l) ∧
      ∀ v ∈ l, v ∈ K := by
  obtain ⟨z, hz, hzK⟩ := hP
  obtain ⟨l, hl, hlK⟩ := conn_lp hK hx hzK
  exact ⟨l, ⟨hl.1, hl.2.1⟩, hl.start_mem, ⟨z, hz, hl.end_mem⟩, hlK⟩

theorem mesh (M q : ℕ) (hM : 2 ≤ M) : ∃ θ0 : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ), θ0 ≤ θ → ∃ m : Mesh G M, m.Compat h q := by
  classical
  obtain ⟨K, hK⟩ := transversal M (M * M)
  refine ⟨2 * (M * (K + q + 1)) + 2 * (K + q + 1), fun V _ G θ h hθ => ?_⟩
  set k := K + q + 1 with hk
  obtain ⟨P, hP, hPd⟩ := big_sets h k M (by omega) (by omega) (h.conn ∅ (by simp))
  have hA : ∀ i, ∃ A : Finset V, i < M → (∀ a ∈ A, a ∈ P i) ∧ A.card = k ∧ Ind h A := by
    intro i
    by_cases hi : i < M
    · obtain ⟨A, hA⟩ := ext_ind h k {v | v ∈ P i} (by omega) (hP i hi).2 k le_rfl
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose A hA using hA
  have hC : ∀ e : ℕ × ℕ, ∃ C : V → List V, e.1 < M → e.2 < M →
      (∀ x ∈ A e.1, ((C x).Nodup ∧ (C x).IsChain G.Adj) ∧ x ∈ C x ∧ (∃ z ∈ P e.2, z ∈ C x)) ∧
      ∀ x ∈ A e.1, ∀ y ∈ A e.1, x ≠ y → ∀ v ∈ C x, v ∉ C y := by
    intro e
    by_cases h1 : e.1 < M
    · by_cases h2 : e.2 < M
      · obtain ⟨C, hC, hCd⟩ := linkage h k (A e.1) (hA _ h1).2.2 (hA _ h1).2.1 {v | v ∈ P e.2}
          (by omega) (hP _ h2).2
        have : ∀ x, ∃ l : List V, x ∈ A e.1 → (l.Nodup ∧ l.IsChain G.Adj) ∧ x ∈ l ∧
            (∃ z ∈ {v | v ∈ P e.2}, z ∈ l) ∧ ∀ v ∈ l, v ∈ C x := by
          intro x
          by_cases hx : x ∈ A e.1
          · obtain ⟨c1, c2, c3⟩ := hC x hx
            obtain ⟨l, hl⟩ := conn_list c2 c1 c3
            exact ⟨l, fun _ => hl⟩
          · exact ⟨[], fun h => absurd h hx⟩
        choose l hl using this
        refine ⟨l, fun _ _ => ⟨fun x hx => ⟨(hl x hx).1, (hl x hx).2.1, (hl x hx).2.2.1⟩, ?_⟩⟩
        intro x hx y hy hxy v hv hv'
        exact Set.disjoint_left.mp (hCd x hx y hy hxy) ((hl x hx).2.2.2 v hv) ((hl y hy).2.2.2 v hv')
      · exact ⟨fun _ => [], fun _ h => absurd h h2⟩
    · exact ⟨fun _ => [], fun h => absurd h h1⟩
  choose C hC using hC
  let E : Finset (ℕ × ℕ) := (Finset.range M ×ˢ Finset.range M).filter (fun e => e.1 < e.2)
  have memE : ∀ e, e ∈ E ↔ (e.1 < M ∧ e.2 < M) ∧ e.1 < e.2 := by
    intro e; simp [E]
  have hEc : E.card ≤ M * M := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have hPne : ∀ i < M, P i ≠ [] := by
    intro i hi h0
    obtain ⟨v, hv, _⟩ := (hP i hi).2 ∅ (by rw [Finset.card_empty]; omega)
    rw [h0] at hv; simp at hv
  rcases hK (ℕ × ℕ) V V E hEc (fun e a => {v | v ∈ C e a}) (fun e => A e.1) (fun e he => by
      rw [(hA _ ((memE e).1 he).1.1).2.1]; omega) with ⟨f, hf, hfd⟩ | hdense
  · -- the gates are chosen one for each pair
    let R : ℕ × ℕ → List V := fun e => match f e with
      | some a => C e a
      | none => []
    have hR : ∀ e ∈ E, ((R e).Nodup ∧ (R e).IsChain G.Adj) ∧ (∃ v ∈ R e, v ∈ P e.1) ∧
        (∃ v ∈ R e, v ∈ P e.2) := by
      intro e he
      obtain ⟨a, haA, hfa⟩ := hf e he
      obtain ⟨⟨h1, h2⟩, _⟩ := (memE e).1 he
      obtain ⟨c2, c1, z, hz, hzC⟩ := (hC e h1 h2).1 a haA
      have : R e = C e a := by simp [R, hfa]
      rw [this]
      exact ⟨c2, ⟨a, c1, (hA _ h1).1 a haA⟩, ⟨z, hzC, hz⟩⟩
    have hRd : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ v ∈ R e, v ∉ R e' := by
      intro e he e' he' hne v hv hv'
      obtain ⟨a, _, hfa⟩ := hf e he
      obtain ⟨b, _, hfb⟩ := hf e' he'
      simp only [R, hfa] at hv
      simp only [R, hfb] at hv'
      exact Set.disjoint_left.mp (hfd e he e' he' hne a b hfa hfb) hv hv'
    let key : ℕ → ℕ → ℕ × ℕ := fun u f => if u < f then (u, f) else (f, u)
    have k1 : ∀ u f, u < f → key u f = (u, f) := fun u f h => by simp [key, h]
    have k2 : ∀ u f, f < u → key u f = (f, u) := fun u f h => by
      simp [key, Nat.not_lt.mpr h.le]
    have keyE : ∀ u < M, ∀ f < M, u ≠ f → key u f ∈ E := by
      intro u hu f hf huf
      rcases Nat.lt_or_gt_of_ne huf with h | h
      · rw [k1 u f h]; exact (memE _).mpr ⟨⟨hu, hf⟩, h⟩
      · rw [k2 u f h]; exact (memE _).mpr ⟨⟨hf, hu⟩, h⟩
    refine ⟨{ A := P, B := R, key := key
              rowPath := fun i hi => (hP i hi).1
              rowNe := hPne
              rowDisj := fun i hi j hj hij v hv hv' => hPd i hi j hj hij hv hv'
              gatePath := fun u hu f hf huf => (hR _ (keyE u hu f hf huf)).1
              gateDisj := fun u hu f hf huf u' hu' f' hf' huf' hne =>
                hRd _ (keyE u hu f hf huf) _ (keyE u' hu' f' hf' huf') hne
              meet1 := ?_, meet2 := ?_, inj := ?_, own := ?_ }, ?_⟩
    · intro u hu f hf huf
      have := hR _ (keyE u hu f hf huf)
      rcases Nat.lt_or_gt_of_ne huf with h | h
      · rw [k1 u f h] at this ⊢; exact this.2.1
      · rw [k2 u f h] at this ⊢; exact this.2.2
    · intro u hu f hf huf
      have := hR _ (keyE u hu f hf huf)
      rcases Nat.lt_or_gt_of_ne huf with h | h
      · rw [k1 u f h] at this ⊢; exact this.2.2
      · rw [k2 u f h] at this ⊢; exact this.2.1
    · intro u _ f _ huf f' _ huf' h
      rcases Nat.lt_or_gt_of_ne huf with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne huf' with h2 | h2
      · rw [k1 u f h1, k1 u f' h2] at h; exact (Prod.ext_iff.mp h).2
      · rw [k1 u f h1, k2 u f' h2] at h
        have := Prod.ext_iff.mp h; simp only at this; omega
      · rw [k2 u f h1, k1 u f' h2] at h
        have := Prod.ext_iff.mp h; simp only at this; omega
      · rw [k2 u f h1, k2 u f' h2] at h; exact (Prod.ext_iff.mp h).1
    · intro u _ f _ huf
      rcases Nat.lt_or_gt_of_ne huf with h | h
      · rw [k1 u f h]; exact Or.inl rfl
      · rw [k2 u f h]; exact Or.inr rfl
    · intro S hS T hT
      have hTe : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hi, hcon⟩ := hT i hi
        obtain ⟨v, hv, hvS⟩ := (hP i hi).2 S (by omega)
        exact hcon v hv hvS
      rw [hTe]; simp
  · -- two families that cross completely
    obtain ⟨e, he, e', he', _, T1, hT1, T2, hT2, hc1, hc2, hmeet⟩ := hdense
    obtain ⟨a, ha, hai⟩ := enum T1 M (by omega) hc1
    obtain ⟨b, hb, hbi⟩ := enum T2 M (by omega) hc2
    have he := ((memE e).1 he).1
    have he' := ((memE e').1 he').1
    have Ca := hC e he.1 he.2
    have Cb := hC e' he'.1 he'.2
    have hm : ∀ i < M, ∀ j < M, ∃ v, v ∈ C e (a i) ∧ v ∈ C e' (b j) := by
      intro i hi j hj
      exact Set.not_disjoint_iff.mp (hmeet _ (ha i hi) _ (hb j hj))
    refine ⟨{ A := fun i => C e (a i), B := fun k => C e' (b k.2), key := fun _ f => (f, f)
              rowPath := fun i hi => (Ca.1 _ (hT1 (ha i hi))).1
              rowNe := ?_
              rowDisj := fun i hi j hj hij => Ca.2 _ (hT1 (ha i hi)) _ (hT1 (ha j hj))
                (fun h => hij (hai i hi j hj h))
              gatePath := fun u _ f hf _ => (Cb.1 _ (hT2 (hb f hf))).1
              gateDisj := fun u _ f hf _ u' _ f' hf' _ hne => Cb.2 _ (hT2 (hb f hf)) _
                (hT2 (hb f' hf')) (fun h => hne (by rw [hbi f hf f' hf' h]))
              meet1 := ?_, meet2 := ?_, inj := ?_, own := ?_ }, ?_⟩
    · intro i hi h0
      have := (Ca.1 _ (hT1 (ha i hi))).2.1
      rw [h0] at this; simp at this
    · intro u hu f hf _
      obtain ⟨v, h1, h2⟩ := hm u hu f hf
      exact ⟨v, h2, h1⟩
    · intro u _ f hf _
      obtain ⟨v, h1, h2⟩ := hm f hf f hf
      exact ⟨v, h2, h1⟩
    · intro u _ f _ _ f' _ _ h; exact (Prod.ext_iff.mp h).1
    · intro u _ f _ _; exact Or.inr rfl
    · intro S hS T hT
      refine le_trans ?_ ((hA e.1 he.1).2.2 S)
      apply Finset.card_le_card_of_injOn a
      · intro i hi
        obtain ⟨hi, hn⟩ := hT i hi
        exact mem_beh.mpr ⟨hT1 (ha i hi), hn (a i) (Ca.1 _ (hT1 (ha i hi))).2.1⟩
      · intro i hi j hj hij
        exact hai i (hT i hi).1 j (hT j hj).1 hij

section Doubled

variable {V : Type} {G : SimpleGraph V} {M : ℕ} (m : Mesh G M)

/-- The gates owned by row `i`. -/
def Mesh.Q (i : ℕ) : Set V :=
  {v | ∃ u f, u < M ∧ f < M ∧ u ≠ f ∧ (m.key u f).1 = i ∧ v ∈ m.B (m.key u f)}

/-- Row `i` in the first layer and its gates in the second. -/
def Mesh.D (i : ℕ) : Set (V × Bool) := lay {v | v ∈ m.A i} false ∪ lay (m.Q i) true

lemma Mesh.Q_disj {i j : ℕ} (hij : i ≠ j) {v : V} (h : v ∈ m.Q i) : v ∉ m.Q j := by
  rintro ⟨u', f', hu', hf', huf', hk', hv'⟩
  obtain ⟨u, f, hu, hf, huf, hk, hv⟩ := h
  exact m.gateDisj u hu f hf huf u' hu' f' hf' huf' (fun e => hij (by rw [← hk, ← hk', e])) v hv hv'

lemma Mesh.D_conn {i : ℕ} (hi : i < M) : Conn (Hg G) (m.D i) := by
  have hrow : Conn G {v | v ∈ m.A i} := list_conn _ (m.rowPath i hi).2
  have h : m.D i = lay {v | v ∈ m.A i} false ∪ ⋃ k ∈ {k : ℕ × ℕ | ∃ u f, u < M ∧ f < M ∧ u ≠ f ∧
      (m.key u f).1 = i ∧ k = m.key u f}, lay {v | v ∈ m.B k} true := by
    ext ⟨v, b⟩
    simp only [Mesh.D, Set.mem_union, lay, Set.mem_ofPred_eq, Mesh.Q, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (h | ⟨⟨u, f, hu, hf, huf, hk, hv⟩, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨u, f, hu, hf, huf, hk, rfl⟩, hv, hb⟩
    · rintro (h | ⟨_, ⟨u, f, hu, hf, huf, hk, rfl⟩, hv, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨u, f, hu, hf, huf, hk, hv⟩, hb⟩
  rw [h]
  apply conn_biUnion
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (m.rowNe i hi)
    exact ⟨(v, false), hv, rfl⟩
  · rintro _ ⟨u, f, hu, hf, huf, hk, rfl⟩
    have hB : Conn G {v | v ∈ m.B (m.key u f)} := list_conn _ (m.gatePath u hu f hf huf).2
    rcases m.own u hu f hf huf with h1 | h1
    · obtain ⟨v, hv, hv'⟩ := m.meet1 u hu f hf huf
      have : u = i := h1.symm.trans hk
      subst this
      exact lay_twin hrow hB hv' hv
    · obtain ⟨v, hv, hv'⟩ := m.meet2 u hu f hf huf
      have : f = i := h1.symm.trans hk
      subst this
      exact lay_twin hrow hB hv' hv
  · exact lay_conn hrow _

lemma Mesh.D_disj {i j : ℕ} (hi : i < M) (hj : j < M) (hij : i ≠ j) :
    Disjoint (m.D i) (m.D j) := by
  rw [Set.disjoint_left]
  rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · exact m.rowDisj i hi j hj hij _ h1 h3
  · rw [h2] at h4; cases h4
  · rw [h2] at h4; cases h4
  · exact m.Q_disj hij h1 h3

lemma Mesh.D_adj {i j : ℕ} (hi : i < M) (hj : j < M) (hij : i ≠ j) :
    ∃ a ∈ m.D i, ∃ b ∈ m.D j, (Hg G).Adj a b := by
  rcases m.own i hi j hj hij with h1 | h1
  · obtain ⟨v, hv, hv'⟩ := m.meet2 i hi j hj hij
    exact ⟨(v, true), Or.inr ⟨⟨i, j, hi, hj, hij, h1, hv⟩, rfl⟩, (v, false), Or.inl ⟨hv', rfl⟩,
      Or.inr ⟨rfl, by simp⟩⟩
  · obtain ⟨v, hv, hv'⟩ := m.meet1 i hi j hj hij
    exact ⟨(v, false), Or.inl ⟨hv', rfl⟩, (v, true), Or.inr ⟨⟨i, j, hi, hj, hij, h1, hv⟩, rfl⟩,
      Or.inr ⟨rfl, by simp⟩⟩

end Doubled

/-- A list that meets many disjoint sets has a member with many of them met on either side. -/
lemma median {V : Type} (L : ℕ) (l : List V) (F : Finset ℕ) (t : ℕ → V)
    (hinj : ∀ f ∈ F, ∀ f' ∈ F, t f = t f' → f = f') (ht : ∀ f ∈ F, t f ∈ l)
    (hF : 2 * L + 1 ≤ F.card) :
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ (∃ F1 ⊆ F, L ≤ F1.card ∧ ∀ f ∈ F1, t f ∈ l1) ∧
      ∃ F2 ⊆ F, L ≤ F2.card ∧ ∀ f ∈ F2, t f ∈ l2 := by
  classical
  obtain ⟨l1, a, l2, hl, h1, h2⟩ := prefix_split
    (fun l' => L + 1 ≤ (F.filter (fun f => t f ∈ l')).card) l (by simp) (by
      rw [Finset.filter_true_of_mem ht]; omega)
  have hone : (F.filter (fun f => t f = a)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro f hf f' hf'
    have hf := Finset.mem_filter.mp hf
    have hf' := Finset.mem_filter.mp hf'
    exact hinj f hf.1 f' hf'.1 (hf.2.trans hf'.2.symm)
  have h3 : (F.filter (fun f => t f ∈ l1 ++ [a])).card ≤ (F.filter (fun f => t f ∈ l1)).card +
      (F.filter (fun f => t f = a)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_union, List.mem_append, List.mem_singleton] at hf ⊢
    tauto
  have h4 : F.card ≤ (F.filter (fun f => t f ∈ l1)).card +
      (F.filter (fun f => t f = a)).card + (F.filter (fun f => t f ∈ l2)).card := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    intro f hf
    have := ht f hf
    rw [hl] at this
    simp only [Finset.mem_filter, Finset.mem_union, List.mem_append, List.mem_cons] at this ⊢
    tauto
  refine ⟨l1, a, l2, hl, ⟨_, Finset.filter_subset _ _, ?_, fun f hf => (Finset.mem_filter.mp hf).2⟩,
    ⟨_, Finset.filter_subset _ _, ?_, fun f hf => (Finset.mem_filter.mp hf).2⟩⟩
  · omega
  · omega

/-- Row `u` splits at its port `a u`, and at least `L` gates start on either side. -/
structure Ports {V : Type} {G : SimpleGraph V} {M : ℕ} (m : Mesh G M) (L : ℕ) where
  a : ℕ → V
  side : ℕ → Bool → List V
  row : ∀ u < M, m.A u = (side u false).reverse ++ a u :: side u true
  many : ∀ u < M, ∀ b, ∃ F : Finset ℕ, L ≤ F.card ∧
    ∀ f ∈ F, f < M ∧ u ≠ f ∧ ∃ v ∈ side u b, v ∈ m.B (m.key u f)

lemma exists_ports {V : Type} {G : SimpleGraph V} {M : ℕ} (m : Mesh G M) (L : ℕ)
    (hL : 2 * L + 2 ≤ M) : Nonempty (Ports m L) := by
  classical
  have h : ∀ u, ∃ (a : V) (s : Bool → List V), u < M → m.A u = (s false).reverse ++ a :: s true ∧
      ∀ b, ∃ F : Finset ℕ, L ≤ F.card ∧ ∀ f ∈ F, f < M ∧ u ≠ f ∧ ∃ v ∈ s b, v ∈ m.B (m.key u f) := by
    intro u
    by_cases hu : u < M
    · have hF : ∀ f ∈ (Finset.range M).erase u, ∃ v ∈ m.B (m.key u f), v ∈ m.A u := by
        intro f hf
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hf
        exact m.meet1 u hu f (Finset.mem_range.mp h2) h1.symm
      obtain ⟨v0, _⟩ := List.exists_mem_of_ne_nil _ (m.rowNe u hu)
      have : Nonempty V := ⟨v0⟩
      choose! t ht1 ht2 using hF
      obtain ⟨l1, a, l2, hl, ⟨F1, g1, g2, g3⟩, ⟨F2, k1, k2, k3⟩⟩ :=
        median L (m.A u) ((Finset.range M).erase u) t (by
          intro f hf f' hf' e
          obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hf
          obtain ⟨h1', h2'⟩ := Finset.mem_erase.mp hf'
          have h2 := Finset.mem_range.mp h2
          have h2' := Finset.mem_range.mp h2'
          by_contra hne
          exact m.gateDisj u hu f h2 h1.symm u hu f' h2' h1'.symm
            (fun e => hne (m.inj u hu f h2 h1.symm f' h2' h1'.symm e)) _ (ht1 f hf)
            (e ▸ ht1 f' hf')) ht2 (by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]; omega)
      refine ⟨a, fun b => if b then l2 else l1.reverse, fun _ => ⟨by simpa using hl, ?_⟩⟩
      intro b
      cases b
      · refine ⟨F1, g2, fun f hf => ?_⟩
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp (g1 hf)
        exact ⟨Finset.mem_range.mp h2, h1.symm, t f, by simpa using g3 f hf, ht1 f (g1 hf)⟩
      · refine ⟨F2, k2, fun f hf => ?_⟩
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp (k1 hf)
        exact ⟨Finset.mem_range.mp h2, h1.symm, t f, by simpa using k3 f hf, ht1 f (k1 hf)⟩
    · have : Nonempty V := by
        have h0 : 0 < M := by omega
        obtain ⟨v0, _⟩ := List.exists_mem_of_ne_nil _ (m.rowNe 0 h0)
        exact ⟨v0⟩
      exact ⟨Classical.arbitrary V, fun _ => [], fun h => absurd h hu⟩
  choose a s h using h
  exact ⟨⟨a, s, fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩⟩

section PortFacts

variable {V : Type} {G : SimpleGraph V} {M L : ℕ} {m : Mesh G M} (p : Ports m L)

lemma Ports.mem {u : ℕ} (hu : u < M) : p.a u ∈ m.A u := by rw [p.row u hu]; simp

lemma Ports.side_sub {u : ℕ} (hu : u < M) {b : Bool} {v : V} (hv : v ∈ p.side u b) : v ∈ m.A u := by
  rw [p.row u hu]; cases b <;> simp [hv]

lemma Ports.inj {u u' : ℕ} (hu : u < M) (hu' : u' < M) (h : p.a u = p.a u') : u = u' := by
  by_contra hne
  exact m.rowDisj u hu u' hu' hne _ (p.mem hu) (h ▸ p.mem hu')

/-- The path that leaves the port on the side `b`. -/
lemma Ports.side_path {u : ℕ} (hu : u < M) (b : Bool) :
    (p.a u :: p.side u b).Nodup ∧ (p.a u :: p.side u b).IsChain G.Adj := by
  have h := m.rowPath u hu
  rw [p.row u hu] at h
  cases b
  · have h1 : ((p.side u false).reverse ++ [p.a u]).Nodup := h.1.sublist (by simp)
    have h2 : ((p.side u false).reverse ++ [p.a u]).IsChain G.Adj := by
      have := h.2
      rw [show (p.side u false).reverse ++ p.a u :: p.side u true =
        ((p.side u false).reverse ++ [p.a u]) ++ p.side u true by simp] at this
      exact this.left_of_append
    have e : p.a u :: p.side u false = ((p.side u false).reverse ++ [p.a u]).reverse := by simp
    rw [e]
    refine ⟨List.nodup_reverse.mpr h1, ?_⟩
    rw [List.isChain_reverse]
    exact h2.imp (fun _ _ h => h.symm)
  · exact ⟨h.1.sublist (by simp), h.2.right_of_append⟩

lemma Ports.side_disj {u : ℕ} (hu : u < M) {v : V} (h : v ∈ p.side u false)
    (h' : v ∈ p.side u true) : False := by
  have h1 := (m.rowPath u hu).1
  rw [p.row u hu] at h1
  exact (List.nodup_append.mp h1).2.2 v (by simpa using h) v (by simp [h']) rfl

end PortFacts

end ChenPrescribedParityMarker
