import Conjectures.GraphicalDistFamily.Basic

/-! Acyclic orientations of an ordered graph in which every vertex is joined to the
first ten vertices. Each is determined by its early indegrees, which are arbitrary
numbers between zero and the number of earlier neighbours. -/

namespace GraphicalDistFamily

/-- Two distinct vertices are adjacent when one of them is among the first ten. -/
def cliqueGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val < 10 ∨ j.val < 10)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {n : ℕ}

/-- The arcs among the first `n` vertices. -/
def restrict (E : Fin (n+1) → Fin (n+1) → Bool) (i j : Fin n) : Bool := E i.castSucc j.castSucc

/-- The number of vertices among the first ten that point into `i`. -/
def score (E : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val < 10 ∧ E j i = true).card

theorem restrict_good {E : Fin (n+1) → Fin (n+1) → Bool} (h : Good (cliqueGraph (n+1)) E) :
    Good (cliqueGraph n) (restrict E) := by
  obtain ⟨o,r,inc⟩ := h
  refine ⟨fun i j => ?_, fun i => r i.castSucc, fun i j e => inc _ _ e⟩
  have := o i.castSucc j.castSucc
  simpa [cliqueGraph, restrict] using this

theorem early_castSucc (E : Fin (n+1) → Fin (n+1) → Bool) (i : Fin n) :
    earlyValue E i.castSucc = earlyValue (restrict E) i := by
  unfold earlyValue
  symm
  refine Finset.card_bij (fun j _ => j.castSucc) ?_ (fun _ _ _ _ e => Fin.castSucc_injective _ e) ?_
  · intro j hj
    obtain ⟨-,lt,e⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt, e⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have lt : j.val < n := (Fin.lt_def.mp hj.1).trans i.isLt
    exact ⟨⟨j.val,lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

theorem early_last (E : Fin (n+1) → Fin (n+1) → Bool) :
    earlyValue E (Fin.last n) =
      (Finset.univ.filter fun i : Fin n => E i.castSucc (Fin.last n) = true).card := by
  unfold earlyValue
  symm
  refine Finset.card_bij (fun j _ => j.castSucc) ?_ (fun _ _ _ _ e => Fin.castSucc_injective _ e) ?_
  · intro j hj
    simpa [Fin.castSucc_lt_last] using hj
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val,hj.1⟩, by simpa using hj.2, rfl⟩

theorem last_arc_iff {E : Fin (n+1) → Fin (n+1) → Bool} (h : Good (cliqueGraph (n+1)) E)
    (i : Fin n) : E i.castSucc (Fin.last n) = true ↔
      i.val < 10 ∧ score (restrict E) i < earlyValue E (Fin.last n) := by
  obtain ⟨o,r,inc⟩ := h
  have adj : ∀ j : Fin n, j.val < 10 →
      E j.castSucc (Fin.last n) = true ∨ E (Fin.last n) j.castSucc = true := fun j hj =>
    (o _ _).1.mp ⟨(Fin.castSucc_lt_last j).ne, Or.inl hj⟩
  rw [early_last]
  constructor
  · intro e
    have i10 : i.val < 10 := by
      have := ((o _ _).1.mpr (Or.inl e)).2
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at *
      omega
    refine ⟨i10, Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩)⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine (adj j hj.1).resolve_right fun e' => ?_
      linarith [inc _ _ e, inc _ _ e', inc _ _ hj.2]
    · simpa using e
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ e' => lt_irrefl _ (inc _ _ e')
  · rintro ⟨i10,lt⟩
    by_contra ne
    have back := (adj i i10).resolve_left ne
    refine absurd lt (not_lt.mpr (Finset.card_le_card fun j hj => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have j10 : j.val < 10 := by
      have := ((o _ _).1.mpr (Or.inl hj)).2
      have := j.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at *
      omega
    have r1 := inc _ _ hj
    have r2 := inc _ _ back
    have ij : j ≠ i := by rintro rfl; linarith
    refine ⟨j10, ((o j.castSucc i.castSucc).1.mp
      ⟨fun e => ij (Fin.castSucc_injective _ e), Or.inl j10⟩).resolve_right fun e => ?_⟩
    linarith [inc _ _ e]

/-- Add a last vertex that receives an arc from the `t` lowest of the first ten. -/
def extend (E : Fin n → Fin n → Bool) (t : ℕ) : Fin (n+1) → Fin (n+1) → Bool :=
  Fin.lastCases (Fin.lastCases false fun j => decide (j.val < 10 ∧ ¬ score E j < t))
    fun i => Fin.lastCases (decide (i.val < 10 ∧ score E i < t)) fun j => E i j

@[simp] theorem extend_old (E : Fin n → Fin n → Bool) (t : ℕ) (i j : Fin n) :
    extend E t i.castSucc j.castSucc = E i j := by simp [extend]

@[simp] theorem extend_in (E : Fin n → Fin n → Bool) (t : ℕ) (i : Fin n) :
    extend E t i.castSucc (Fin.last n) = decide (i.val < 10 ∧ score E i < t) := by simp [extend]

@[simp] theorem extend_out (E : Fin n → Fin n → Bool) (t : ℕ) (i : Fin n) :
    extend E t (Fin.last n) i.castSucc = decide (i.val < 10 ∧ ¬ score E i < t) := by
  simp [extend]

@[simp] theorem extend_last (E : Fin n → Fin n → Bool) (t : ℕ) :
    extend E t (Fin.last n) (Fin.last n) = false := by simp [extend]

theorem extend_restrict {E : Fin (n+1) → Fin (n+1) → Bool} (h : Good (cliqueGraph (n+1)) E) :
    extend (restrict E) (earlyValue E (Fin.last n)) = E := by
  have key := last_arc_iff h
  obtain ⟨o,r,inc⟩ := h
  funext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [extend_last]
    by_contra e
    exact lt_irrefl _ (inc _ _ (by simpa using Ne.symm e))
  · rw [extend_out, Bool.eq_iff_iff, decide_eq_true_eq]
    have a := o j.castSucc (Fin.last n)
    rw [key j] at a
    constructor
    · rintro ⟨h1,h2⟩
      exact (a.1.mp ⟨(Fin.castSucc_lt_last j).ne, Or.inl h1⟩).resolve_left fun e => h2 e.2
    · intro e
      have j10 := (a.1.mpr (Or.inr e)).2
      have := j.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at j10
      have j10' : j.val < 10 := by omega
      exact ⟨j10', fun e' => a.2 ⟨⟨j10',e'⟩,e⟩⟩
  · rw [extend_in, Bool.eq_iff_iff, decide_eq_true_eq]
    exact (key i).symm
  · rw [extend_old]; rfl

theorem score_lt {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) {i j : Fin n}
    (hi : i.val < 10) (e : E i j = true) : score E i < score E j := by
  obtain ⟨o,r,inc⟩ := h
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have a := inc _ _ hk.2
    have b := inc _ _ e
    refine ⟨hk.1, ((o k j).1.mp ⟨?_, Or.inl hk.1⟩).resolve_right fun e' => ?_⟩
    · rintro rfl; linarith
    · linarith [inc _ _ e']
  · simpa using ⟨hi,e⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ e' => lt_irrefl _ (inc _ _ e')

theorem card_first (n : ℕ) :
    (Finset.univ.filter fun i : Fin n => i.val < 10).card = min n 10 := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun i : Fin n => i.val < 10).map Fin.valEmbedding =
      Finset.range (min n 10) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i,h,e⟩ => e ▸ ⟨i.isLt,h⟩, fun h => ⟨⟨k,h.1⟩,h.2,rfl⟩⟩
  rw [this, Finset.card_range]

theorem card_score_lt {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) {t : ℕ}
    (ht : t ≤ min n 10) :
    (Finset.univ.filter fun i : Fin n => i.val < 10 ∧ score E i < t).card = t := by
  set A := Finset.univ.filter fun i : Fin n => i.val < 10 with hA
  have inj : Set.InjOn (score E) A := by
    intro i hi j hj e
    simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    by_contra ne
    rcases (h.1 i j).1.mp ⟨ne, Or.inl hi⟩ with a | a
    · exact absurd e (score_lt h hi a).ne
    · exact absurd e.symm (score_lt h hj a).ne
  have img : A.image (score E) = Finset.range (min n 10) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range, ← card_first n]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, hi, ?_⟩)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        obtain ⟨r,inc⟩ := h.2
        exact fun _ e' => lt_irrefl _ (inc _ _ e')
    · rw [Finset.card_image_of_injOn inj, Finset.card_range, hA, card_first]
  rw [← Finset.filter_filter, ← hA,
    ← Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have : (A.filter fun i => score E i < t).image (score E) = Finset.range t := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i,⟨-,hi⟩,rfl⟩; exact hi
    · intro hk
      have : k ∈ A.image (score E) := by rw [img, Finset.mem_range]; omega
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp this
      exact ⟨i,⟨hi,hk⟩,rfl⟩
  rw [this, Finset.card_range]

theorem exists_threshold {α : Type*} (r : α → ℤ) (A B : Finset α)
    (h : ∀ a ∈ A, ∀ b ∈ B, r a < r b) : ∃ θ, (∀ a ∈ A, r a < θ) ∧ ∀ b ∈ B, θ ≤ r b := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨a,_,ha⟩ := A.exists_max_image r hA
      exact ⟨r a+1, fun b hb => by linarith [ha b hb], by simp⟩
  · obtain ⟨b,hb,hb'⟩ := B.exists_min_image r hB
    exact ⟨r b, fun a ha => h a ha b hb, hb'⟩

theorem extend_good {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) (t : ℕ) :
    Good (cliqueGraph (n+1)) (extend E t) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [cliqueGraph]
    · have := j.isLt
      have ne := (Fin.castSucc_lt_last j).ne'
      simp only [cliqueGraph, extend_out, extend_in, decide_eq_true_eq, Fin.val_castSucc,
        Fin.val_last, ne, ne_eq, not_false_eq_true, true_and]
      constructor <;> [constructor; skip] <;> omega
    · have := i.isLt
      have ne := (Fin.castSucc_lt_last i).ne
      simp only [cliqueGraph, extend_out, extend_in, decide_eq_true_eq, Fin.val_castSucc,
        Fin.val_last, ne, ne_eq, not_false_eq_true, true_and]
      constructor <;> [constructor; skip] <;> omega
    · simpa [cliqueGraph] using h.1 i j
  · have sc := fun (i j : Fin n) (hi : i.val < 10) (e : E i j = true) => score_lt h hi e
    obtain ⟨o,r,inc⟩ := h
    obtain ⟨θ,h1,h2⟩ := exists_threshold r
      (Finset.univ.filter fun i : Fin n => i.val < 10 ∧ score E i < t)
      (Finset.univ.filter fun i : Fin n => i.val < 10 ∧ ¬ score E i < t) (by
        intro i hi j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        rcases (o i j).1.mp ⟨by rintro rfl; exact hj.2 hi.2, Or.inl hi.1⟩ with e | e
        · exact inc _ _ e
        · have := sc _ _ hj.1 e; omega)
    refine ⟨Fin.lastCases (2*θ) fun i => 2*r i+1, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · intro e
      rw [extend_out, decide_eq_true_eq] at e
      have := h2 j (by simpa using e)
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; omega
    · intro e
      rw [extend_in, decide_eq_true_eq] at e
      have := h1 i (by simpa using e)
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; omega
    · intro e
      rw [extend_old] at e
      have := inc _ _ e
      simp only [Fin.lastCases_castSucc]; omega

theorem values_subset_succ (E : Fin (n+1) → Fin (n+1) → Bool) (S : Finset ℕ) :
    positiveValues E ⊆ S ↔ positiveValues (restrict E) ⊆ S ∧
      (earlyValue E (Fin.last n) = 0 ∨ earlyValue E (Fin.last n) ∈ S) := by
  have gen : ∀ {m} (F : Fin m → Fin m → Bool), positiveValues F ⊆ S ↔
      ∀ i, earlyValue F i = 0 ∨ earlyValue F i ∈ S := by
    intro m F
    constructor
    · intro h i
      by_cases z : earlyValue F i = 0
      · exact Or.inl z
      · exact Or.inr (h ((mem_positiveValues _ _).mpr ⟨z,i,rfl⟩))
    · intro h k hk
      obtain ⟨z,i,rfl⟩ := (mem_positiveValues _ _).mp hk
      exact (h i).resolve_left z
  rw [gen, gen, Fin.forall_fin_succ']
  simp only [early_castSucc]

/-- The number of orientations whose positive early indegrees all lie in `S`. -/
theorem clique_count (S : Finset ℕ) (n : ℕ) :
    ((goodSet (cliqueGraph n)).filter fun E => positiveValues E ⊆ S).card =
      ∏ k ∈ Finset.range n, (1 + (S.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, Finset.card_eq_one]
    refine ⟨fun i => i.elim0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.mem_filter, mem_goodSet]
      exact ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, by simp [positiveValues]⟩
    · exact fun E _ => funext fun i => i.elim0
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    have choices : (Finset.range (min n 10+1)).filter (fun t => t = 0 ∨ t ∈ S) =
        insert 0 (S.filter fun a => 1 ≤ a ∧ a ≤ min n 10) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      by_cases z : t = 0
      · simp [z]
      · simp only [z, false_or]
        constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by first | assumption | omega,
          by first | assumption | omega⟩
    have cc : ((Finset.range (min n 10+1)).filter (fun t => t = 0 ∨ t ∈ S)).card =
        1 + (S.filter fun a => 1 ≤ a ∧ a ≤ min n 10).card := by
      rw [choices, Finset.card_insert_of_notMem (by simp), add_comm]
    rw [← cc, ← Finset.card_product]
    refine Finset.card_nbij' (fun E => (restrict E, earlyValue E (Fin.last n)))
      (fun p => extend p.1 p.2) ?_ ?_ ?_ ?_
    · intro E hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet, Finset.mem_product,
        Finset.mem_range] at hE ⊢
      obtain ⟨g,s⟩ := hE
      obtain ⟨s1,s2⟩ := (values_subset_succ E S).mp s
      refine ⟨⟨restrict_good g,s1⟩, Nat.lt_succ_of_le ?_, s2⟩
      rw [early_last, ← card_first n]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ((last_arc_iff g i).mp hi).1
    · rintro ⟨E,t⟩ hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet, Finset.mem_product,
        Finset.mem_range] at hE ⊢
      obtain ⟨⟨g,s1⟩,ht,s2⟩ := hE
      refine ⟨extend_good g t, (values_subset_succ _ S).mpr ⟨?_, ?_⟩⟩
      · rwa [show restrict (extend E t) = E from funext₂ fun i j => extend_old E t i j]
      · rw [early_last]
        simp only [extend_in, decide_eq_true_eq]
        rwa [card_score_lt g (Nat.le_of_lt_succ ht)]
    · intro E hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet] at hE
      exact extend_restrict hE.1
    · rintro ⟨E,t⟩ hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet, Finset.mem_product,
        Finset.mem_range] at hE
      refine Prod.ext (funext₂ fun i j => extend_old E t i j) ?_
      simp only [early_last, extend_in, decide_eq_true_eq]
      exact card_score_lt hE.1.1 (Nat.le_of_lt_succ hE.2.1)

end GraphicalDistFamily
