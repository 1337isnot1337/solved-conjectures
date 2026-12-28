import Conjectures.GorensteinHilbertMinima.MacaulayBound
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Initial segments of monomials

`Seg l s` holds for the first `s` monomials of degree `l` in colexicographic order. The divisors
of degree `l` of the first `s` monomials of degree `l + 1` are among the first `shad l s`
monomials. So every sequence that satisfies Macaulay's bound counts an order ideal.
-/

namespace GorensteinHilbertMinima

/-- The number of monomials of degree `l` in `v` variables. -/
local notation "mc" => Nat.multichoose

variable {V : ℕ}

/-- `m` is a monomial of degree `l` in the first `v` variables. -/
def InVars (l v : ℕ) (m : Fin V → ℕ) : Prop := deg m = l ∧ ∀ i : Fin V, v ≤ i → m i = 0

/-- `m` is one of the first `s` monomials of degree `l`. -/
def Seg : ℕ → ℕ → (Fin V → ℕ) → Prop
  | 0, s, m => 1 ≤ s ∧ m = 0
  | l + 1, s, m =>
    let v := Nat.findGreatest (fun v ↦ mc v (l + 1) ≤ s) s
    InVars (l + 1) v m ∨ ∃ h : v < V, 1 ≤ m ⟨v, h⟩ ∧ Seg l (s - mc v (l + 1)) (dec m ⟨v, h⟩)

lemma findGreatest_mc {l v a : ℕ} (ha : a < mc (v + 1) l) :
    Nat.findGreatest (fun v' ↦ mc v' (l + 1) ≤ mc v (l + 1) + a) (mc v (l + 1) + a) = v := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ ↦ by omega, fun n hn _ ↦ ?_⟩
  · have := le_mc v l
    omega
  · have h1 := mc_mono (show v + 1 ≤ n from hn) (l + 1)
    rw [mc_succ] at h1
    omega

lemma seg_step {l v a : ℕ} (ha : a < mc (v + 1) l) (m : Fin V → ℕ) :
    Seg (l + 1) (mc v (l + 1) + a) m ↔ InVars (l + 1) v m ∨
      ∃ h : v < V, 1 ≤ m ⟨v, h⟩ ∧ Seg l a (dec m ⟨v, h⟩) := by
  rw [Seg, findGreatest_mc ha, Nat.add_sub_cancel_left]

lemma not_seg_zero (l : ℕ) (m : Fin V → ℕ) : ¬ Seg l 0 m := by
  induction l generalizing m with
  | zero => simp [Seg]
  | succ l ih =>
    have h := seg_step (l := l) (v := 0) (mc_pos 0 l) m
    simp only [Nat.multichoose_zero_succ, add_zero] at h
    rw [h]
    rintro (h1 | ⟨_, _, h1⟩)
    · have : deg m = 0 := Finset.sum_eq_zero fun i _ ↦ h1.2 i (Nat.zero_le _)
      have := h1.1
      omega
    · exact ih _ h1

lemma seg_mc (l v : ℕ) (m : Fin V → ℕ) : Seg l (mc (v + 1) l) m ↔ InVars l (v + 1) m := by
  cases l with
  | zero =>
    simp only [Seg, Nat.multichoose_zero_right, le_refl, true_and, InVars]
    constructor
    · rintro rfl
      exact ⟨by simp [deg], fun _ _ ↦ rfl⟩
    · rintro ⟨h, -⟩
      funext i
      exact Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i)
  | succ l =>
    have h := seg_step (l := l) (v := v + 1) (mc_pos (v + 1) l) m
    rw [add_zero] at h
    rw [h]
    simp only [not_seg_zero, and_false, exists_false, or_false]

lemma inVars_step {l v : ℕ} (m : Fin V → ℕ) : InVars (l + 1) (v + 1) m ↔
    InVars (l + 1) v m ∨ ∃ h : v < V, 1 ≤ m ⟨v, h⟩ ∧ InVars l (v + 1) (dec m ⟨v, h⟩) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : ∃ h : v < V, 1 ≤ m ⟨v, h⟩
    · obtain ⟨h, h3⟩ := h
      have := deg_dec h3
      exact Or.inr ⟨h, h3, by omega, fun i hi ↦ by
        have := dec_le m ⟨v, h⟩ i
        rw [h2 i hi] at this
        exact Nat.le_zero.1 this⟩
    · refine Or.inl ⟨h1, fun i hi ↦ ?_⟩
      rcases hi.eq_or_lt with h4 | h4
      · by_contra h5
        have h6 : v < V := h4 ▸ i.2
        refine h ⟨h6, ?_⟩
        have : i = ⟨v, h6⟩ := Fin.ext h4.symm
        rw [← this]
        omega
      · exact h2 i h4
  · rintro (⟨h1, h2⟩ | ⟨h, h1, h2, h3⟩)
    · exact ⟨h1, fun i hi ↦ h2 i (by omega)⟩
    · have := deg_dec h1
      refine ⟨by omega, fun i hi ↦ ?_⟩
      have h4 := h3 i hi
      rwa [dec, Function.update_of_ne] at h4
      rintro rfl
      simp at hi

lemma seg_step_le {l v a : ℕ} (ha : a ≤ mc (v + 1) l) (m : Fin V → ℕ) :
    Seg (l + 1) (mc v (l + 1) + a) m ↔ InVars (l + 1) v m ∨
      ∃ h : v < V, 1 ≤ m ⟨v, h⟩ ∧ Seg l a (dec m ⟨v, h⟩) := by
  rcases ha.lt_or_eq with h | rfl
  · exact seg_step h m
  · rw [← mc_succ, seg_mc, inVars_step]
    simp only [seg_mc]

lemma Seg.inVars {l v a : ℕ} (ha : a ≤ mc (v + 1) l) {m : Fin V → ℕ} (h : Seg l a m) :
    InVars l (v + 1) m := by
  induction l generalizing a v m with
  | zero =>
    rw [← seg_mc]
    exact ⟨by simp, h.2⟩
  | succ l ih =>
    obtain ⟨w, a', rfl, ha'⟩ := exists_step l a
    have hw : InVars (l + 1) (w + 1) m := by
      rw [inVars_step]
      rcases (seg_step ha' m).1 h with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2, ih ha'.le h3⟩
    rcases Nat.lt_or_ge v w with h1 | h1
    · have h2 := mc_mono (show v + 1 ≤ w from h1) (l + 1)
      have h3 : mc (v + 1) (l + 1) = mc w (l + 1) := by omega
      have h4 : a' = 0 := by omega
      subst h4
      have h5 : Seg (l + 1) (mc (v + 1) (l + 1)) m := by rwa [h3]
      exact (seg_mc _ _ _).1 h5
    · exact ⟨hw.1, fun i hi ↦ hw.2 i (by omega)⟩

lemma Seg.deg_eq {l a : ℕ} {m : Fin V → ℕ} (h : Seg l a m) : deg m = l := by
  cases l with
  | zero => rw [h.2]; simp [deg]
  | succ l => exact (h.inVars (v := a) ((Nat.le_succ a).trans (le_mc _ _))).1

lemma Seg.mono {l a b : ℕ} (hab : a ≤ b) {m : Fin V → ℕ} (h : Seg l a m) : Seg l b m := by
  induction l generalizing a b m with
  | zero => exact ⟨h.1.trans hab, h.2⟩
  | succ l ih =>
    obtain ⟨v, a', rfl, ha'⟩ := exists_step l a
    obtain ⟨w, b', rfl, hb'⟩ := exists_step l b
    rcases lt_trichotomy v w with h1 | rfl | h1
    · have h2 : InVars (l + 1) (v + 1) m := h.inVars (by rw [mc_succ]; omega)
      exact (seg_step hb' m).2 (Or.inl ⟨h2.1, fun i hi ↦ h2.2 i (by omega)⟩)
    · rw [seg_step hb']
      rcases (seg_step ha' m).1 h with h2 | ⟨h2, h3, h4⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h3, ih (by omega) h4⟩
    · have h2 := mc_mono (show w + 1 ≤ v from h1) (l + 1)
      rw [mc_succ] at h2
      omega

/-- The divisors of an initial segment. -/
theorem Seg.dec_mem {l s : ℕ} {m : Fin V → ℕ} (h : Seg (l + 1) s m) {j : Fin V} (hj : 1 ≤ m j) :
    Seg l (shad l s) (dec m j) := by
  induction l generalizing s m j with
  | zero =>
    have h1 := h.deg_eq
    have h2 := deg_dec hj
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact absurd h (not_seg_zero _ _)
      · simp only [shad]
        omega
    · funext i
      exact Finset.sum_eq_zero_iff.1 (show deg (dec m j) = 0 by omega) i
        (Finset.mem_univ i)
  | succ l ih =>
    obtain ⟨v, a, rfl, ha⟩ := exists_step (l + 1) s
    have h0 : shad l a ≤ mc (v + 1) l := by
      cases l with
      | zero => simp [shad]
      | succ l => rw [← le_growth_iff, growth_mc]; exact ha.le
    rw [shad_step ha, seg_step_le h0]
    have hd := deg_dec hj
    have hdm := h.deg_eq
    rcases (seg_step ha m).1 h with h1 | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨by omega, fun i hi ↦ ?_⟩
      have := dec_le m j i
      rw [h1.2 i hi] at this
      exact Nat.le_zero.1 this
    · by_cases hjv : j = ⟨v, h1⟩
      · subst hjv
        by_cases h4 : 1 ≤ dec m ⟨v, h1⟩ ⟨v, h1⟩
        · exact Or.inr ⟨h1, h4, ih h3 h4⟩
        · refine Or.inl ⟨by omega, fun i hi ↦ ?_⟩
          rcases hi.eq_or_lt with h5 | h5
          · have : i = ⟨v, h1⟩ := Fin.ext h5.symm
            subst this
            omega
          · exact (h3.inVars ha.le).2 i h5
      · refine Or.inr ⟨h1, ?_, ?_⟩
        · rwa [dec, Function.update_of_ne (Ne.symm hjv)]
        · rw [dec_comm]
          exact ih h3 (by rwa [dec, Function.update_of_ne hjv])

lemma finite_deg (l : ℕ) : {m : Fin V → ℕ | deg m = l}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin V ↦ Set.finite_Iic l).subset fun α hα s ↦ ?_
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans_eq hα

/-- Multiplication by a variable is injective. -/
lemma ncard_step (R : (Fin V → ℕ) → Prop) (j : Fin V) :
    {m | 1 ≤ m j ∧ R (dec m j)}.ncard = {m | R m}.ncard := by
  have h : {m | 1 ≤ m j ∧ R (dec m j)} = (fun m ↦ Function.update m j (m j + 1)) '' {m | R m} := by
    ext m
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨_, h2, ?_⟩
      funext i
      by_cases h3 : i = j
      · subst h3; simp only [dec, Function.update_self]; omega
      · simp [dec, h3]
    · rintro ⟨m, h1, rfl⟩
      refine ⟨by simp, ?_⟩
      have : dec (Function.update m j (m j + 1)) j = m := by simp [dec]
      rwa [this]
  rw [h, Set.ncard_image_of_injective]
  intro m m' h1
  funext i
  have h2 := congrFun h1 i
  by_cases h3 : i = j
  · subst h3; simpa using h2
  · simpa [h3] using h2

lemma ncard_union_step (l v : ℕ) (h : v < V) (R : (Fin V → ℕ) → Prop)
    (hR : ∀ m, R m → deg m = l) :
    {m : Fin V → ℕ | InVars (l + 1) v m ∨ ∃ h : v < V, 1 ≤ m ⟨v, h⟩ ∧ R (dec m ⟨v, h⟩)}.ncard
      = {m : Fin V → ℕ | InVars (l + 1) v m}.ncard + {m | R m}.ncard := by
  have h1 : {m : Fin V → ℕ | InVars (l + 1) v m ∨ ∃ h : v < V, 1 ≤ m ⟨v, h⟩ ∧ R (dec m ⟨v, h⟩)}
      = {m | InVars (l + 1) v m} ∪ {m | 1 ≤ m ⟨v, h⟩ ∧ R (dec m ⟨v, h⟩)} := by
    ext m
    simp [h]
  have hf : {m : Fin V → ℕ | InVars (l + 1) v m}.Finite :=
    (finite_deg (l + 1)).subset fun m hm ↦ hm.1
  have hf' : {m : Fin V → ℕ | 1 ≤ m ⟨v, h⟩ ∧ R (dec m ⟨v, h⟩)}.Finite := by
    refine (finite_deg (l + 1)).subset fun m hm ↦ ?_
    have h2 := hR _ hm.2
    have h3 := deg_dec hm.1
    change deg m = l + 1
    omega
  rw [h1, Set.ncard_union_eq ?_ hf hf', ncard_step]
  rw [Set.disjoint_left]
  rintro m ⟨-, h2⟩ ⟨h3, -⟩
  have := h2 ⟨v, h⟩ le_rfl
  omega

lemma ncard_inVars (l : ℕ) : ∀ v ≤ V, {m : Fin V → ℕ | InVars l v m}.ncard = mc v l := by
  induction l with
  | zero =>
    intro v _
    have : {m : Fin V → ℕ | InVars 0 v m} = {0} := by
      ext m
      constructor
      · rintro ⟨h, -⟩
        exact funext fun i ↦ Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i)
      · rintro rfl
        exact ⟨by simp [deg], fun _ _ ↦ rfl⟩
    rw [this, Set.ncard_singleton, Nat.multichoose_zero_right]
  | succ l ih =>
    intro v
    induction v with
    | zero =>
      intro _
      have : {m : Fin V → ℕ | InVars (l + 1) 0 m} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun m hm ↦ ?_
        have h1 : deg m = 0 := Finset.sum_eq_zero fun i _ ↦ hm.2 i (Nat.zero_le _)
        have := hm.1
        omega
      rw [this, Set.ncard_empty, Nat.multichoose_zero_succ]
    | succ v ihv =>
      intro hv
      simp only [inVars_step]
      rw [ncard_union_step l v hv _ fun m hm ↦ hm.1, ihv (by omega), ih _ hv, mc_succ]

/-- The number of monomials in an initial segment. -/
lemma ncard_seg {l s : ℕ} (hs : s ≤ mc V l) : {m : Fin V → ℕ | Seg l s m}.ncard = s := by
  induction l generalizing s with
  | zero =>
    rw [Nat.multichoose_zero_right] at hs
    rcases Nat.eq_zero_or_pos s with rfl | h
    · have : {m : Fin V → ℕ | Seg 0 0 m} = ∅ :=
        Set.eq_empty_of_forall_notMem fun m hm ↦ not_seg_zero 0 m hm
      rw [this, Set.ncard_empty]
    · have : {m : Fin V → ℕ | Seg 0 s m} = {0} := by
        ext m
        exact ⟨fun h ↦ h.2, fun h' ↦ ⟨h, h'⟩⟩
      rw [this, Set.ncard_singleton]
      omega
  | succ l ih =>
    obtain ⟨v, a, rfl, ha⟩ := exists_step l s
    rcases Nat.lt_or_ge v V with hv | hv
    · simp only [seg_step ha]
      rw [ncard_union_step l v hv _ fun m hm ↦ hm.deg_eq, ncard_inVars _ _ hv.le,
        ih (ha.le.trans (mc_mono hv l))]
    · have h1 := mc_mono hv (l + 1)
      have h2 : mc v (l + 1) + a = mc V (l + 1) := by omega
      have h3 : ∀ m : Fin V → ℕ, Seg (l + 1) (mc V (l + 1)) m ↔ InVars (l + 1) V m := by
        intro m
        have := seg_step (l := l) (v := V) (mc_pos V l) m
        rw [add_zero] at this
        rw [this]
        simp
      rw [h2]
      simp only [h3]
      exact ncard_inVars _ _ le_rfl

/-- **Macaulay's theorem, existence.** A sequence that satisfies Macaulay's bound counts the
members of an order ideal of monomials. -/
theorem exists_lowerSet {x : ℕ → ℕ} {D : ℕ} (h0 : x 0 ≤ 1) (hx : ∀ l < D, shad l (x (l + 1)) ≤ x l) :
    ∃ (V : ℕ) (O : Finset (Fin V → ℕ)), IsLowerSet (O : Set (Fin V → ℕ)) ∧ (∀ m ∈ O, deg m ≤ D) ∧
      ∀ l ≤ D, cnt O l = x l := by
  classical
  let V := ∑ l ∈ Finset.range (D + 1), x l
  have hV : ∀ l ≤ D, x l ≤ mc V l := by
    intro l hl
    cases l with
    | zero => rwa [Nat.multichoose_zero_right]
    | succ l =>
      exact (Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (le_mc V l)
  have hfin : {m : Fin V → ℕ | deg m ≤ D ∧ Seg (deg m) (x (deg m)) m}.Finite := by
    refine (Set.Finite.biUnion (Set.finite_Iic D) fun l _ ↦ finite_deg (V := V) l).subset ?_
    exact fun m hm ↦ Set.mem_iUnion₂.2 ⟨deg m, hm.1, rfl⟩
  refine ⟨V, hfin.toFinset, isLowerSet_of_dec fun m hm j hj ↦ ?_, fun m hm ↦ ?_, fun l hl ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset] at hm ⊢
    obtain ⟨h1, h2⟩ := hm
    have h3 := deg_dec hj
    refine ⟨by omega, ?_⟩
    rw [← h3] at h2
    exact (h2.dec_mem hj).mono (hx _ (by omega))
  · exact ((Set.Finite.mem_toFinset _).1 hm).1
  · rw [← ncard_seg (hV l hl), cnt, ← Set.ncard_coe_finset]
    congr 1
    ext m
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h1⟩, rfl⟩
      exact h1
    · intro h1
      have := h1.deg_eq
      subst this
      exact ⟨⟨hl, h1⟩, rfl⟩

end GorensteinHilbertMinima
