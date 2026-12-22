import Conjectures.Erdos187Cohen.Runs

/-!
# The number of changes of a sparse bit along a progression
-/

namespace Erdos187Cohen

open Finset

section Comb

variable {C Φ : Type*} [DecidableEq Φ] {n : ℕ}

/-- `p` is the previous index in the class of `t`. -/
def Prev (β : Fin n → C) (p t : Fin n) : Prop :=
  p < t ∧ β p = β t ∧ ∀ u, p < u → u < t → β u ≠ β t

omit [DecidableEq Φ] in
theorem Prev.unique {β : Fin n → C} {p p' t : Fin n} (h : Prev β p t) (h' : Prev β p' t) :
    p = p' := by
  rcases lt_trichotomy p p' with g | g | g
  · exact absurd h'.2.1 (h.2.2 _ g h'.1)
  · exact g
  · exact absurd h.2.1 (h'.2.2 _ g h.1)

omit [DecidableEq Φ] in
theorem Prev.unique' {β : Fin n → C} {p t t' : Fin n} (h : Prev β p t) (h' : Prev β p t') :
    t = t' := by
  rcases lt_trichotomy t t' with g | g | g
  · exact absurd (h.2.1.symm.trans h'.2.1) (h'.2.2 _ h.1 g)
  · exact g
  · exact absurd (h'.2.1.symm.trans h.2.1) (h.2.2 _ h'.1 g)

omit [DecidableEq Φ] in
theorem Prev.ge {β : Fin n → C} {p s t : Fin n} (h : Prev β p t) (hst : s < t)
    (hβ : β s = β t) : s ≤ p := by
  by_contra hcon
  exact h.2.2 s (not_le.1 hcon) hst hβ

open Classical in
theorem changes_card (β : Fin n → C) (F : Fin n → Φ) (hβ : ∀ s t, F s = F t → β s = β t)
    (b : Φ → ZMod 2) (T : ℕ)
    (hT : ((Finset.univ.image F).filter fun φ => b φ ≠ 0).card ≤ T)
    (h : ∀ φ, (Finset.univ.filter fun t => F t = φ).card ≤ 12 ∨
      ∀ p : Fin 5 → Fin n, StrictMono p → (∀ i, β (p i) = β (p 0)) → F (p 0) = φ →
        F (p 1) ≠ φ → F (p 2) = φ → F (p 3) ≠ φ → F (p 4) = φ → False) :
    (changes β 0 (fun t => b (F t))).card ≤ 24 * T := by
  let St : Φ → Finset (Fin n) := fun φ => Finset.univ.filter fun t =>
    F t = φ ∧ ∀ p, Prev β p t → F p ≠ φ
  let En : Φ → Finset (Fin n) := fun φ => Finset.univ.filter fun t =>
    F t ≠ φ ∧ ∃ p, Prev β p t ∧ F p = φ
  have mk5 : ∀ x0 x1 x2 x3 x4 : Fin n, x0 < x1 → x1 < x2 → x2 < x3 → x3 < x4 →
      StrictMono ![x0, x1, x2, x3, x4] := by
    intro x0 x1 x2 x3 x4 h1 h2 h3 h4
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simpa
  have three : ∀ s : Finset (Fin n), 2 < s.card → ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
    intro s hs
    obtain ⟨s', hs', hc⟩ := exists_subset_card_eq (show 3 ≤ s.card by omega)
    let u := s'.orderEmbOfFin hc
    exact ⟨u 0, hs' (s'.orderEmbOfFin_mem hc 0), u 1, hs' (s'.orderEmbOfFin_mem hc 1),
      u 2, hs' (s'.orderEmbOfFin_mem hc 2), u.strictMono (by decide), u.strictMono (by decide)⟩
  have hSt : ∀ φ, (St φ).card ≤ 12 := by
    intro φ
    rcases h φ with h | h
    · refine (card_le_card ?_).trans h
      intro t ht
      simp only [St, mem_filter, mem_univ, true_and] at ht ⊢
      exact ht.1
    · by_contra hcon
      obtain ⟨t1, h1, t2, h2, t3, h3, h12, h23⟩ := three (St φ) (by omega)
      simp only [St, mem_filter, mem_univ, true_and] at h1 h2 h3
      have b12 := hβ _ _ (h1.1.trans h2.1.symm)
      have b23 := hβ _ _ (h2.1.trans h3.1.symm)
      obtain ⟨p2, hp2⟩ : ∃ p, Prev β p t2 := by
        rcases exists_prev β t2 with g | ⟨p, g1, g2, g3⟩
        · exact absurd b12 (g _ h12)
        · exact ⟨p, g1, g2, g3⟩
      obtain ⟨p3, hp3⟩ : ∃ p, Prev β p t3 := by
        rcases exists_prev β t3 with g | ⟨p, g1, g2, g3⟩
        · exact absurd b23 (g _ h23)
        · exact ⟨p, g1, g2, g3⟩
      have n2 := h2.2 _ hp2
      have n3 := h3.2 _ hp3
      have l2 : t1 < p2 := lt_of_le_of_ne (hp2.ge h12 b12) (by rintro rfl; exact n2 h1.1)
      have l3 : t2 < p3 := lt_of_le_of_ne (hp3.ge h23 b23) (by rintro rfl; exact n3 h2.1)
      refine h ![t1, p2, t2, p3, t3] (mk5 _ _ _ _ _ l2 hp2.1 l3 hp3.1) ?_ h1.1 n2 h2.1 n3 h3.1
      intro i
      fin_cases i
      · rfl
      · exact hp2.2.1.trans b12.symm
      · exact b12.symm
      · exact hp3.2.1.trans (b23.symm.trans b12.symm)
      · exact b23.symm.trans b12.symm
  have hEn : ∀ φ, (En φ).card ≤ 12 := by
    intro φ
    have hch : ∀ t ∈ En φ, ∃ p, Prev β p t ∧ F p = φ := fun t ht => (mem_filter.1 ht).2.2
    rcases h φ with h | h
    · choose! g hg1 hg2 using hch
      refine (card_le_card_of_injOn g ?_ ?_).trans h
      · intro t ht
        simpa using hg2 t ht
      · intro t ht t' ht' htt
        have a1 := hg1 t ht
        rw [htt] at a1
        exact a1.unique' (hg1 t' ht')
    · by_contra hcon
      obtain ⟨t1, h1, t2, h2, t3, h3, h12, h23⟩ := three (En φ) (by omega)
      obtain ⟨p1, hp1, f1⟩ := hch _ h1
      obtain ⟨p2, hp2, f2⟩ := hch _ h2
      obtain ⟨p3, hp3, f3⟩ := hch _ h3
      simp only [En, mem_filter, mem_univ, true_and] at h1 h2 h3
      have b12 : β t1 = β t2 := hp1.2.1.symm.trans ((hβ _ _ (f1.trans f2.symm)).trans hp2.2.1)
      have b23 : β t2 = β t3 := hp2.2.1.symm.trans ((hβ _ _ (f2.trans f3.symm)).trans hp3.2.1)
      have l2 : t1 < p2 := lt_of_le_of_ne (hp2.ge h12 b12) (by rintro rfl; exact h1.1 f2)
      have l3 : t2 < p3 := lt_of_le_of_ne (hp3.ge h23 b23) (by rintro rfl; exact h2.1 f3)
      refine h ![p1, t1, p2, t2, p3] (mk5 _ _ _ _ _ hp1.1 l2 hp2.1 l3) ?_ f1 h1.1 f2 h2.1 f3
      intro i
      fin_cases i
      · rfl
      · exact hp1.2.1.symm
      · exact hβ _ _ (f2.trans f1.symm)
      · exact b12.symm.trans hp1.2.1.symm
      · exact hβ _ _ (f3.trans f1.symm)
  have hsub : changes β 0 (fun t => b (F t)) ⊆
      ((Finset.univ.image F).filter fun φ => b φ ≠ 0).biUnion fun φ => St φ ∪ En φ := by
    intro t ht
    rw [mem_changes] at ht
    simp only [mem_biUnion, mem_filter, mem_image, mem_univ, true_and, mem_union, St, En]
    rcases ht with ⟨h0, h1⟩ | ⟨p, h1, h2, h3, h4⟩
    · exact ⟨F t, ⟨⟨t, rfl⟩, h0⟩, Or.inl ⟨rfl, fun p hp => absurd hp.2.1 (h1 p hp.1)⟩⟩
    · have hp : Prev β p t := ⟨h1, h2, h3⟩
      have hne : F p ≠ F t := fun e => h4 (by rw [e])
      by_cases h0 : b (F t) = 0
      · exact ⟨F p, ⟨⟨p, rfl⟩, fun e => h4 (e.trans h0.symm)⟩, Or.inr ⟨hne.symm, p, hp, rfl⟩⟩
      · refine ⟨F t, ⟨⟨t, rfl⟩, h0⟩, Or.inl ⟨rfl, fun p' hp' => ?_⟩⟩
        rw [hp'.unique hp]; exact hne
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ φ ∈ ((Finset.univ.image F).filter fun φ => b φ ≠ 0), (St φ ∪ En φ).card :=
        card_biUnion_le
    _ ≤ ∑ φ ∈ ((Finset.univ.image F).filter fun φ => b φ ≠ 0), 24 := by
        apply sum_le_sum
        intro φ _
        have := card_union_le (St φ) (En φ)
        have := hSt φ
        have := hEn φ
        omega
    _ ≤ 24 * T := by rw [sum_const, smul_eq_mul, mul_comm]; gcongr

end Comb

namespace Lv

variable {V : Lv}

/-- The key along a progression. -/
noncomputable def kw (V : Lv) (a d : ℤ) (m : ℕ) (t : Fin m) : (ℕ → ℤ) × ℤ :=
  V.key (a + ((t : ℕ) : ℤ) * d)

open Classical in
/-- The keys carrying a one along a progression. -/
noncomputable def pos (V : Lv) (b : (ℕ → ℤ) × ℤ → ZMod 2) (a d : ℤ) (m : ℕ) :
    Finset ((ℕ → ℤ) × ℤ) :=
  (Finset.univ.image (V.kw a d m)).filter fun φ => b φ ≠ 0

open Classical in
theorem fiber_le (h : V.Ok) (a d : ℤ) {m : ℕ} (hm : m ≤ V.H) (φ : (ℕ → ℤ) × ℤ)
    (hsep : ∀ s t : Fin m, s < t → V.kw a d m s = φ → V.kw a d m t = φ →
      ¬ V.Close (a + ((t : ℕ) : ℤ) * d) (a + ((s : ℕ) : ℤ) * d)) :
    (Finset.univ.filter fun t => V.kw a d m t = φ).card ≤ 12 := by
  rw [← card_map Fin.valEmbedding]
  apply mult_le h a d hm φ
  · intro t ht
    obtain ⟨t, ht', rfl⟩ := mem_map.1 ht
    exact ⟨t.2, (mem_filter.1 ht').2⟩
  · intro s hs t ht hst
    obtain ⟨s, hs', rfl⟩ := mem_map.1 hs
    obtain ⟨t, ht', rfl⟩ := mem_map.1 ht
    intro hc
    refine hsep s t hst (mem_filter.1 hs').2 (mem_filter.1 ht').2 fun r hr => ?_
    rw [abs_sub_comm]; exact hc r hr

/-- Changes relative to the box word. -/
theorem level_changes (h : V.Ok) (b : (ℕ → ℤ) × ℤ → ZMod 2) (a d : ℤ) {m T : ℕ}
    (hm : m ≤ V.H) (hT : (V.pos b a d m).card ≤ T) :
    (changes (fun t => (V.kw a d m t).1) 0 (fun t => b (V.kw a d m t))).card ≤ 24 * T := by
  classical
  apply changes_card _ _ (fun s t e => by rw [e]) b T hT
  intro φ
  by_cases hc : ∃ s t : Fin m, s < t ∧ (V.kw a d m s).1 = φ.1 ∧ (V.kw a d m t).1 = φ.1 ∧
      V.Close (a + ((t : ℕ) : ℤ) * d) (a + ((s : ℕ) : ℤ) * d)
  · right
    obtain ⟨s, t, hst, hs, ht, hc⟩ := hc
    intro p hp hβ h0 h1 h2 h3 h4
    have e0 : (V.kw a d m (p 0)).1 = φ.1 := by rw [h0]
    have ne : ∀ i, V.kw a d m (p i) ≠ φ → V.nrm (a + ((p i : ℕ) : ℤ) * d) ≠ φ.2 := by
      intro i hi e
      exact hi (Prod.ext ((hβ i).trans e0) e)
    have eq : ∀ i, V.kw a d m (p i) = φ → V.nrm (a + ((p i : ℕ) : ℤ) * d) = φ.2 := by
      intro i hi; rw [← hi]; rfl
    exact no_alt h a d hm (fun i => (p i : ℕ)) hp (fun i => (p i).2) hβ hst t.2
      (hs.trans e0.symm) (ht.trans e0.symm) hc (eq 0 h0) (ne 1 h1) (eq 2 h2) (ne 3 h3) (eq 4 h4)
  · left
    push Not at hc
    apply fiber_le h a d hm
    intro s t hst hs ht
    exact hc s t hst (by rw [hs]) (by rw [ht])

/-- Changes from one term to the next on a progression which is slow on the last circle. -/
theorem slow_changes (h : V.Ok) (b : (ℕ → ℤ) × ℤ → ZMod 2) (a d : ℤ) {m T : ℕ}
    (hm : m ≤ V.H) (hmq : 2 * V.H * m ≤ 3 * V.q)
    {l : ℤ} (hl : |(d : ℝ) / (V.B * V.Q V.D) - l| ≤ 1 / (2 * V.H))
    (hT : (V.pos b a d m).card ≤ T) :
    (changes (fun _ : Fin m => ()) 0 (fun t => b (V.kw a d m t))).card ≤ 24 * T := by
  classical
  apply changes_card _ _ (fun s t e => rfl) b T hT
  intro φ
  by_cases hc : ∃ s t : Fin m, s < t ∧ (V.kw a d m s).1 = φ.1 ∧ (V.kw a d m t).1 = φ.1 ∧
      V.Close (a + ((t : ℕ) : ℤ) * d) (a + ((s : ℕ) : ℤ) * d)
  · right
    obtain ⟨s, t, hst, hs, ht, hc⟩ := hc
    intro p hp _ h0 h1 h2 h3 h4
    have e0 : (V.kw a d m (p 0)).1 = φ.1 := by rw [h0]
    have e4 : (V.kw a d m (p 4)).1 = φ.1 := by rw [h4]
    have hβ : ∀ i, (V.kw a d m (p i)).1 = (V.kw a d m (p 0)).1 := fun i =>
      slow_contig h a d hm hmq hl hst t.2 hc
        (show (p 0 : ℕ) ≤ (p i : ℕ) from hp.monotone (Fin.zero_le i))
        (show (p i : ℕ) ≤ (p 4 : ℕ) from hp.monotone (Fin.le_last i)) (p 4).2 (e0.trans e4.symm)
    have ne : ∀ i, V.kw a d m (p i) ≠ φ → V.nrm (a + ((p i : ℕ) : ℤ) * d) ≠ φ.2 := by
      intro i hi e
      exact hi (Prod.ext ((hβ i).trans e0) e)
    have eq : ∀ i, V.kw a d m (p i) = φ → V.nrm (a + ((p i : ℕ) : ℤ) * d) = φ.2 := by
      intro i hi; rw [← hi]; rfl
    exact no_alt h a d hm (fun i => (p i : ℕ)) hp (fun i => (p i).2) hβ hst t.2
      (hs.trans e0.symm) (ht.trans e0.symm) hc (eq 0 h0) (ne 1 h1) (eq 2 h2) (ne 3 h3) (eq 4 h4)
  · left
    push Not at hc
    apply fiber_le h a d hm
    intro s t hst hs ht
    exact hc s t hst (by rw [hs]) (by rw [ht])

open Classical in
/-- In the range of the level a progression meets many keys. -/
theorem many_keys (h : V.Ok) (a d : ℤ) {k : ℕ} (hm : k ≤ V.H)
    (hd : (V.B * (2 * V.H * V.S) : ℕ) ≤ d) (hk : 2 * (k * d) ≤ (V.B * V.Q V.D : ℕ)) :
    k ≤ 12 * (Finset.univ.image (V.kw a d k)).card := by
  have := card_le_mul_card_image (s := (Finset.univ : Finset (Fin k))) (f := V.kw a d k) 12
    (fun φ _ => fiber_le h a d hm φ fun s t hst _ _ => not_close h a d hst t.2 hd hk)
  simpa using this

end Lv

end Erdos187Cohen
