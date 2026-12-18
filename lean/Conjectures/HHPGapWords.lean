import Conjectures.HHPGapTable

/-! # Base-23 words, the four-word covering and the repeated-word obstruction -/

namespace HHPGap

def Word (i x : ℕ) := ∀ k : ℕ, (x / 23^k) % 23 ∈ digits i

theorem Word.zero {i : ℕ} (h : i < 10) : Word i 0 := by
  intro k
  simpa using (tag_info h).2.1

theorem Word.units {i x : ℕ} (h : Word i x) : x % 23 ∈ digits i := by
  simpa using h 0

theorem Word.rest {i x : ℕ} (h : Word i x) : Word i (x/23) := by
  intro k
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  exact h _

theorem Word.cons {i x d : ℕ} (h : Word i x) (hd : d ∈ digits i) (hlt : d < 23) :
    Word i (d + 23*x) := by
  rintro (_|k)
  · simp [Nat.mod_eq_of_lt hlt, hd]
  · rw [pow_succ', ← Nat.div_div_eq_div_mul, show (d+23*x)/23 = x by omega]
    exact h _

theorem Word.large {i : ℕ} (hi : i < 10) (b : ℕ) : ∃ x > b, Word i x := by
  obtain ⟨d,hd,hd0,hd1⟩ := (tag_info hi).2.2
  induction b with
  | zero => exact ⟨_, by omega, (Word.zero hi).cons hd hd1⟩
  | succ b ih =>
    obtain ⟨x,hx,hw⟩ := ih
    exact ⟨_, by omega, hw.cons hd hd1⟩

def Covers (a b c d : ℕ) : Bool :=
  (List.range 23).all fun i =>
    (digits a).any fun x => (digits b).any fun y =>
    (digits c).any fun z => (digits d).any fun u => x+y+z+u == i

theorem four_words {a b c d : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10)
    (h : Covers a b c d) (n : ℕ) :
    ∃ x y z u, Word a x ∧ Word b y ∧ Word c z ∧ Word d u ∧ x+y+z+u = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨0,0,0,0,Word.zero ha,Word.zero hb,Word.zero hc,Word.zero hd,hn.symm⟩
    obtain ⟨x,y,z,u,hx,hy,hz,hu,hxyzu⟩ := ih (n/23) (by omega)
    have he := List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt n (by decide : 0 < 23)))
    simp only [List.any_eq_true, beq_iff_eq] at he
    obtain ⟨v,hv,w,hw,r,hr,s,hs,eq⟩ := he
    exact ⟨_,_,_,_,hx.cons hv (by omega),hy.cons hw (by omega),hz.cons hr (by omega),
      hu.cons hs (by omega), by omega⟩

theorem pair_step {j x y z u v : ℕ}
    (h : paired j (x%23) (y%23) (z%23) (u%23) (v%23))
    (h' : paired j (x/23) (y/23) (z/23) (u/23) (v/23)) :
    paired j x y z u v := by
  unfold paired at *
  split_ifs at * <;> simp only [beq_iff_eq] at * <;> omega

theorem repeated {a b c d e j : ℕ} (hf : forces j a b c d e)
    (s x y z u v : ℕ) (hx : Word a x) (hy : Word b y) (hz : Word c z)
    (hu : Word d u) (hv : Word e v) (ht : x+y+z+u+v+1 = 23^s) :
    paired j x y z u v := by
  induction s generalizing x y z u v with
  | zero =>
    rw [pow_zero] at ht
    unfold paired
    split_ifs <;> simp only [beq_iff_eq] <;> omega
  | succ s ih =>
    rw [pow_succ] at ht
    have h := (Bool.and_eq_true _ _).mp hf |>.2
    have h' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h _ hx.units) _ hy.units) _ hz.units)
      _ hu.units) _ hv.units
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h'
    have he := h'.resolve_left (by omega)
    exact pair_step he.2 (ih _ _ _ _ _ hx.rest hy.rest hz.rest hu.rest hv.rest (by omega))

theorem five_labels {a b c d e i : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) (he : e < 10)
    (h : (tag a + tag b + tag c + tag d + tag e) % 900 = val i % 900) :
    tag a + tag b + tag c + tag d + tag e = val i ∧ forces (dup a b c d) a b c d e := by
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp five_cert a (mem_tailTypes.mpr (by omega)))
    b (mem_tailTypes.mpr (by omega))) c (mem_tailTypes.mpr (by omega)))
    d (mem_tailTypes.mpr (by omega))) e (mem_tailTypes.mpr (by omega))
  simp only [checkFive, h, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
  have hv := ht.resolve_left (marker i).2.1
  exact ⟨hv.1.2.symm.trans ((marker i).2.2 hv.1.1), hv.2⟩

end HHPGap
