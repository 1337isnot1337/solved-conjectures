import Conjectures.BksSkewNormality.Transpose
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# The skew Schur expansion

The multiplicities of the straight shapes in the coupling are the coefficients of the skew Schur
polynomial in the straight ones, in any number of variables.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-- The semistandard tableaux of `s` with entries in `Fin N`: the entries increase weakly along rows
and strictly down columns. -/
noncomputable def ssyt (N : ℕ) (s : Diagram) : Finset (↥s → Fin N) :=
  univ.filter fun T => ∀ p q : ↥s, (p.val.1 = q.val.1 → p.val.2 ≤ q.val.2 → T p ≤ T q) ∧
    (p.val.2 = q.val.2 → p.val.1 < q.val.1 → T p < T q)

/-- The skew Schur polynomial of `s` in `N` variables. -/
noncomputable def schur (N : ℕ) (s : Diagram) : MvPolynomial (Fin N) ℤ :=
  ∑ T ∈ ssyt N s, ∏ p, MvPolynomial.X (T p)

/-- The weakly increasing index sequences of length `n` that are strict at the positions marked in
`d`. -/
noncomputable def seqs (N n : ℕ) (d : List Bool) : Finset (Fin n → Fin N) :=
  univ.filter fun x => ∀ i j : Fin n, j.val = i.val + 1 →
    x i ≤ x j ∧ (d.getD i false = true → x i < x j)

/-- The fundamental quasisymmetric polynomial. -/
noncomputable def fund (N n : ℕ) (d : List Bool) : MvPolynomial (Fin N) ℤ :=
  ∑ x ∈ seqs N n d, ∏ i, MvPolynomial.X (x i)

theorem dsc_getD : ∀ (w : List ℕ) (i : ℕ), i + 1 < w.length →
    (dsc w).getD i false = decide (w.getD i 0 < w.getD (i + 1) 0)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, 0, _ => by simp [dsc]
  | a :: b :: t, i + 1, h => by
    have := dsc_getD (b :: t) i (by simpa using h)
    simpa [dsc] using this

theorem des_getD {s : Diagram} (f : Filling s) (i j : Fin s.card) (h : j.val = i.val + 1) :
    (des f).getD i false = decide ((f i).val.1 < (f j).val.1) := by
  have hget : ∀ i : Fin s.card, (rows (cells f)).getD i 0 = (f i).val.1 := fun i => by
    simp [rows, cells, List.getD]
  rw [des, dsc_getD _ _ (by simp [word, rows, cells]; omega), ← h, hget, hget]

theorem mem_seqs {s : Diagram} {N : ℕ} {f : Filling s} {x : Fin s.card → Fin N} :
    x ∈ seqs N s.card (des f) ↔ ∀ i j : Fin s.card, j.val = i.val + 1 →
      x i ≤ x j ∧ ((f i).val.1 < (f j).val.1 → x i < x j) := by
  simp only [seqs, mem_filter, mem_univ, true_and]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun h => ?_
  rw [des_getD f i j h, decide_eq_true_iff]

/-- Between two positions the index increases, strictly unless the rows go weakly up. -/
theorem seqs_le {s : Diagram} {N : ℕ} {f : Filling s} {x : Fin s.card → Fin N}
    (hx : x ∈ seqs N s.card (des f)) : ∀ (k : ℕ) (a b : Fin s.card), b.val = a.val + k →
      x a < x b ∨ (x a = x b ∧ (f b).val.1 ≤ (f a).val.1)
  | 0, a, b, h => by
    obtain rfl : b = a := Fin.ext h
    exact Or.inr ⟨rfl, le_rfl⟩
  | k + 1, a, b, h => by
    have hb := b.2
    let c : Fin s.card := ⟨a.val + k, by omega⟩
    have h1 := seqs_le hx k a c rfl
    have h2 := mem_seqs.1 hx c b (by simp [c]; omega)
    rcases h2.1.lt_or_eq with h3 | h3
    · rcases h1 with h1 | h1
      · exact Or.inl (h1.trans h3)
      · exact Or.inl (h1.1 ▸ h3)
    · have h4 : (f b).val.1 ≤ (f c).val.1 := by
        by_contra h5
        exact (h2.2 (not_le.1 h5)).ne h3
      rcases h1 with h1 | h1
      · exact Or.inl (h3 ▸ h1)
      · exact Or.inr ⟨h1.1.trans h3, h4.trans h1.2⟩

/-- In a skew diagram the entries of a semistandard tableau increase along every south-east step. -/
theorem ssyt_mono {s : Diagram} (hs : skew s) {N : ℕ} {T : ↥s → Fin N} (hT : T ∈ ssyt N s)
    {p q : ↥s} (h : p.val ≤ q.val) : T p ≤ T q ∧ (p.val.1 < q.val.1 → T p < T q) := by
  have hT := (mem_filter.1 hT).2
  let c : ↥s := ⟨(p.val.1, q.val.2), hs _ p.2 _ q.2 _ ⟨le_rfl, h.2⟩ ⟨h.1, le_rfl⟩⟩
  have h1 : T p ≤ T c := (hT p c).1 rfl h.2
  have h2 : p.val.1 < q.val.1 → T c < T q := (hT c q).2 rfl
  refine ⟨?_, fun h3 => h1.trans_lt (h2 h3)⟩
  rcases h.1.lt_or_eq with h3 | h3
  · exact h1.trans (h2 h3).le
  · exact h1.trans ((hT c q).1 h3 le_rfl)

/-- The order in which the cells are standardized: by entry, then from left to right. -/
def key {s : Diagram} {N : ℕ} (T : ↥s → Fin N) (p : ↥s) : Fin N ×ₗ ℕ := toLex (T p, p.val.2)

theorem key_lt {s : Diagram} {N : ℕ} {T : ↥s → Fin N} {p q : ↥s} :
    key T p < key T q ↔ T p < T q ∨ T p = T q ∧ p.val.2 < q.val.2 := Prod.Lex.toLex_lt_toLex

theorem key_inj {s : Diagram} {N : ℕ} {T : ↥s → Fin N} (hT : T ∈ ssyt N s) :
    Function.Injective (key T) := fun p q h => by
  have h0 : (T p, p.val.2) = (T q, q.val.2) := toLex.injective h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h0
  have hT := (mem_filter.1 hT).2
  refine Subtype.ext (Prod.ext ?_ h2)
  rcases lt_trichotomy p.val.1 q.val.1 with h3 | h3 | h3
  · exact absurd h1 ((hT p q).2 h2 h3).ne
  · exact h3
  · exact absurd h1 ((hT q p).2 h2.symm h3).ne'

theorem key_strictMono {s : Diagram} {N : ℕ} {f : Filling s} (hf : f ∈ tabs s)
    {x : Fin s.card → Fin N} (hx : x ∈ seqs N s.card (des f)) :
    StrictMono fun i => key (x ∘ f.symm) (f i) := fun a b hab => by
  refine key_lt.2 ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases seqs_le hx (b.val - a.val) a b (by have := Fin.lt_def.1 hab; omega) with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, not_le.1 fun h3 => ?_⟩
    exact absurd ((mem_filter.1 hf).2 b a ⟨h2, h3⟩) (not_le.2 hab)

/-- Standardization. -/
theorem schur_eq {s : Diagram} (hs : skew s) (N : ℕ) :
    schur N s = ∑ f ∈ tabs s, fund N s.card (des f) := by
  simp only [schur, fund]
  rw [sum_sigma']
  symm
  refine sum_bij (fun a _ => a.2 ∘ a.1.symm) (fun a ha => ?_) (fun a ha b hb hab => ?_)
    (fun T hT => ?_) fun a _ => ?_
  · obtain ⟨h1, h2⟩ := mem_sigma.1 ha
    have h1 := (mem_filter.1 h1).2
    have key : ∀ p q : ↥s, p.val ≤ q.val → a.2 (a.1.symm p) < a.2 (a.1.symm q) ∨
        (a.2 (a.1.symm p) = a.2 (a.1.symm q) ∧ q.val.1 ≤ p.val.1) := fun p q h => by
      have h3 := h1 (a.1.symm p) (a.1.symm q) (by simpa using h)
      have h4 := seqs_le h2 ((a.1.symm q).val - (a.1.symm p).val) (a.1.symm p) (a.1.symm q)
        (by have := Fin.le_def.1 h3; omega)
      simpa using h4
    refine mem_filter.2 ⟨mem_univ _, fun p q => ⟨fun h3 h4 => ?_, fun h3 h4 => ?_⟩⟩
    · rcases key p q ⟨h3.le, h4⟩ with h | h
      · exact h.le
      · exact h.1.le
    · rcases key p q ⟨h4.le, h3.le⟩ with h | h
      · exact h
      · exact absurd h.2 (not_le.2 h4)
  · obtain ⟨f, x⟩ := a
    obtain ⟨g, y⟩ := b
    obtain ⟨h1, h2⟩ := mem_sigma.1 ha
    obtain ⟨h3, h4⟩ := mem_sigma.1 hb
    dsimp only at h1 h2 h3 h4 hab
    have h5 := key_strictMono h1 h2
    have h6 := key_strictMono h3 h4
    rw [← hab] at h6
    have hinj : Function.Injective (key (x ∘ f.symm)) := fun p q h => by
      have := h5.injective (a₁ := f.symm p) (a₂ := f.symm q) (by simpa using h)
      exact f.symm.injective this
    have h7 := (StrictMono.range_inj_of_wellFoundedLT h5 h6).1 (by
      rw [show (fun i => key (x ∘ f.symm) (f i)) = key (x ∘ f.symm) ∘ f from rfl,
        show (fun i => key (x ∘ f.symm) (g i)) = key (x ∘ f.symm) ∘ g from rfl,
        f.surjective.range_comp, g.surjective.range_comp])
    obtain rfl : f = g := Equiv.ext fun i => hinj (congrFun h7 i)
    obtain rfl : x = y := by
      funext i; simpa using congrFun hab (f i)
    rfl
  · have hinj := key_inj hT
    have hc : (univ.image (key T)).card = s.card := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
    let e := (univ.image (key T)).orderIsoOfFin hc
    have he : ∀ i, ∃ p, key T p = (e i).val := fun i => by
      obtain ⟨p, -, hp⟩ := mem_image.1 (e i).2
      exact ⟨p, hp⟩
    choose g hg using he
    have hgm : StrictMono fun i => key T (g i) := fun a b h => by
      simp only [hg]; exact e.strictMono h
    have hgi : Function.Injective g := fun a b h => hgm.injective (congrArg (key T) h)
    let f : Filling s := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).2 ⟨hgi, by simp⟩)
    have hfg : ∀ i, f i = g i := fun _ => rfl
    have hf : f ∈ tabs s := mem_filter.2 ⟨mem_univ _, fun i j h => by
      by_contra hc
      have h1 := ssyt_mono hs hT h
      rcases key_lt.1 (hgm (not_le.1 hc)) with h2 | h2
      · exact absurd h1.1 (not_le.2 h2)
      · exact absurd h.2 (not_le.2 h2.2)⟩
    refine ⟨⟨f, T ∘ f⟩, mem_sigma.2 ⟨hf, mem_seqs.2 fun i j h => ?_⟩, ?_⟩
    · rcases key_lt.1 (hgm (show i < j from Fin.lt_def.2 (by omega))) with h2 | h2
      · exact ⟨h2.le, fun _ => h2⟩
      · refine ⟨h2.1.le, fun h3 => (ssyt_mono hs hT ⟨h3.le, h2.2.le⟩).2 h3⟩
    · funext p; simp
  · simp only [Function.comp_apply]
    exact (Equiv.prod_comp a.1.symm fun i => (MvPolynomial.X (a.2 i) : MvPolynomial (Fin N) ℤ)).symm

/-- **The skew Schur expansion.**  The number `mult s ν` of insertion tableaux of shape `ν` is the
coefficient of the Schur polynomial of `ν` in the skew Schur polynomial of `s`. -/
theorem schur_expansion {s : Diagram} (hs : skew s) (N : ℕ) :
    schur N s = ∑ ν ∈ (tabs s).image V, mult s ν • schur N ν := by
  rw [schur_eq hs, ← sum_fiberwise_of_maps_to (g := V) (t := (tabs s).image V)
    fun f hf => mem_image_of_mem _ hf]
  refine sum_congr rfl fun ν hν => ?_
  obtain ⟨f, -, rfl⟩ := mem_image.1 hν
  have h1 : skew (V f) := (V_straight f).skew
  rw [coupling hs, schur_eq h1, V_card]

end BksSkewNormality
