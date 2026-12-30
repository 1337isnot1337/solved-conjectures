import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Common definitions for the simultaneous-order construction

`Sparse w α P R` collects the sparse-set requirements used by one stage of the construction.
-/

namespace ErdosNathansonSimultaneousOrders

open Filter

/-- Every pair sum determines its unordered pair, doubles included. -/
def Sidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma Sidon.mono {A B : Set ℕ} (h : Sidon B) (hAB : A ⊆ B) : Sidon A :=
  fun a ha b hb c hc d hd => h a (hAB ha) b (hAB hb) c (hAB hc) d (hAB hd)

/-- `n` is a sum of exactly `j` elements of `A`, repetitions allowed. -/
def SumRep (A : Set ℕ) (j n : ℕ) : Prop :=
  ∃ x : Fin j → ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n

/-- `n` is a sum of `j` distinct elements of `A`. -/
def DSumRep (A : Set ℕ) (j n : ℕ) : Prop :=
  ∃ x : Fin j → ℕ, Function.Injective x ∧ (∀ i, x i ∈ A) ∧ ∑ i, x i = n

lemma DSumRep.sumRep {A : Set ℕ} {j n : ℕ} (h : DSumRep A j n) : SumRep A j n := by
  obtain ⟨x, _, hx, hs⟩ := h
  exact ⟨x, hx, hs⟩

lemma SumRep.mono {A B : Set ℕ} {j n : ℕ} (h : SumRep A j n) (hAB : A ⊆ B) : SumRep B j n := by
  obtain ⟨x, hx, hs⟩ := h
  exact ⟨x, fun i => hAB (hx i), hs⟩

lemma DSumRep.mono {A B : Set ℕ} {j n : ℕ} (h : DSumRep A j n) (hAB : A ⊆ B) : DSumRep B j n := by
  obtain ⟨x, hi, hx, hs⟩ := h
  exact ⟨x, hi, fun i => hAB (hx i), hs⟩

/-- All prime divisors of `q` lie in `P`. -/
def Admissible (P : Set ℕ) (q : ℕ) : Prop :=
  0 < q ∧ ∀ r : ℕ, r.Prime → r ∣ q → r ∈ P

lemma admissible_one (P : Set ℕ) : Admissible P 1 :=
  ⟨one_pos, fun _ hr h => (hr.ne_one (Nat.dvd_one.mp h)).elim⟩

lemma Admissible.mul {P : Set ℕ} {a b : ℕ} (ha : Admissible P a) (hb : Admissible P b) :
    Admissible P (a * b) :=
  ⟨Nat.mul_pos ha.1 hb.1, fun r hr h => (hr.dvd_mul.mp h).elim (ha.2 r hr) (hb.2 r hr)⟩

lemma admissible_prime {P : Set ℕ} {r : ℕ} (hr : r.Prime) (hP : r ∈ P) : Admissible P r :=
  ⟨hr.pos, fun s hs h => by rwa [(Nat.prime_dvd_prime_iff_eq hs hr).mp h]⟩

lemma Admissible.pow {P : Set ℕ} {a : ℕ} (ha : Admissible P a) (k : ℕ) : Admissible P (a ^ k) :=
  ⟨pow_pos ha.1 k, fun r hr h => ha.2 r hr (hr.dvd_of_dvd_pow h)⟩

/-- A representation of `z` by `w` distinct elements of `R` in prescribed classes mod `q`. -/
def IsRep {w : ℕ} (R : Set ℕ) (q : ℕ) (r : Fin w → ℕ) (z : ℕ) (x : Fin w → ℕ) : Prop :=
  Function.Injective x ∧ (∀ i, x i ∈ R) ∧ (∀ i, x i % q = r i % q) ∧ ∑ i, x i = z

/-- The tuples of the family use pairwise disjoint sets of integers. -/
def DisjFam {w : ℕ} (F : Finset (Fin w → ℕ)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ i j, x i ≠ y j

/-- The number of disjoint representations divided by `(log z) ^ 2` tends to infinity. -/
def ManyReps (w : ℕ) (R : Set ℕ) (q : ℕ) (r : Fin w → ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ z : ℕ in atTop, z ≡ ∑ i, r i [MOD q] →
    ∃ F : Finset (Fin w → ℕ), (C : ℝ) * Real.log z ^ 2 ≤ F.card ∧
      (∀ x ∈ F, IsRep R q r z x) ∧ DisjFam F

/-- The sparse-set requirements with `w` summands, size exponent `α` and admissible primes `P`. -/
structure Sparse (w : ℕ) (α : ℝ) (P R : Set ℕ) : Prop where
  pos : ∀ x ∈ R, 0 < x
  growth : ∃ C : ℝ, ∀ X : ℕ, ((R ∩ Set.Iic X).ncard : ℝ) ≤ C * (X : ℝ) ^ α
  sidon : Sidon R
  short : ∃ B : ℕ, ∀ j, 1 ≤ j → j < w → ∀ t : ℕ,
    {x : Fin j → ℕ | (∀ i, x i ∈ R) ∧ ∑ i, x i = t}.ncard ≤ B
  many : ∀ q, Admissible P q → ∀ r : Fin w → ℕ, ManyReps w R q r

lemma finite_tuples_sum (j t : ℕ) (R : Set ℕ) :
    {x : Fin j → ℕ | (∀ i, x i ∈ R) ∧ ∑ i, x i = t}.Finite := by
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin j => Set.Iic t)
    (fun _ => Set.finite_Iic t))
  intro x hx i _
  exact hx.2 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- A family of representations loses at most one member for each element of a finite set. -/
lemma card_filter_meets_le {w : ℕ} {F : Finset (Fin w → ℕ)} (hF : DisjFam F) (D : Finset ℕ) :
    (F.filter fun x => ∃ i, x i ∈ D).card ≤ D.card := by
  classical
  have : ∀ x ∈ F.filter fun x => ∃ i, x i ∈ D, ∃ d ∈ D, ∃ i, x i = d := by
    intro x hx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨x i, hi, i, rfl⟩
  choose! f hfD hf using this
  refine Finset.card_le_card_of_injOn f (fun x hx => hfD x hx) ?_
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨i, hi⟩ := hf x hx
  obtain ⟨j, hj⟩ := hf y hy
  exact hF x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne i j
    (by rw [hi, hj, hxy])

lemma DisjFam.subset {w : ℕ} {F G : Finset (Fin w → ℕ)} (h : DisjFam G) (hFG : F ⊆ G) :
    DisjFam F :=
  fun x hx y hy => h x (hFG hx) y (hFG hy)

lemma eventually_le_log_sq (c : ℝ) : ∀ᶠ z : ℕ in atTop, c ≤ Real.log z ^ 2 := by
  have : Tendsto (fun z : ℕ => Real.log z ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact this.eventually_ge_atTop c

/-- All the sparse-set requirements persist under finite deletions. -/
lemma Sparse.diff {w : ℕ} {α : ℝ} {P R : Set ℕ} (h : Sparse w α P R) (D : Finset ℕ) :
    Sparse w α P (R \ ↑D) where
  pos x hx := h.pos x hx.1
  growth := by
    obtain ⟨C, hC⟩ := h.growth
    refine ⟨C, fun X => le_trans ?_ (hC X)⟩
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset)
      ((Set.finite_Iic X).inter_of_right _)
  sidon := h.sidon.mono Set.sdiff_subset
  short := by
    obtain ⟨B, hB⟩ := h.short
    refine ⟨B, fun j hj hjw t => le_trans (Set.ncard_le_ncard ?_ (finite_tuples_sum j t R))
      (hB j hj hjw t)⟩
    exact fun x hx => ⟨fun i => (hx.1 i).1, hx.2⟩
  many q hq r C := by
    filter_upwards [h.many q hq r (C + 1), eventually_le_log_sq D.card] with z hz hlog hmod
    obtain ⟨F, hcard, hrep, hdis⟩ := hz hmod
    classical
    refine ⟨F.filter fun x => ¬ ∃ i, x i ∈ D, ?_, ?_, hdis.subset (Finset.filter_subset _ _)⟩
    · have h1 := card_filter_meets_le hdis D
      have h2 := Finset.card_filter_add_card_filter_not (s := F) (fun x => ∃ i, x i ∈ D)
      have h3 : (F.card : ℝ) ≤
          D.card + (F.filter fun x => ¬ ∃ i, x i ∈ D).card := by
        exact_mod_cast (by omega :
          F.card ≤ D.card + (F.filter fun x => ¬ ∃ i, x i ∈ D).card)
      push_cast at hcard
      linarith
    · intro x hx
      obtain ⟨hxF, hxD⟩ := Finset.mem_filter.mp hx
      obtain ⟨hi, hm, hc, hs⟩ := hrep x hxF
      exact ⟨hi, fun i => ⟨hm i, fun hd => hxD ⟨i, hd⟩⟩, hc, hs⟩

/-- Every class modulo an admissible modulus contains arbitrarily large members. -/
lemma Sparse.exists_large {w : ℕ} {α : ℝ} {P R : Set ℕ} (hw : 0 < w) (h : Sparse w α P R)
    {q : ℕ} (hq : Admissible P q) (c J : ℕ) : ∃ x ∈ R, J < x ∧ x % q = c % q := by
  set D := Finset.range (J + 1)
  have h' := h.diff D
  have hmany := h'.many q hq (fun _ => c) 1
  have h1 : ∀ᶠ z : ℕ in atTop, (1 : ℝ) ≤ Real.log z ^ 2 := eventually_le_log_sq 1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmany.and h1)
  set z := (∑ _i : Fin w, c) + q * N with hz
  have hzN : N ≤ z := le_trans (Nat.le_mul_of_pos_left N hq.1) (Nat.le_add_left _ _)
  obtain ⟨F, hcard, hrep, -⟩ := (hN z hzN).1 (by
    rw [hz, Nat.ModEq, Nat.add_mul_mod_self_left])
  have : F.Nonempty := by
    rw [← Finset.card_pos]
    have := (hN z hzN).2
    have : (0 : ℝ) < F.card := by push_cast at hcard; linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := this
  obtain ⟨-, hm, hc, -⟩ := hrep x hx
  refine ⟨x ⟨0, hw⟩, (hm _).1, ?_, hc _⟩
  have := (hm ⟨0, hw⟩).2
  simp only [D, Finset.coe_range, Set.mem_Iio, not_lt] at this
  omega

end ErdosNathansonSimultaneousOrders
