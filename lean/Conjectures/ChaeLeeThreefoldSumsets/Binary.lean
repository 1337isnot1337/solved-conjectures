import Conjectures.ChaeLeeThreefoldSumsets.Construction
import Mathlib.Algebra.Order.Chebyshev

/-!
Subspaces of a binary vector space with small loads, built greedily without randomness.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

/-- The binary vector space of dimension `s`. -/
abbrev Bin (s : ℕ) := Fin s → ZMod 2

lemma bin_card {s : ℕ} : Fintype.card (Bin s) = 2 ^ s := by simp [ZMod.card]

/-- Groups of exponent two. -/
class ExpTwo (G : Type*) [AddCommGroup G] : Prop where
  add_self : ∀ x : G, x + x = 0

instance {s : ℕ} : ExpTwo (Bin s) := ⟨fun x => by
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (x i)⟩

variable {s : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [ExpTwo G]

lemma bin_add_self (x : G) : x + x = 0 := ExpTwo.add_self x

lemma bin_neg (x : G) : -x = x := by
  have := bin_add_self x
  rw [← add_eq_zero_iff_neg_eq]; exact this

lemma bin_sub (x y : G) : x - y = x + y := by rw [sub_eq_add_neg, bin_neg]

lemma bin_nsmul (a : ℕ) (x : G) : a • x = if Even a then 0 else x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [succ_nsmul, ih]
    by_cases h : Even a
    · have : ¬ Even (a + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      simp [h, this]
    · have : Even (a + 1) := by rw [Nat.even_add_one]; exact h
      simp [h, this, bin_add_self]

/-- A finite set containing zero and closed under addition. -/
def Closed (S : Finset G) : Prop := (0 : G) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

lemma closed_zero : Closed ({0} : Finset G) := ⟨by simp, by simp⟩

/-- Adjoining a vector. -/
def adj (S : Finset G) (z : G) : Finset G := S ∪ S.image (· + z)

lemma mem_adj {S : Finset G} {z x : G} : x ∈ adj S z ↔ x ∈ S ∨ x + z ∈ S := by
  unfold adj
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · right; rwa [add_assoc, bin_add_self, add_zero]
  · rintro (h | h)
    · exact Or.inl h
    · right; exact ⟨x + z, h, by rw [add_assoc, bin_add_self, add_zero]⟩

lemma adj_closed {S : Finset G} (hS : Closed S) (z : G) : Closed (adj S z) := by
  refine ⟨Finset.mem_union_left _ hS.1, fun a ha b hb => ?_⟩
  rw [mem_adj] at ha hb ⊢
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (hS.2 a ha b hb)
  · right; have := hS.2 a ha _ hb; rwa [← add_assoc] at this
  · right; have := hS.2 _ ha b hb; rwa [add_right_comm] at this
  · left; have := hS.2 _ ha _ hb
    have e : a + z + (b + z) = a + b := by
      rw [add_add_add_comm, bin_add_self, add_zero]
    rwa [e] at this

lemma adj_card {S : Finset G} (hS : Closed S) {z : G} (hz : z ∉ S) :
    (adj S z).card = 2 * S.card := by
  unfold adj
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective z)]
  · ring
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    apply hz
    have := hS.2 _ ha c hc
    rwa [add_comm c z, add_assoc, bin_add_self, add_zero] at this

lemma foldSum_closed {S : Finset G} (hS : Closed S) (j : ℕ) : foldSum j S ⊆ S := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_foldSum.1 hx
  have : ∀ I : Finset (Fin j), ∑ i ∈ I, a i ∈ S := by
    intro I
    induction I using Finset.induction_on with
    | empty => simpa using hS.1
    | insert i I hi ih => rw [Finset.sum_insert hi]; exact hS.2 _ (ha i) _ ih
  exact this univ

/-- The number of holes in the coset `x + S`. -/
def load (T S : Finset G) (x : G) : ℕ := (T.filter fun τ => τ + x ∈ S).card

/-- Exponential potential of the loads. -/
def pot (T S : Finset G) : ℝ := ∑ x, (2:ℝ) ^ load T S x

lemma load_adj (T : Finset G) {S : Finset G} (hS : Closed S) {z : G} (hz : z ∉ S)
    (x : G) : load T (adj S z) x = load T S x + load T S (x + z) := by
  unfold load
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_union, mem_adj, add_assoc]; tauto
  · rw [Finset.disjoint_left]
    intro τ h1 h2
    apply hz
    have := hS.2 _ (Finset.mem_filter.1 h1).2 _ (Finset.mem_filter.1 h2).2
    have e : τ + x + (τ + (x + z)) = z := by
      have e2 : τ + x + (τ + (x + z)) = (τ + τ) + (x + x) + z := by abel
      rw [e2, bin_add_self, bin_add_self]; simp
    rwa [e] at this

lemma load_shift (T : Finset G) {S : Finset G} (hS : Closed S) {z : G} (hz : z ∈ S)
    (x : G) : load T S (x + z) = load T S x := by
  unfold load
  congr 1; ext τ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := hS.2 _ h2 z hz
    have e : τ + (x + z) + z = τ + x := by rw [add_assoc, add_assoc, bin_add_self, add_zero]
    rwa [e] at this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← add_assoc]; exact hS.2 _ h2 z hz⟩

lemma pot_step (T : Finset G) {S : Finset G} (hS : Closed S) (hG : Fintype.card G = 2 ^ s) (hlt : S.card < 2 ^ s) :
    ∃ z, z ∉ S ∧ pot T (adj S z) * 2 ^ s ≤ pot T S ^ 2 := by
  set f : G → ℝ := fun x => (2:ℝ) ^ load T S x with hf
  have hfp : ∀ x, 0 ≤ f x := fun x => by positivity
  have hn : ((Fintype.card G : ℕ) : ℝ) = 2 ^ s := by rw [hG]; push_cast; ring
  set g : G → ℝ := fun z => ∑ x, f x * f (x + z) with hg
  have hadj : ∀ z, z ∉ S → pot T (adj S z) = g z := by
    intro z hz
    unfold pot; refine Finset.sum_congr rfl fun x _ => ?_
    rw [load_adj T hS hz, pow_add]
  have htot : ∑ z, g z = pot T S ^ 2 := by
    simp only [hg]
    rw [Finset.sum_comm]
    have : ∀ x : G, ∑ z, f x * f (x + z) = f x * pot T S := by
      intro x
      rw [← Finset.mul_sum]; congr 1
      exact Equiv.sum_comp (Equiv.addLeft x) f
    simp_rw [this, ← Finset.sum_mul]; unfold pot; ring
  have hin : ∀ z ∈ S, pot T S ^ 2 ≤ 2 ^ s * g z := by
    intro z hz
    have e : g z = ∑ x, f x ^ 2 := by
      simp only [hg]; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hf]; rw [load_shift T hS hz]; ring
    rw [e, ← hn]
    exact sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  by_contra hcon
  push Not at hcon
  have h1 : ∀ z ∈ univ.filter (fun z => z ∉ S), pot T S ^ 2 < g z * 2 ^ s := by
    intro z hz
    have hz' := (Finset.mem_filter.1 hz).2
    rw [← hadj z hz']; exact hcon z hz'
  have hne : (univ.filter fun z => z ∉ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset G)) (fun z => z ∈ S)
    rw [h, Finset.card_empty, add_zero, Finset.card_univ, hG] at this
    have h2 : (univ.filter fun z => z ∈ S) = S := by ext; simp
    rw [h2] at this; omega
  have h2 := Finset.sum_lt_sum_of_nonempty hne h1
  have h3 : ∑ z ∈ univ.filter (fun z => z ∈ S), pot T S ^ 2 ≤ ∑ z ∈ univ.filter (fun z => z ∈ S), 2 ^ s * g z :=
    Finset.sum_le_sum fun z hz => hin z (Finset.mem_filter.1 hz).2
  have h4 := Finset.sum_filter_add_sum_filter_not (univ : Finset G) (fun z => z ∈ S) g
  rw [htot] at h4
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h3
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at h2
  have h5 := Finset.card_filter_add_card_filter_not (s := (univ : Finset G)) (fun z => z ∈ S)
  rw [Finset.card_univ, hG] at h5
  have h6 : ((univ.filter fun z => z ∈ S).card : ℝ) + (univ.filter fun z => z ∉ S).card = 2 ^ s := by
    exact_mod_cast h5
  have hP : 0 ≤ pot T S ^ 2 := sq_nonneg _
  nlinarith

lemma pot_zero (hG : Fintype.card G = 2 ^ s) (T : Finset G) : pot T {0} = 2 ^ s + T.card := by
  unfold pot load
  have : ∀ x : G, (2:ℝ) ^ (T.filter fun τ => τ + x ∈ ({0} : Finset G)).card =
      1 + if x ∈ T then 1 else 0 := by
    intro x
    have e : (T.filter fun τ => τ + x ∈ ({0} : Finset G)) = T.filter (· = x) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h'⟩; refine ⟨h, ?_⟩
        rw [← sub_eq_zero, bin_sub]; exact h'
      · rintro ⟨h, h'⟩; exact ⟨h, by rw [h', bin_add_self]⟩
    rw [e]
    by_cases hx : x ∈ T
    · have h3 : T.filter (· = x) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hx, rfl⟩
      rw [h3]; simp [hx]; norm_num
    · have h3 : T.filter (· = x) = ∅ := Finset.filter_eq_empty_iff.2 fun y hy h => hx (h ▸ hy)
      rw [h3]; simp [hx]
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  simp [hG]

lemma exists_low_load (hG : Fintype.card G = 2 ^ s) (T : Finset G) (d : ℕ) (hd : d ≤ s) :
    ∃ S : Finset G, Closed S ∧ S.card = 2 ^ d ∧
      pot T S ≤ 2 ^ s * (1 + T.card / 2 ^ s) ^ (2 ^ d) := by
  induction d with
  | zero =>
    refine ⟨{0}, closed_zero, by simp, ?_⟩
    rw [pot_zero hG, pow_zero, pow_one, mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
  | succ d ih =>
    obtain ⟨S, hS, hc, hp⟩ := ih (by omega)
    have hlt : S.card < 2 ^ s := by rw [hc]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨z, hz, hz'⟩ := pot_step T hS hG hlt
    refine ⟨adj S z, adj_closed hS z, by rw [adj_card hS hz, hc, pow_succ]; ring, ?_⟩
    have h0 : 0 ≤ pot T S := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : (0:ℝ) < 2 ^ s := by positivity
    rw [← le_div_iff₀ h2] at hz'
    refine hz'.trans ?_
    rw [div_le_iff₀ h2]
    calc pot T S ^ 2 ≤ (2 ^ s * (1 + T.card / 2 ^ s) ^ (2 ^ d)) ^ 2 := pow_le_pow_left₀ h0 hp 2
      _ = _ := by rw [pow_succ 2 d, pow_mul]; ring

lemma load_le_pot (T S : Finset G) (x : G) : (2:ℝ) ^ load T S x ≤ pot T S :=
  Finset.single_le_sum (f := fun x => (2:ℝ) ^ load T S x) (fun _ _ => by positivity) (Finset.mem_univ x)

/-- A subspace with all coset loads at most `s + 1`. -/
lemma exists_subspace (hG : Fintype.card G = 2 ^ s) (T : Finset G) (d : ℕ) (hd : d ≤ s) (hT : T.card * 2 ^ d ≤ 2 ^ s) :
    ∃ S : Finset G, Closed S ∧ S.card = 2 ^ d ∧ ∀ x, load T S x ≤ s + 1 := by
  obtain ⟨S, hS, hc, hp⟩ := exists_low_load hG T d hd
  refine ⟨S, hS, hc, fun x => ?_⟩
  have h2 : (0:ℝ) < 2 ^ s := by positivity
  have h1 : (1 + (T.card : ℝ) / 2 ^ s) ^ (2 ^ d) ≤ 3 := by
    have e1 : 1 + (T.card : ℝ) / 2 ^ s ≤ Real.exp ((T.card : ℝ) / 2 ^ s) := by
      have := Real.add_one_le_exp ((T.card : ℝ) / 2 ^ s); linarith
    calc (1 + (T.card : ℝ) / 2 ^ s) ^ (2 ^ d) ≤ Real.exp ((T.card : ℝ) / 2 ^ s) ^ (2 ^ d) :=
          pow_le_pow_left₀ (by positivity) e1 _
      _ = Real.exp ((T.card : ℝ) * 2 ^ d / 2 ^ s) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp 1 := by
          rw [Real.exp_le_exp, div_le_one h2]; exact_mod_cast hT
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h3 := (load_le_pot T S x).trans hp
  have h4 : (2:ℝ) ^ load T S x < 2 ^ (s + 2) := by
    calc (2:ℝ) ^ load T S x ≤ 2 ^ s * 3 := h3.trans (by gcongr)
      _ < 2 ^ s * 4 := by linarith
      _ = 2 ^ (s + 2) := by ring
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 h4
  omega

/-- The sumset of two sets. -/
lemma complement_step (hG : Fintype.card G = 2 ^ s) {S P : Finset G} (hS : Closed S) (hP : Closed P)
    (hSP : ∀ x ∈ S, x ∈ P → x = 0) (hlt : S.card * P.card < 2 ^ s) :
    ∃ z, Closed (adj P z) ∧ (adj P z).card = 2 * P.card ∧ ∀ x ∈ S, x ∈ adj P z → x = 0 := by
  set W := translates S P with hW
  have hWc : W.card ≤ S.card * P.card := by
    exact translates_card_le S P
  obtain ⟨z, hz⟩ : ∃ z, z ∉ W := by
    by_contra h; push Not at h
    have : (univ : Finset G) ⊆ W := fun x _ => h x
    have := Finset.card_le_card this
    rw [Finset.card_univ, hG] at this; omega
  have hzP : z ∉ P := fun h => hz (mem_translates.2 ⟨0, hS.1, z, h, zero_add z⟩)
  refine ⟨z, adj_closed hP z, adj_card hP hzP, fun x hx hxP => ?_⟩
  rcases mem_adj.1 hxP with h | h
  · exact hSP x hx h
  · exfalso; apply hz
    refine mem_translates.2 ⟨x, hx, x + z, h, ?_⟩
    rw [← add_assoc, bin_add_self, zero_add]

lemma exists_complement (hG : Fintype.card G = 2 ^ s) {S : Finset G} (hS : Closed S) (d : ℕ) (hc : S.card = 2 ^ d) :
    ∀ j, d + j ≤ s → ∃ P : Finset G, Closed P ∧ P.card = 2 ^ j ∧
      ∀ x ∈ S, x ∈ P → x = 0 := by
  intro j
  induction j with
  | zero => intro _; exact ⟨{0}, closed_zero, by simp, fun x _ h => by simpa using h⟩
  | succ j ih =>
    intro hj
    obtain ⟨P, hP, hPc, hSP⟩ := ih (by omega)
    have hlt : S.card * P.card < 2 ^ s := by
      rw [hc, hPc, ← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨z, h1, h2, h3⟩ := complement_step hG hS hP hSP hlt
    exact ⟨adj P z, h1, by rw [h2, hPc, pow_succ]; ring, h3⟩

lemma translates_card {S P Y : Finset G} (hS : Closed S) (hP : Closed P)
    (hSP : ∀ x ∈ S, x ∈ P → x = 0) (hY : Y ⊆ S) : (translates P Y).card = P.card * Y.card := by
  refine translates_card_eq P Y fun p hp y hy p' hp' y' hy' he => ?_
  have h1 : p + p' = y + y' := by
    have : p + y + (p' + y) = p' + y' + (p' + y) := by rw [he]
    have e1 : p + y + (p' + y) = p + p' := by rw [add_add_add_comm, bin_add_self, add_zero]
    have e2 : p' + y' + (p' + y) = y + y' := by
      rw [add_add_add_comm, bin_add_self, zero_add, add_comm]
    rw [e1, e2] at this; exact this
  have h2 : p + p' = 0 := hSP _ (h1 ▸ hS.2 _ (hY hy) _ (hY hy')) (hP.2 _ hp _ hp')
  have h3 : p = p' := by
    have := congrArg (· + p') h2; simp only [add_assoc, bin_add_self, add_zero, zero_add] at this
    exact this
  subst h3
  exact ⟨rfl, add_left_cancel he⟩

end

end ChaeLeeThreefoldSumsets
