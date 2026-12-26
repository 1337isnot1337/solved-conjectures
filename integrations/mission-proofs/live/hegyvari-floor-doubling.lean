import Definitions.Def_Prove2MeFloorDoubling

open Prove2MeFloorDoubling

open scoped BigOperators

set_option autoImplicit false

noncomputable section
open Classical Filter Topology

namespace U286

structure Fl (a : ℕ → ℕ) : Prop where
  pos : 1 ≤ a 0
  lo : ∀ i, 2 * a i ≤ a (i+1)
  hi : ∀ i, a (i+1) ≤ 2 * a i + 1

theorem Fl.two_pow {a : ℕ → ℕ} (h : Fl a) (i : ℕ) : 2 ^ i ≤ a i := by
  induction i with
  | zero => simpa using h.pos
  | succ i ih => have := h.lo i; rw [pow_succ]; omega

theorem Fl.one_le {a : ℕ → ℕ} (h : Fl a) (i : ℕ) : 1 ≤ a i :=
  le_trans (Nat.one_le_two_pow) (h.two_pow i)

def G (a : ℕ → ℕ) (m p : ℕ) : ℕ :=
  if h : p = 0 then 0 else (p % 2) * a m + G a (m+1) (p / 2)
termination_by p
decreasing_by omega

theorem G_zero (a : ℕ → ℕ) (m : ℕ) : G a m 0 = 0 := by rw [G]; simp

theorem G_even (a : ℕ → ℕ) (m p : ℕ) : G a m (2*p) = G a (m+1) p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [G_zero]
  · rw [G, dif_neg (by omega)]
    have h1 : 2*p%2 = 0 := by omega
    have h2 : 2*p/2 = p := by omega
    rw [h1, h2]; simp

theorem G_odd (a : ℕ → ℕ) (m p : ℕ) : G a m (2*p+1) = a m + G a (m+1) p := by
  rw [G, dif_neg (by omega)]
  have h1 : (2*p+1)%2 = 1 := by omega
  have h2 : (2*p+1)/2 = p := by omega
  rw [h1, h2]; simp

theorem G_one (a : ℕ → ℕ) (m : ℕ) : G a m 1 = a m := by
  have := G_odd a m 0; simpa [G_zero] using this

theorem G_add (a : ℕ → ℕ) : ∀ k m p r, p < 2^k → G a m (p + 2^k*r) = G a m p + G a (m+k) r := by
  intro k
  induction k with
  | zero => intro m p r hp; have : p = 0 := by simpa using hp
            subst this; simp [G_zero]
  | succ k ih =>
    intro m p r hp
    have e : m + 1 + k = m + (k+1) := by ring
    rw [pow_succ] at hp
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · have : 2*q + 2^(k+1)*r = 2*(q + 2^k*r) := by ring
      rw [this, G_even, G_even, ih (m+1) q r (by omega), e]
    · have : 2*q + 1 + 2^(k+1)*r = 2*(q + 2^k*r) + 1 := by ring
      rw [this, G_odd, G_odd, ih (m+1) q r (by omega), e, add_assoc]

theorem G_pow (a : ℕ → ℕ) (m k : ℕ) : G a m (2^k) = a (m+k) := by
  have := G_add a k m 0 1 (by positivity)
  simpa [G_zero, G_one] using this

theorem G_succ_lo {a : ℕ → ℕ} (h : Fl a) : ∀ p m, G a m p + a m ≤ G a m (p+1) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro m
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · rw [G_odd, G_even]; omega
    · have e : 2*q+1+1 = 2*(q+1) := by ring
      rw [e, G_even, G_odd]
      have := ih q (by omega) (m+1)
      have := h.lo m
      omega

theorem G_succ_hi {a : ℕ → ℕ} (h : Fl a) : ∀ k p m, ¬ 2^k ∣ p + 1 → G a m (p+1) ≤ G a m p + a m + k := by
  intro k
  induction k with
  | zero => intro p m hp; simp at hp
  | succ k ih =>
    intro p m hp
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · rw [G_odd, G_even]; omega
    · have e : 2*q+1+1 = 2*(q+1) := by ring
      rw [e] at hp ⊢
      rw [G_even, G_odd]
      have := ih q (m+1) (fun hd => hp (by rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 hd))
      have := h.hi m
      omega

theorem G_strictMono {a : ℕ → ℕ} (h : Fl a) (m : ℕ) : StrictMono (G a m) :=
  strictMono_nat_of_lt_succ fun p => by
    have := G_succ_lo h p m; have := h.one_le m; omega

theorem G_inj {a : ℕ → ℕ} (h : Fl a) (m : ℕ) : Function.Injective (G a m) := (G_strictMono h m).injective

theorem G_bound {a : ℕ → ℕ} (h : Fl a) {k p : ℕ} (m : ℕ) (hp : p < 2^k) : G a m p + a m ≤ a (m+k) := by
  rw [← G_pow a m k]
  exact (G_succ_lo h p m).trans ((G_strictMono h m).monotone hp)

theorem G_sep {a : ℕ → ℕ} (h : Fl a) {m P Q μ ν : ℕ} (hμ : μ < a m) (hν : ν < a m)
    (e : G a m P + μ = G a m Q + ν) : P = Q ∧ μ = ν := by
  rcases lt_trichotomy P Q with hl | hl | hl
  · have := G_succ_lo h P m
    have := (G_strictMono h m).monotone (show P + 1 ≤ Q from hl)
    omega
  · subst hl; exact ⟨rfl, by omega⟩
  · have := G_succ_lo h Q m
    have := (G_strictMono h m).monotone (show Q + 1 ≤ P from hl)
    omega

theorem G_split (a : ℕ → ℕ) (m k y : ℕ) : G a m y = G a m (y % 2^k) + G a (m+k) (y / 2^k) := by
  rw [← G_add a k m _ _ (Nat.mod_lt _ (by positivity)), Nat.mod_add_div]

theorem split_add (k y : ℕ) : (y + 2^k) % 2^k = y % 2^k ∧ (y + 2^k)/2^k = y/2^k + 1 :=
  ⟨Nat.add_mod_right _ _, Nat.add_div_right _ (by positivity)⟩

theorem G_flip_even (a : ℕ → ℕ) (m k y : ℕ) (hy : (y/2^k)%2 = 0) :
    G a m (y + 2^k) = G a m y + a (m+k) := by
  rw [G_split a m k y, G_split a m k (y+2^k), (split_add k y).1, (split_add k y).2]
  obtain ⟨z, hz⟩ : ∃ z, y/2^k = 2*z := ⟨y/2^k/2, by omega⟩
  rw [hz, G_odd, G_even]; ring

theorem G_flip_carry (a : ℕ → ℕ) (m k y : ℕ) (hy : (y/2^k)%4 = 1) :
    G a m (y + 2^k) + a (m+k) = G a m y + a (m+k+1) := by
  rw [G_split a m k y, G_split a m k (y+2^k), (split_add k y).1, (split_add k y).2]
  obtain ⟨z, hz⟩ : ∃ z, y/2^k = 2*(2*z)+1 := ⟨y/2^k/4, by omega⟩
  have e : 2*(2*z)+1+1 = 2*(2*z+1) := by ring
  rw [hz, e, G_even, G_odd, G_odd, G_even]; ring

theorem G_subset (a : ℕ → ℕ) : ∀ p m, ∃ S : Finset ℕ, (∀ i ∈ S, m ≤ i) ∧ ∑ i ∈ S, a i = G a m p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro m
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨∅, by simp, by simp [G_zero]⟩
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · obtain ⟨S, h1, h2⟩ := ih q (by omega) (m+1)
      exact ⟨S, fun i hi => by have := h1 i hi; omega, by rw [G_even, h2]⟩
    · obtain ⟨S, h1, h2⟩ := ih q (by omega) (m+1)
      have hm : m ∉ S := fun hi => by have := h1 m hi; omega
      refine ⟨insert m S, fun i hi => ?_, by rw [G_odd, Finset.sum_insert hm, h2]⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · have := h1 i hi; omega

/-! windows -/

theorem copies_succ (a : ℕ → ℕ) (m k : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.range (2^(k+1)), ∑ l ∈ Finset.range (a m), f (G a m p + l)
      = ∑ p ∈ Finset.range (2^k), ∑ l ∈ Finset.range (a m), f (G a m p + l)
      + ∑ p ∈ Finset.range (2^k), ∑ l ∈ Finset.range (a m), f (a (m+k) + (G a m p + l)) := by
  rw [pow_succ, mul_two, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro l _
  have := G_add a k m p 1 (Finset.mem_range.1 hp)
  rw [mul_one, G_one, add_comm p] at this
  rw [this]; congr 1; ring

theorem win_lo {a : ℕ → ℕ} (h : Fl a) (m : ℕ) : ∀ k (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
    ∑ p ∈ Finset.range (2^k), ∑ l ∈ Finset.range (a m), f (G a m p + l) ≤ ∑ x ∈ Finset.range (a (m+k)), f x := by
  intro k
  induction k with
  | zero => intro f hf; simp [G_zero]
  | succ k ih =>
    intro f hf
    rw [copies_succ]
    obtain ⟨d, hd⟩ : ∃ d, a (m+(k+1)) = a (m+k) + (a (m+k) + d) :=
      ⟨a (m+(k+1)) - 2*a (m+k), by have := h.lo (m+k); rw [← add_assoc]; omega⟩
    rw [hd, Finset.sum_range_add, Finset.sum_range_add (fun x => f (a (m+k) + x))]
    have h1 := ih f hf
    have h2 := ih (fun x => f (a (m+k) + x)) (fun x => hf _)
    have h3 : 0 ≤ ∑ x ∈ Finset.range d, f (a (m+k) + (a (m+k) + x)) := Finset.sum_nonneg fun x _ => hf _
    linarith

theorem win_hi {a : ℕ → ℕ} (h : Fl a) (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∀ k (f : ℕ → ℝ), (∀ x, f x ≤ C) →
    ∑ x ∈ Finset.range (a (m+k)), f x
      ≤ ∑ p ∈ Finset.range (2^k), ∑ l ∈ Finset.range (a m), f (G a m p + l) + (2^k - 1) * C := by
  intro k
  induction k with
  | zero => intro f hf; simp [G_zero]
  | succ k ih =>
    intro f hf
    rw [copies_succ]
    have h1 := ih f hf
    have h2 := ih (fun x => f (a (m+k) + x)) (fun x => hf _)
    have hl := h.lo (m+k)
    have hh := h.hi (m+k)
    have e : m + (k+1) = m+k+1 := by ring
    rw [e]
    rcases Nat.lt_or_ge (2 * a (m+k)) (a (m+k+1)) with h4 | h4
    · have hd : a (m+k+1) = a (m+k) + (a (m+k) + 1) := by omega
      rw [hd, Finset.sum_range_add, Finset.sum_range_add (fun x => f (a (m+k) + x))]
      have h3 := hf (a (m+k) + (a (m+k) + 0))
      simp only [Finset.sum_range_one]
      rw [pow_succ]; linarith
    · have hd : a (m+k+1) = a (m+k) + a (m+k) := by omega
      rw [hd, Finset.sum_range_add]
      rw [pow_succ]; linarith

theorem win_card {a : ℕ → ℕ} (h : Fl a) (m k : ℕ) : 2^k * a m ≤ a (m+k) := by
  induction k with
  | zero => simp
  | succ k ih => have := h.lo (m+k); rw [← add_assoc, pow_succ]; nlinarith

theorem nest (s : ℕ) (f : ℕ → ℝ) : ∀ j, ∑ p ∈ Finset.range (2^(s+j)), f p
    = ∑ z ∈ Finset.range (2^j), ∑ y ∈ Finset.range (2^s), f (y + 2^s*z) := by
  have key : ∀ n, ∑ p ∈ Finset.range (2^s*n), f p
    = ∑ z ∈ Finset.range n, ∑ y ∈ Finset.range (2^s), f (y + 2^s*z) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1; apply Finset.sum_congr rfl; intro y _; rw [add_comm]
  intro j; rw [pow_add, key]

/-! real bounds -/
def fl (α : ℝ) (i : ℕ) : ℕ := ⌊(2:ℝ)^i * α⌋₊

theorem fl_Fl {α : ℝ} (hα : 1 ≤ α) : Fl (fl α) := by
  have h0 : ∀ i, (0:ℝ) ≤ 2^i * α := fun i => by positivity
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · unfold fl; rw [Nat.one_le_floor_iff]; simpa using hα
  · unfold fl
    apply Nat.le_floor
    have := Nat.floor_le (h0 i)
    push_cast; rw [pow_succ]; linarith
  · unfold fl
    rw [← Nat.lt_succ_iff, Nat.floor_lt (h0 _)]
    have := Nat.lt_floor_add_one ((2:ℝ)^i * α)
    push_cast; rw [pow_succ]; linarith

theorem fl_le {α : ℝ} (hα : 0 ≤ α) (i : ℕ) : (fl α i : ℝ) ≤ 2^i * α := Nat.floor_le (by positivity)
theorem lt_fl (α : ℝ) (i : ℕ) : 2^i * α < (fl α i : ℝ) + 1 := Nat.lt_floor_add_one _

theorem G_real {α : ℝ} (hα : 0 ≤ α) : ∀ k m p : ℕ, p < 2^k →
    (2:ℝ)^m * α * p - k ≤ G (fl α) m p ∧ (G (fl α) m p : ℝ) ≤ 2^m * α * p := by
  intro k
  induction k with
  | zero => intro m p hp; have : p = 0 := by simpa using hp
            subst this; simp [G_zero]
  | succ k ih =>
    intro m p hp
    rw [pow_succ] at hp
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · obtain ⟨h1, h2⟩ := ih (m+1) q (by omega)
      rw [G_even]; push_cast; rw [pow_succ] at h1 h2
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := ih (m+1) q (by omega)
      have h3 := fl_le hα m
      have h4 := lt_fl α m
      rw [G_odd]; push_cast; rw [pow_succ] at h1 h2
      constructor <;> linarith

/-! ultralimit averages -/
def ul (f : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) f

theorem ul_tendsto {f : ℕ → ℝ} {C : ℝ} (h : ∀ r, |f r| ≤ C) :
    Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 (ul f)) := by
  have hc : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  obtain ⟨x, _, hx⟩ := hc.ultrafilter_le_nhds (Ultrafilter.map f (hyperfilter ℕ)) (by
    rw [le_principal_iff]
    have : ∀ᶠ r in (hyperfilter ℕ : Filter ℕ), f r ∈ Set.Icc (-C) C :=
      Filter.Eventually.of_forall fun r => abs_le.1 (h r)
    exact this)
  exact tendsto_nhds_limUnder ⟨x, hx⟩

def avg (n : ℕ) (F : ℤ → ℝ) : ℝ := (∑ x ∈ Finset.range n, F (x:ℤ)) / n

theorem avg_abs {n : ℕ} {F : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |F x| ≤ C) : |avg n F| ≤ C := by
  unfold avg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hC
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc _ ≤ ∑ x ∈ Finset.range n, |F (x:ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Finset.range n, C := Finset.sum_le_sum fun x _ => h _
      _ = C * n := by simp [mul_comm]

def Bd (F : ℕ → ℤ → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ r x, |F r x| ≤ C

theorem Bd.add {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : Bd (F + G) := by
  obtain ⟨C, h0, h⟩ := hF; obtain ⟨D, h0', h'⟩ := hG
  exact ⟨C + D, by positivity, fun r x => (abs_add_le _ _).trans (add_le_add (h r x) (h' r x))⟩
theorem Bd.mul {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : Bd (F * G) := by
  obtain ⟨C, h0, h⟩ := hF; obtain ⟨D, h0', h'⟩ := hG
  exact ⟨C * D, by positivity, fun r x => by
    show |F r x * G r x| ≤ _
    rw [abs_mul]; exact mul_le_mul (h r x) (h' r x) (abs_nonneg _) h0⟩
theorem Bd.smul {F : ℕ → ℤ → ℝ} (c : ℝ) (hF : Bd F) : Bd (c • F) := by
  obtain ⟨C, h0, h⟩ := hF
  exact ⟨|c| * C, by positivity, fun r x => by
    show |c * F r x| ≤ _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h r x) (abs_nonneg _)⟩
theorem Bd.zero : Bd 0 := ⟨0, le_rfl, fun r x => by simp⟩
theorem Bd.sub {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : Bd (F - G) := by
  have : F - G = F + (-1:ℝ) • G := by ext r x; simp [sub_eq_add_neg]
  rw [this]; exact hF.add (hG.smul _)
theorem Bd.sum {ι : Type} (s : Finset ι) {F : ι → ℕ → ℤ → ℝ} (h : ∀ i ∈ s, Bd (F i)) : Bd (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Bd.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- shift -/
def sh (z : ℤ) (F : ℕ → ℤ → ℝ) : ℕ → ℤ → ℝ := fun r x => F r (x + z)
theorem Bd.sh {F : ℕ → ℤ → ℝ} (z : ℤ) (hF : Bd F) : Bd (sh z F) := by
  obtain ⟨C, h0, h⟩ := hF; exact ⟨C, h0, fun r x => h r _⟩

def L (A : ℕ → ℕ) (F : ℕ → ℤ → ℝ) : ℝ := ul fun r => avg (A r) (F r)

theorem L_tendsto (A : ℕ → ℕ) {F : ℕ → ℤ → ℝ} (hF : Bd F) :
    Tendsto (fun r => avg (A r) (F r)) (hyperfilter ℕ : Filter ℕ) (𝓝 (L A F)) := by
  obtain ⟨C, h0, h⟩ := hF
  exact ul_tendsto fun r => avg_abs h0 (h r)

theorem avg_add (n : ℕ) (F G : ℤ → ℝ) : avg n (F + G) = avg n F + avg n G := by
  simp [avg, Finset.sum_add_distrib, add_div]
theorem avg_smul (n : ℕ) (c : ℝ) (F : ℤ → ℝ) : avg n (c • F) = c * avg n F := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

theorem L_add (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : L A (F + G) = L A F + L A G := by
  refine tendsto_nhds_unique (L_tendsto A (hF.add hG)) ?_
  simpa [avg_add] using (L_tendsto A hF).add (L_tendsto A hG)
theorem L_smul (A : ℕ → ℕ) (c : ℝ) {F : ℕ → ℤ → ℝ} (hF : Bd F) : L A (c • F) = c * L A F := by
  refine tendsto_nhds_unique (L_tendsto A (hF.smul c)) ?_
  simpa [avg_smul] using (L_tendsto A hF).const_mul c

theorem L_le_of (A : ℕ → ℕ) {F : ℕ → ℤ → ℝ} (hF : Bd F) {c : ℝ} (h : ∀ᶠ r in atTop, avg (A r) (F r) ≤ c) :
    L A F ≤ c := by
  refine le_of_tendsto (L_tendsto A hF) ?_
  exact (Nat.hyperfilter_le_atTop) h
theorem le_L_of (A : ℕ → ℕ) {F : ℕ → ℤ → ℝ} (hF : Bd F) {c : ℝ} (h : ∀ᶠ r in atTop, c ≤ avg (A r) (F r)) :
    c ≤ L A F := by
  refine ge_of_tendsto (L_tendsto A hF) ?_
  exact (Nat.hyperfilter_le_atTop) h

theorem L_nonneg (A : ℕ → ℕ) {F : ℕ → ℤ → ℝ} (hF : Bd F) (h : ∀ r x, 0 ≤ F r x) : 0 ≤ L A F :=
  le_L_of A hF (Filter.Eventually.of_forall fun r => by
    unfold avg; exact div_nonneg (Finset.sum_nonneg fun x _ => h r _) (Nat.cast_nonneg _))

theorem L_mono (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) (h : ∀ r x, F r x ≤ G r x) :
    L A F ≤ L A G := by
  refine le_of_tendsto_of_tendsto (L_tendsto A hF) (L_tendsto A hG) (Filter.Eventually.of_forall fun r => ?_)
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h r _) (Nat.cast_nonneg _)

theorem L_sh1 {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) {F : ℕ → ℤ → ℝ} (hF : Bd F) : L A (sh 1 F) = L A F := by
  have h1 := (L_tendsto A (hF.sh 1)).sub (L_tendsto A hF)
  have h2 : Tendsto (fun r => avg (A r) (sh 1 F r) - avg (A r) (F r)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    obtain ⟨C, h0, h⟩ := hF
    have h3 : Tendsto (fun r => (2*C) / (A r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hA)
    refine squeeze_zero_norm (fun r => ?_) h3
    have e : avg (A r) (sh 1 F r) - avg (A r) (F r) = (F r (A r) - F r 0) / A r := by
      unfold avg sh
      rw [← sub_div, ← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub (fun x : ℕ => F r (x:ℤ)) (A r)
      push_cast at this; rw [this]
    rw [e, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (A r) : (0:ℝ) ≤ A r)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have := h r (A r); have := h r 0
    calc _ ≤ |F r (A r)| + |F r 0| := abs_sub _ _
      _ ≤ _ := by linarith
  have := tendsto_nhds_unique h1 h2
  linarith

theorem L_sh {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) {F : ℕ → ℤ → ℝ} (hF : Bd F) (z : ℤ) :
    L A (sh z F) = L A F := by
  have key : ∀ z : ℤ, L A (sh (z+1) F) = L A (sh z F) := fun z => by
    rw [← L_sh1 hA (hF.sh z)]
    congr 1; ext r x; simp only [sh]; congr 1; ring
  induction z using Int.induction_on with
  | zero => congr 1; ext r x; simp [sh]
  | succ i ih => rw [key, ih]
  | pred i ih => rw [← ih, ← key (-(i:ℤ) - 1)]; congr 2; ring

/-! the Hilbert space -/
def BV : Submodule ℝ (ℕ → ℤ → ℝ) where
  carrier := {F | Bd F}
  add_mem' := fun h h' => Bd.add h h'
  zero_mem' := Bd.zero
  smul_mem' := fun c _ h => Bd.smul c h

def V (_A : ℕ → ℕ) : Type := BV
instance (A : ℕ → ℕ) : AddCommGroup (V A) := inferInstanceAs (AddCommGroup BV)
instance (A : ℕ → ℕ) : Module ℝ (V A) := inferInstanceAs (Module ℝ BV)

def Vcore (A : ℕ → ℕ) : PreInnerProductSpace.Core ℝ (V A) where
  inner F G := L A (F.1 * G.1)
  conj_inner_symm F G := by
    show L A (G.1 * F.1) = L A (F.1 * G.1)
    rw [mul_comm]
  re_inner_nonneg F := by
    show 0 ≤ L A (F.1 * F.1)
    exact L_nonneg A (Bd.mul F.2 F.2) fun r x => mul_self_nonneg _
  add_left F G K := by
    show L A ((F.1 + G.1) * K.1) = L A (F.1 * K.1) + L A (G.1 * K.1)
    rw [add_mul, L_add A (Bd.mul F.2 K.2) (Bd.mul G.2 K.2)]
  smul_left F G c := by
    show L A ((c • F.1) * G.1) = c * L A (F.1 * G.1)
    rw [smul_mul_assoc, L_smul A c (Bd.mul F.2 G.2)]

instance (A : ℕ → ℕ) : SeminormedAddCommGroup (V A) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (V A) _ _ _ (Vcore A)
instance (A : ℕ → ℕ) : InnerProductSpace ℝ (V A) := InnerProductSpace.ofCore (Vcore A)

theorem V_inner (A : ℕ → ℕ) (F G : V A) : inner ℝ F G = L A (F.1 * G.1) := rfl

def mkV (A : ℕ → ℕ) (F : ℕ → ℤ → ℝ) (h : Bd F) : V A := ⟨F, h⟩

abbrev H (A : ℕ → ℕ) := UniformSpace.Completion (V A)

def em (A : ℕ → ℕ) (F : ℕ → ℤ → ℝ) : H A := if h : Bd F then ((mkV A F h : V A) : H A) else 0

theorem em_def (A : ℕ → ℕ) {F : ℕ → ℤ → ℝ} (h : Bd F) : em A F = ((mkV A F h : V A) : H A) := by
  unfold em; rw [dif_pos h]

theorem em_inner (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) :
    inner ℝ (em A F) (em A G) = L A (F * G) := by
  rw [em_def A hF, em_def A hG, UniformSpace.Completion.inner_coe]; rfl

theorem em_add (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : em A (F + G) = em A F + em A G := by
  rw [em_def A hF, em_def A hG, em_def A (hF.add hG), ← UniformSpace.Completion.coe_add]; rfl
theorem em_smul (A : ℕ → ℕ) (c : ℝ) {F : ℕ → ℤ → ℝ} (hF : Bd F) : em A (c • F) = c • em A F := by
  rw [em_def A hF, em_def A (hF.smul c), ← UniformSpace.Completion.coe_smul]; rfl
theorem em_sub (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : em A (F - G) = em A F - em A G := by
  have : F - G = F + (-1:ℝ) • G := by ext r x; simp [sub_eq_add_neg]
  rw [this, em_add A hF (hG.smul _), em_smul A _ hG]; simp [sub_eq_add_neg]
theorem em_zero (A : ℕ → ℕ) : em A 0 = 0 := by
  have := em_smul A 0 Bd.zero; simpa using this
theorem em_sum (A : ℕ → ℕ) {ι : Type} (s : Finset ι) {F : ι → ℕ → ℤ → ℝ} (h : ∀ i ∈ s, Bd (F i)) :
    em A (∑ i ∈ s, F i) = ∑ i ∈ s, em A (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using em_zero A
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, em_add A (h i (Finset.mem_insert_self _ _))
      (Bd.sum s fun j hj => h j (Finset.mem_insert_of_mem hj)), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem em_norm_sq (A : ℕ → ℕ) {F : ℕ → ℤ → ℝ} (hF : Bd F) : ‖em A F‖^2 = L A (F * F) := by
  rw [← em_inner A hF hF, real_inner_self_eq_norm_sq]

theorem em_norm_mono (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) (h : ∀ r x, |F r x| ≤ |G r x|) :
    ‖em A F‖ ≤ ‖em A G‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [em_norm_sq A hF, em_norm_sq A hG]
  apply L_mono A (hF.mul hF) (hG.mul hG)
  intro r x
  show F r x * F r x ≤ G r x * G r x
  rw [← abs_mul_abs_self, ← abs_mul_abs_self (G r x)]
  exact mul_self_le_mul_self (abs_nonneg _) (h r x)

theorem em_norm_le (A : ℕ → ℕ) {F : ℕ → ℤ → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ r x, |F r x| ≤ C) : ‖em A F‖ ≤ C := by
  have hF : Bd F := ⟨C, h0, h⟩
  apply le_of_sq_le_sq _ h0
  rw [em_norm_sq A hF]
  apply L_le_of A (hF.mul hF)
  refine Filter.Eventually.of_forall fun r => (le_abs_self _).trans (avg_abs (by positivity) fun x => ?_)
  show |F r x * F r x| ≤ _
  rw [abs_mul, sq]; exact mul_le_mul (h r x) (h r x) (abs_nonneg _) h0

theorem em_dense (A : ℕ → ℕ) (x : H A) {ε : ℝ} (hε : 0 < ε) : ∃ F, Bd F ∧ ‖x - em A F‖ < ε := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := V A)).exists_dist_lt x hε
  refine ⟨y.1, y.2, ?_⟩
  rw [em_def A y.2, ← dist_eq_norm]; exact hy

/-- shift on V -/
def Tv {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) (z : ℤ) : V A →ₗᵢ[ℝ] V A where
  toFun F := ⟨sh z F.1, Bd.sh z F.2⟩
  map_add' F G := rfl
  map_smul' c F := rfl
  norm_map' F := by
    have h : ∀ K : V A, ‖K‖^2 = L A (K.1 * K.1) := fun K => by rw [← real_inner_self_eq_norm_sq, V_inner]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [h, h]
    exact L_sh hA (Bd.mul F.2 F.2) z

def T {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) (z : ℤ) : H A →ₗᵢ[ℝ] H A where
  toFun := UniformSpace.Completion.map (Tv hA z)
  map_add' x y := by
    have hu := (Tv hA z).isometry.uniformContinuous
    have hc : Continuous (UniformSpace.Completion.map (Tv hA z) : H A → H A) := UniformSpace.Completion.continuous_map
    refine UniformSpace.Completion.induction_on₂ x y (isClosed_eq ?_ ?_) fun F G => ?_
    · exact hc.comp continuous_add
    · exact (hc.comp continuous_fst).add (hc.comp continuous_snd)
    · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.map_coe hu, UniformSpace.Completion.map_coe hu,
        UniformSpace.Completion.map_coe hu, ← UniformSpace.Completion.coe_add, map_add]
  map_smul' c x := by
    have hu := (Tv hA z).isometry.uniformContinuous
    have hc : Continuous (UniformSpace.Completion.map (Tv hA z) : H A → H A) := UniformSpace.Completion.continuous_map
    refine UniformSpace.Completion.induction_on x (isClosed_eq ?_ ?_) fun F => ?_
    · exact hc.comp (continuous_const_smul c)
    · exact hc.const_smul c
    · simp only [RingHom.id_apply]
      rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.map_coe hu, UniformSpace.Completion.map_coe hu,
        ← UniformSpace.Completion.coe_smul, map_smul]
  norm_map' x := by
    have hu := (Tv hA z).isometry.uniformContinuous
    have hc : Continuous (UniformSpace.Completion.map (Tv hA z) : H A → H A) := UniformSpace.Completion.continuous_map
    refine UniformSpace.Completion.induction_on x (isClosed_eq ?_ ?_) fun F => ?_
    · exact continuous_norm.comp hc
    · exact continuous_norm
    · show ‖UniformSpace.Completion.map (Tv hA z) (F : H A)‖ = _
      rw [UniformSpace.Completion.map_coe hu, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        LinearIsometry.norm_map]

theorem T_em {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) (z : ℤ) {F : ℕ → ℤ → ℝ} (hF : Bd F) :
    T hA z (em A F) = em A (sh z F) := by
  rw [em_def A hF, em_def A (hF.sh z)]
  exact UniformSpace.Completion.map_coe (Tv hA z).isometry.uniformContinuous _

theorem T_T {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) (z w : ℤ) (x : H A) : T hA z (T hA w x) = T hA (z+w) x := by
  refine UniformSpace.Completion.induction_on x (isClosed_eq ?_ ?_) fun F => ?_
  · exact (T hA z).continuous.comp (T hA w).continuous
  · exact (T hA _).continuous
  · have := em_def A F.2
    have e : ((F : V A) : H A) = em A F.1 := this.symm
    rw [e, T_em hA w F.2, T_em hA z (Bd.sh w F.2), T_em hA _ F.2]
    congr 1; ext r x; simp only [sh]; congr 1; ring

theorem T_zero {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) (x : H A) : T hA 0 x = x := by
  refine UniformSpace.Completion.induction_on x (isClosed_eq (T hA 0).continuous continuous_id) fun F => ?_
  have e : ((F : V A) : H A) = em A F.1 := (em_def A F.2).symm
  rw [e, T_em hA 0 F.2]
  congr 1; ext r x; simp [sh]

theorem T_adj {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) (z : ℤ) (x y : H A) :
    inner ℝ (T hA z x) y = inner ℝ x (T hA (-z) y) := by
  rw [← (T hA (-z)).inner_map_map (T hA z x) y, T_T, neg_add_cancel, T_zero]

/-! Y side -/
def ps (b M : ℕ → ℕ) (S : Set ℕ) : ℕ → ℤ → ℝ :=
  fun r x => if ∃ P ∈ S, (M r : ℤ) - x = (G b 0 P : ℤ) then 1 else 0

theorem ps_Bd (b M : ℕ → ℕ) (S : Set ℕ) : Bd (ps b M S) :=
  ⟨1, zero_le_one, fun r x => by unfold ps; split_ifs <;> simp⟩

theorem ps_mul {b : ℕ → ℕ} (hb : Fl b) (M : ℕ → ℕ) (S S' : Set ℕ) : ps b M S * ps b M S' = ps b M (S ∩ S') := by
  ext r x
  show ps b M S r x * ps b M S' r x = _
  unfold ps
  by_cases h1 : ∃ P ∈ S, (M r : ℤ) - x = (G b 0 P : ℤ)
  · by_cases h2 : ∃ P ∈ S', (M r : ℤ) - x = (G b 0 P : ℤ)
    · have h3 : ∃ P ∈ S ∩ S', (M r : ℤ) - x = (G b 0 P : ℤ) := by
        obtain ⟨P, hP, e⟩ := h1; obtain ⟨P', hP', e'⟩ := h2
        have : P = P' := G_inj hb 0 (by exact_mod_cast e.symm.trans e')
        subst this; exact ⟨P, ⟨hP, hP'⟩, e⟩
      rw [if_pos h1, if_pos h2, if_pos h3, one_mul]
    · have h3 : ¬ ∃ P ∈ S ∩ S', (M r : ℤ) - x = (G b 0 P : ℤ) := fun ⟨P, hP, e⟩ => h2 ⟨P, hP.2, e⟩
      rw [if_neg h2, if_neg h3, mul_zero]
  · have h3 : ¬ ∃ P ∈ S ∩ S', (M r : ℤ) - x = (G b 0 P : ℤ) := fun ⟨P, hP, e⟩ => h1 ⟨P, hP.1, e⟩
    rw [if_neg h1, if_neg h3, zero_mul]

theorem ps_half {b : ℕ → ℕ} (hb : Fl b) (M : ℕ → ℕ) (S S0 : Set ℕ) (k : ℕ)
    (hS0 : ∀ P, P ∈ S0 ↔ P ∈ S ∧ (P/2^k)%2 = 0)
    (hf : ∀ P, (P ∈ S ↔ P + 2^k ∈ S)) :
    ps b M S = ps b M S0 + sh (b k) (ps b M S0) := by
  ext r x
  show ps b M S r x = ps b M S0 r x + ps b M S0 r (x + b k)
  unfold ps
  have hG : ∀ P, (P/2^k)%2 = 0 → (G b 0 (P + 2^k) : ℤ) = G b 0 P + b k := fun P hP => by
    have := G_flip_even b 0 k P hP; rw [zero_add] at this; exact_mod_cast this
  have hodd : ∀ P, (P/2^k)%2 = 0 → ((P+2^k)/2^k)%2 = 1 := fun P hP => by
    rw [(split_add k P).2]; omega
  by_cases h1 : ∃ P ∈ S0, (M r : ℤ) - x = (G b 0 P : ℤ)
  · have h2 : ¬ ∃ P ∈ S0, (M r : ℤ) - (x + b k) = (G b 0 P : ℤ) := by
      rintro ⟨Q, hQ, e⟩
      obtain ⟨P, hP, e'⟩ := h1
      have h3 := ((hS0 Q).1 hQ).2
      have : P = Q + 2^k := G_inj hb 0 (by have := hG Q h3; exact_mod_cast (by linarith : (G b 0 P : ℤ) = G b 0 (Q+2^k)))
      have h4 := ((hS0 P).1 hP).2
      rw [this, hodd Q h3] at h4; exact absurd h4 one_ne_zero
    have h3 : ∃ P ∈ S, (M r : ℤ) - x = (G b 0 P : ℤ) := by
      obtain ⟨P, hP, e'⟩ := h1; exact ⟨P, ((hS0 P).1 hP).1, e'⟩
    rw [if_pos h1, if_neg h2, if_pos h3, add_zero]
  · by_cases h2 : ∃ P ∈ S0, (M r : ℤ) - (x + b k) = (G b 0 P : ℤ)
    · have h3 : ∃ P ∈ S, (M r : ℤ) - x = (G b 0 P : ℤ) := by
        obtain ⟨P, hP, e'⟩ := h2
        have h4 := (hS0 P).1 hP
        exact ⟨P + 2^k, (hf P).1 h4.1, by rw [hG P h4.2]; linarith⟩
      rw [if_neg h1, if_pos h2, if_pos h3, zero_add]
    · have h3 : ¬ ∃ P ∈ S, (M r : ℤ) - x = (G b 0 P : ℤ) := by
        rintro ⟨P, hP, e⟩
        rcases Nat.mod_two_eq_zero_or_one (P/2^k) with h4 | h4
        · exact h1 ⟨P, (hS0 P).2 ⟨hP, h4⟩, e⟩
        · have hle : 2^k ≤ P := by
            by_contra hlt
            rw [Nat.div_eq_of_lt (by omega)] at h4; simp at h4
          obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 2^k := ⟨P - 2^k, by omega⟩
          have h5 : (Q/2^k)%2 = 0 := by rw [(split_add k Q).2] at h4; omega
          exact h2 ⟨Q, (hS0 Q).2 ⟨(hf Q).2 hP, h5⟩, by rw [hG Q h5] at e; linarith⟩
      rw [if_neg h1, if_neg h2, if_neg h3, add_zero]

def Z (n J : ℕ) : Set ℕ := {P | (P/2^n)%2^J = 0}

theorem Z_zero (n : ℕ) : Z n 0 = Set.univ := by ext P; simp [Z, Nat.mod_one]

theorem Z_succ (n J P : ℕ) : P ∈ Z n (J+1) ↔ P ∈ Z n J ∧ (P/2^(n+J))%2 = 0 := by
  unfold Z
  simp only [Set.mem_setOf_eq]
  rw [Nat.mod_pow_succ, pow_add, ← Nat.div_div_eq_div_mul]
  have : 0 < 2^J := by positivity
  constructor
  · intro h
    have h1 : P/2^n%2^J = 0 := by omega
    refine ⟨h1, ?_⟩
    rw [h1, zero_add] at h
    rcases Nat.mul_eq_zero.1 h with h | h
    · omega
    · exact h
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

theorem Z_free {n J k : ℕ} (h : n + J ≤ k) (P : ℕ) : P ∈ Z n J ↔ P + 2^k ∈ Z n J := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Z
  simp only [Set.mem_setOf_eq]
  have e : P + 2^(n+J+i) = P + 2^n*(2^J*2^i) := by rw [pow_add, pow_add, mul_assoc]
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem L_half {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) {b : ℕ → ℕ} (hb : Fl b) (M : ℕ → ℕ)
    {n J m I : ℕ} (h : m + I ≤ n + J) :
    L A (ps b M (Z n J ∩ Z m I)) = 2 * L A (ps b M (Z n (J+1) ∩ Z m I)) := by
  rw [ps_half hb M (Z n J ∩ Z m I) (Z n (J+1) ∩ Z m I) (n+J)
    (fun P => by rw [Set.mem_inter_iff, Set.mem_inter_iff, Z_succ]; tauto)
    (fun P => by rw [Set.mem_inter_iff, Set.mem_inter_iff, ← Z_free le_rfl, ← Z_free h]),
    L_add A (ps_Bd _ _ _) ((ps_Bd _ _ _).sh _), L_sh hA (ps_Bd _ _ _)]
  ring

theorem L_Z {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) {b : ℕ → ℕ} (hb : Fl b) (M : ℕ → ℕ)
    {n m I : ℕ} (h : m + I ≤ n) (J : ℕ) :
    L A (ps b M (Z n J ∩ Z m I)) = (1/2)^J * L A (ps b M (Z m I)) := by
  induction J with
  | zero => rw [Z_zero, Set.univ_inter]; simp
  | succ J ih =>
    have := L_half hA hb M (n := n) (J := J) (m := m) (I := I) (by omega)
    rw [ih] at this
    rw [pow_succ]; linarith

def th (A b M : ℕ → ℕ) (n J : ℕ) : H A := em A (ps b M (Z n J))
def p0 (A b M : ℕ → ℕ) : H A := em A (ps b M Set.univ)

theorem p0_eq (A b M : ℕ → ℕ) (n : ℕ) : th A b M n 0 = p0 A b M := by unfold th p0; rw [Z_zero]

section
variable {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) {b : ℕ → ℕ} (hb : Fl b) (M : ℕ → ℕ)

theorem th_inner_L (n J m I : ℕ) (hb : Fl b) : inner ℝ (th A b M n J) (th A b M m I) = L A (ps b M (Z n J ∩ Z m I)) := by
  unfold th
  rw [em_inner A (ps_Bd _ _ _) (ps_Bd _ _ _), ps_mul hb]

include hA hb

theorem L_Z0 (n J : ℕ) : L A (ps b M (Z n J)) = (1/2)^J * L A (ps b M Set.univ) := by
  have := L_Z hA hb M (n := n) (m := 0) (I := 0) (by omega) J
  rwa [Z_zero, Set.inter_univ] at this

theorem p0_norm : ‖p0 A b M‖^2 = L A (ps b M Set.univ) := by
  unfold p0; rw [em_norm_sq A (ps_Bd _ _ _), ps_mul hb, Set.inter_self]

theorem th_norm (n J : ℕ) : ‖th A b M n J‖ = Real.sqrt ((1/2)^J) * ‖p0 A b M‖ := by
  have h : ‖th A b M n J‖^2 = (1/2)^J * ‖p0 A b M‖^2 := by
    rw [p0_norm hA hb, ← L_Z0 hA hb M n J]
    unfold th; rw [em_norm_sq A (ps_Bd _ _ _), ps_mul hb, Set.inter_self]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  rw [h, mul_pow, Real.sq_sqrt (by positivity)]

omit hA hb in
/-- weak convergence from asymptotic orthogonality -/
theorem weak0 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (v : ℕ → E) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C)
    (h : ∀ m, ∀ᶠ n in atTop, inner ℝ (v n) (v m) = 0) (K : E) : Tendsto (fun n => inner ℝ (v n) K) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let W : Submodule ℝ E := (Submodule.span ℝ (Set.range v)).topologicalClosure
  haveI : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨y, hy, z, hz, rfl⟩ := W.exists_add_mem_mem_orthogonal K
  have h1 : ∀ n, inner ℝ (v n) z = 0 := fun n =>
    (Submodule.mem_orthogonal W z).1 hz _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
  simp only [inner_add_right, h1, add_zero]
  have h2 : ∀ y' ∈ Submodule.span ℝ (Set.range v), Tendsto (fun n => inner ℝ (v n) y') atTop (𝓝 0) := by
    intro y' hy'
    induction hy' using Submodule.span_induction with
    | mem x hx => obtain ⟨m, rfl⟩ := hx; exact tendsto_const_nhds.congr' ((h m).mono fun n hn => hn.symm)
    | zero => simpa using tendsto_const_nhds
    | add x y _ _ hx hy => simpa [inner_add_right] using hx.add hy
    | smul c x _ hx => simpa [inner_smul_right] using hx.const_mul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y', hy', hd⟩ := Metric.mem_closure_iff.1 (show y ∈ closure (Submodule.span ℝ (Set.range v) : Set E) from hy)
    (ε/(2*(C+1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h2 y' hy') (ε/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq, sub_zero] at h3 ⊢
  have h4 : inner ℝ (v n) y = inner ℝ (v n) y' + inner ℝ (v n) (y - y') := by rw [← inner_add_right]; congr 1; abel
  have h5 : |inner ℝ (v n) (y - y')| ≤ C * ‖y - y'‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  rw [dist_eq_norm] at hd
  have h6 : C * ‖y - y'‖ ≤ ε/2 := by
    calc C * ‖y - y'‖ ≤ (C+1) * (ε/(2*(C+1))) := mul_le_mul (by linarith) hd.le (norm_nonneg _) (by linarith)
      _ = ε/2 := by field_simp
  rw [h4]
  calc _ ≤ |inner ℝ (v n) y'| + |inner ℝ (v n) (y - y')| := abs_add_le _ _
    _ < ε := by linarith

theorem th_weak (J : ℕ) (K : H A) :
    Tendsto (fun n => inner ℝ (th A b M n J) K) atTop (𝓝 ((1/2)^J * inner ℝ (p0 A b M) K)) := by
  have h := weak0 (fun n => th A b M n J - ((1/2:ℝ)^J) • p0 A b M) (Real.sqrt ((1/2)^J) * ‖p0 A b M‖ + ‖((1/2:ℝ)^J) • p0 A b M‖)
    (fun n => (norm_sub_le _ _).trans (by rw [th_norm hA hb])) (fun m => by
      filter_upwards [eventually_ge_atTop (m+J)] with n hn
      have e0 : ∀ i, inner ℝ (th A b M i J) (p0 A b M) = (1/2)^J * L A (ps b M Set.univ) := fun i => by
        rw [← p0_eq A b M 0, th_inner_L M _ _ _ _ hb, Z_zero, Set.inter_univ, L_Z0 hA hb]
      have e1 : inner ℝ (th A b M n J) (th A b M m J) = (1/2)^J * ((1/2)^J * L A (ps b M Set.univ)) := by
        rw [th_inner_L M _ _ _ _ hb, L_Z hA hb M hn, L_Z0 hA hb]
      have e2 : inner ℝ (p0 A b M) (p0 A b M) = L A (ps b M Set.univ) := by
        rw [real_inner_self_eq_norm_sq, p0_norm hA hb]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
      rw [real_inner_comm (th A b M m J) (p0 A b M), e0, e0, e1, e2]
      simp) K
  have h2 := h.add_const ((1/2)^J * inner ℝ (p0 A b M) K)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [inner_sub_left, inner_smul_left]; simp

theorem th_split (n J : ℕ) : th A b M n J = th A b M n (J+1) + T hA (b (n+J)) (th A b M n (J+1)) := by
  unfold th
  rw [T_em hA _ (ps_Bd _ _ _), ← em_add A (ps_Bd _ _ _) ((ps_Bd _ _ _).sh _)]
  congr 1
  exact ps_half hb M _ _ (n+J) (fun P => Z_succ n J P) (fun P => Z_free le_rfl P)

def ww (e : ℕ → ℤ) (j : ℕ) : ℤ := ∑ i ∈ Finset.range j, e i
omit hA hb in
theorem ww_succ (e : ℕ → ℤ) (j : ℕ) : ww e (j+1) = ww e j + e j := Finset.sum_range_succ _ _

theorem p0_exp (n : ℕ) (e : ℕ → ℤ) : ∀ J, (∀ i < J, (b (n+i+1) : ℤ) - 2 * b (n+i) = e i) →
    T hA (b n) (p0 A b M) = ∑ j ∈ Finset.range J, T hA (-ww e j) (th A b M n j - th A b M n (j+1))
      + T hA (-ww e J) (T hA (b (n+J)) (th A b M n J)) := by
  intro J
  induction J with
  | zero => intro _; simp [ww, T_zero, p0_eq]
  | succ J ih =>
    intro he
    rw [ih fun i hi => he i (by omega), Finset.sum_range_succ, add_assoc]
    congr 1
    have h1 := th_split hA hb M n J
    have h2 : T hA (b (n+J)) (th A b M n J)
        = (th A b M n J - th A b M n (J+1)) + T hA (-e J) (T hA (b (n+(J+1))) (th A b M n (J+1))) := by
      have h3 : T hA (b (n+J)) (th A b M n (J+1)) = th A b M n J - th A b M n (J+1) := by
        rw [eq_sub_iff_add_eq, add_comm]; exact h1.symm
      conv_lhs => rw [h1]
      rw [map_add, h3, ← h3, T_T, T_T]
      congr 3
      have := he J (by omega)
      rw [← add_assoc]; linarith
    rw [h2, map_add, T_T, ww_succ]
    congr 3; ring

def QQ (e : ℕ → ℤ) (J : ℕ) (x : H A) : H A := ∑ j ∈ Finset.range J, ((1/2:ℝ)^(j+1)) • T hA (-ww e j) x

theorem WY {F : Filter ℕ} {ν : ℕ → ℕ} (hν : Tendsto ν F atTop) (e : ℕ → ℤ)
    (he : ∀ i, ∀ᶠ R in F, (b (ν R + i + 1) : ℤ) - 2 * b (ν R + i) = e i) (J : ℕ) (K : H A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in F, |inner ℝ (T hA (b (ν R)) (p0 A b M)) K - inner ℝ (QQ hA e J (p0 A b M)) K|
      ≤ Real.sqrt ((1/2)^J) * ‖p0 A b M‖ * ‖K‖ + ε := by
  have h1 : Tendsto (fun R => ∑ j ∈ Finset.range J, inner ℝ (T hA (-ww e j) (th A b M (ν R) j - th A b M (ν R) (j+1))) K) F
      (𝓝 (∑ j ∈ Finset.range J, inner ℝ (((1/2:ℝ)^(j+1)) • T hA (-ww e j) (p0 A b M)) K)) := by
    apply tendsto_finset_sum
    intro j _
    have h2 := ((th_weak hA hb M j (T hA (- -ww e j) K)).sub (th_weak hA hb M (j+1) (T hA (- -ww e j) K))).comp hν
    have h3 : (1/2:ℝ)^j * inner ℝ (p0 A b M) (T hA (- -ww e j) K) - (1/2)^(j+1) * inner ℝ (p0 A b M) (T hA (- -ww e j) K)
        = inner ℝ (((1/2:ℝ)^(j+1)) • T hA (-ww e j) (p0 A b M)) K := by
      rw [inner_smul_left, T_adj, pow_succ]; simp; ring
    rw [h3] at h2
    refine h2.congr fun R => ?_
    simp only [Function.comp]
    rw [T_adj, inner_sub_left]
  have h4 := Metric.tendsto_nhds.1 h1 ε hε
  have h5 : ∀ᶠ R in F, ∀ i ∈ Finset.range J, (b (ν R + i + 1) : ℤ) - 2 * b (ν R + i) = e i :=
    (Filter.eventually_all_finset _).2 fun i _ => he i
  filter_upwards [h4, h5] with R h4 h5
  rw [p0_exp hA hb M (ν R) e J fun i hi => h5 i (Finset.mem_range.2 hi), inner_add_left, sum_inner]
  unfold QQ
  rw [sum_inner, add_sub_right_comm]
  rw [Real.dist_eq] at h4
  refine (abs_add_le _ _).trans ?_
  have h6 : |inner ℝ (T hA (-ww e J) (T hA (b (ν R + J)) (th A b M (ν R) J))) K| ≤ Real.sqrt ((1/2)^J) * ‖p0 A b M‖ * ‖K‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map, th_norm hA hb]
  linarith
end

/-! X side -/
def cst (h : ℤ → ℝ) : ℕ → ℤ → ℝ := fun _ => h

def STG (a : ℕ → ℕ) (h : ℤ → ℝ) : Prop := ∃ C : ℝ, ∃ m0 w : ℕ, 0 ≤ C ∧ (∀ x, |h x| ≤ C) ∧
  ∀ m ≥ m0, ∀ P μ : ℕ, w ≤ μ → μ + w < a m → h ((G a m P + μ : ℕ) : ℤ) = h (μ : ℤ)

theorem cbd {g : ℤ → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ x, |g x| ≤ C) : Bd (cst g) := ⟨C, h0, fun _ x => h x⟩

theorem STG.bd {a : ℕ → ℕ} {h : ℤ → ℝ} (H : STG a h) : Bd (cst h) := by
  obtain ⟨C, _, _, h0, h1, _⟩ := H; exact ⟨C, h0, fun _ x => h1 x⟩

theorem STG.add {a : ℕ → ℕ} {h g : ℤ → ℝ} (H : STG a h) (K : STG a g) : STG a (h + g) := by
  obtain ⟨C, m0, w, h0, h1, h2⟩ := H
  obtain ⟨C', m0', w', h0', h1', h2'⟩ := K
  refine ⟨C + C', max m0 m0', max w w', by positivity, fun x => (abs_add_le _ _).trans (add_le_add (h1 x) (h1' x)), ?_⟩
  intro m hm P μ hw hμ
  have := le_max_left w w'; have := le_max_right w w'
  show h _ + g _ = h _ + g _
  rw [h2 m (le_trans (le_max_left _ _) hm) P μ (by omega) (by omega),
    h2' m (le_trans (le_max_right _ _) hm) P μ (by omega) (by omega)]

theorem STG.smul {a : ℕ → ℕ} {h : ℤ → ℝ} (c : ℝ) (H : STG a h) : STG a (c • h) := by
  obtain ⟨C, m0, w, h0, h1, h2⟩ := H
  refine ⟨|c| * C, m0, w, by positivity, fun x => ?_, fun m hm P μ hw hμ => ?_⟩
  · show |c * h x| ≤ _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg _)
  · show c * h _ = c * h _
    rw [h2 m hm P μ hw hμ]

theorem STG.sub {a : ℕ → ℕ} {h g : ℤ → ℝ} (H : STG a h) (K : STG a g) : STG a (h - g) := by
  have : h - g = h + (-1:ℝ) • g := by ext x; simp [sub_eq_add_neg]
  rw [this]; exact H.add (K.smul _)

theorem STG.one (a : ℕ → ℕ) : STG a (fun _ => 1) := ⟨1, 0, 0, zero_le_one, fun _ => by simp, fun _ _ _ _ _ _ => rfl⟩

theorem STG.shift {a : ℕ → ℕ} {h : ℤ → ℝ} (H : STG a h) (z : ℤ) : STG a (fun x => h (x + z)) := by
  obtain ⟨C, m0, w, h0, h1, h2⟩ := H
  refine ⟨C, m0, w + z.natAbs, h0, fun x => h1 _, fun m hm P μ hw hμ => ?_⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : ℕ, (μ' : ℤ) = μ + z := ⟨(μ + z).toNat, by omega⟩
  have := h2 m hm P μ' (by omega) (by omega)
  have e : ((G a m P + μ : ℕ) : ℤ) + z = ((G a m P + μ' : ℕ) : ℤ) := by push_cast; omega
  simp only [e, this, ← hμ']

def ch (a : ℕ → ℕ) (m : ℕ) : ℤ → ℝ := fun x => if ∃ P : ℕ, x = (G a m P : ℤ) then 1 else 0

theorem STG.ch {a : ℕ → ℕ} (ha : Fl a) (m0 : ℕ) : STG a (ch a m0) := by
  refine ⟨1, m0, 0, zero_le_one, fun x => by unfold U286.ch; split_ifs <;> simp, fun m hm P μ _ hμ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  have key : (∃ Q : ℕ, ((G a (m0+i) P + μ : ℕ) : ℤ) = (G a m0 Q : ℤ)) ↔ ∃ Q : ℕ, (μ : ℤ) = (G a m0 Q : ℤ) := by
    constructor
    · rintro ⟨Q, hQ⟩
      have hQ' : G a (m0+i) P + μ = G a m0 Q := by exact_mod_cast hQ
      have h1 := G_split a m0 i Q
      have h2 := G_bound ha m0 (Nat.mod_lt Q (show 0 < 2^i by positivity))
      have h3 := ha.one_le m0
      have := (G_sep ha (P := P) (Q := Q/2^i) (μ := μ) (ν := G a m0 (Q%2^i)) (m := m0+i) (by omega) (by omega) (by omega)).2
      exact ⟨_, by exact_mod_cast this⟩
    · rintro ⟨Q, hQ⟩
      have hQ' : μ = G a m0 Q := by exact_mod_cast hQ
      have hlt : Q < 2^i := by
        by_contra hh
        have := (G_strictMono ha m0).monotone (not_lt.1 hh)
        rw [G_pow] at this; omega
      refine ⟨Q + 2^i*P, ?_⟩
      rw [G_add a i m0 Q P hlt, hQ']; push_cast; ring
  unfold U286.ch
  by_cases h1 : ∃ Q : ℕ, (μ : ℤ) = (G a m0 Q : ℤ)
  · rw [if_pos h1, if_pos (key.2 h1)]
  · rw [if_neg h1, if_neg fun hh => h1 (key.1 hh)]

def DX (A a : ℕ → ℕ) : Submodule ℝ (H A) where
  carrier := {x | ∃ h, STG a h ∧ x = em A (cst h)}
  add_mem' := by
    rintro _ _ ⟨h, hh, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨h + g, hh.add hg, (em_add A hh.bd hg.bd).symm⟩
  zero_mem' := ⟨(0:ℝ) • fun _ => 1, (STG.one a).smul 0, by
    have h : cst ((0:ℝ) • fun _ => (1:ℝ)) = (0:ℝ) • cst (fun _ => (1:ℝ)) := rfl
    rw [h, em_smul A 0 (STG.one a).bd, zero_smul]⟩
  smul_mem' := by
    rintro c _ ⟨h, hh, rfl⟩
    exact ⟨c • h, hh.smul c, (em_smul A c hh.bd).symm⟩

def XX (A a : ℕ → ℕ) : Submodule ℝ (H A) := (DX A a).topologicalClosure

theorem mem_XX {A a : ℕ → ℕ} {h : ℤ → ℝ} (hh : STG a h) : em A (cst h) ∈ XX A a :=
  Submodule.le_topologicalClosure _ ⟨h, hh, rfl⟩

theorem XX_dense {A a : ℕ → ℕ} {x : H A} (hx : x ∈ XX A a) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, STG a h ∧ ‖x - em A (cst h)‖ < ε := by
  obtain ⟨y, ⟨h, hh, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (show x ∈ closure (DX A a : Set (H A)) from hx) ε hε
  exact ⟨h, hh, by rwa [dist_eq_norm] at hd⟩

theorem T_XX {A a : ℕ → ℕ} (hA : Tendsto A atTop atTop) (z : ℤ) {x : H A} (hx : x ∈ XX A a) : T hA z x ∈ XX A a := by
  have : T hA z x ∈ closure (DX A a : Set (H A)) := by
    refine map_mem_closure (T hA z).continuous (show x ∈ closure (DX A a : Set (H A)) from hx) ?_
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨_, hh.shift z, T_em hA z hh.bd⟩
  exact this

/-! weights -/
def om (a : ℕ → ℕ) (m : ℕ) (W : ℕ → ℝ) : ℤ → ℝ :=
  fun x => if h : ∃ p l : ℕ, l < a m ∧ x = ((G a m p + l : ℕ) : ℤ) then W h.choose else 0

theorem om_at {a : ℕ → ℕ} (ha : Fl a) {m : ℕ} (W : ℕ → ℝ) (p : ℕ) {l : ℕ} (hl : l < a m) :
    om a m W ((G a m p + l : ℕ) : ℤ) = W p := by
  have h : ∃ p' l' : ℕ, l' < a m ∧ ((G a m p + l : ℕ) : ℤ) = ((G a m p' + l' : ℕ) : ℤ) := ⟨p, l, hl, rfl⟩
  unfold om
  rw [dif_pos h]
  obtain ⟨l', hl', e⟩ := h.choose_spec
  exact congrArg W (G_sep ha (P := p) (Q := h.choose) hl hl' (by exact_mod_cast e)).1.symm

theorem om_abs {a : ℕ → ℕ} {m : ℕ} {W : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ p, |W p| ≤ C) (x : ℤ) : |om a m W x| ≤ C := by
  unfold om; split_ifs
  · exact h _
  · simpa using hC

def ind (P : Prop) : ℝ := if P then 1 else 0
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_sum {ρ : ℕ} (h : ρ < 8) : ∑ c ∈ Finset.range 8, ind (c = ρ) = 1 := by
  interval_cases ρ <;> simp [ind, Finset.sum_range_succ]
theorem ind_abs (P : Prop) : |ind P| ≤ 1 := by unfold ind; split_ifs <;> simp

theorem om_ind_ne {a : ℕ → ℕ} {m : ℕ} {E : ℕ → Prop} {x : ℤ} (h : om a m (fun p => ind (E p)) x ≠ 0) :
    ∃ p l : ℕ, E p ∧ l < a m ∧ x = ((G a m p + l : ℕ) : ℤ) := by
  unfold om at h
  split_ifs at h with h1
  · obtain ⟨l, hl, e⟩ := h1.choose_spec
    refine ⟨_, l, ?_, hl, e⟩
    by_contra hE; exact h (by simp only [ind]; rw [if_neg hE])
  · exact absurd rfl h

section
variable {A : ℕ → ℕ} {a : ℕ → ℕ} (ha : Fl a) {Nf : ℕ → ℕ} (hN : Tendsto Nf atTop atTop) (hAN : ∀ r, A r = a (Nf r))
include ha hN hAN

theorem ns_bound {S : ℤ → ℝ} {B c : ℝ} (hS0 : ∀ x, 0 ≤ S x) (hS : ∀ x, S x ≤ B) (hc : 0 ≤ c) (m s : ℕ)
    (h : ∀ z, ∑ y ∈ Finset.range (2^s), ∑ l ∈ Finset.range (a m), S ((G a m (y + 2^s*z) + l : ℕ) : ℤ) ≤ 2^s * a m * c) :
    L A (cst S) ≤ c + B / a m := by
  have hB : 0 ≤ B := (hS0 0).trans (hS 0)
  have ham : (0:ℝ) < a m := by exact_mod_cast ha.one_le m
  apply L_le_of A (cbd hB fun x => by rw [abs_of_nonneg (hS0 x)]; exact hS x)
  filter_upwards [hN.eventually_ge_atTop (m+s)] with r hr
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  have e : Nf r = m + (s+j) := by omega
  unfold avg
  rw [hAN r, e]
  have h1 := win_hi ha m hB (s+j) (fun x => S (x:ℤ)) (fun x => hS _)
  rw [nest s (fun p => ∑ l ∈ Finset.range (a m), S ((G a m p + l : ℕ) : ℤ)) j] at h1
  have h2 : ∑ z ∈ Finset.range (2^j), ∑ y ∈ Finset.range (2^s), ∑ l ∈ Finset.range (a m), S ((G a m (y + 2^s*z) + l : ℕ) : ℤ)
      ≤ ∑ z ∈ Finset.range (2^j), (2^s * a m * c) := Finset.sum_le_sum fun z _ => h z
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : ((2:ℝ)^(s+j)) * a m ≤ a (m+(s+j)) := by exact_mod_cast win_card ha m (s+j)
  have hpos : (0:ℝ) < a (m+(s+j)) := by exact_mod_cast ha.one_le _
  rw [div_le_iff₀ hpos]
  have h4 : (2:ℝ)^(s+j) * a m * (c + B / a m) ≤ (c + B/a m) * a (m+(s+j)) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : (2:ℝ)^(s+j) * a m * (c + B / a m) = 2^(s+j) * a m * c + 2^(s+j) * B := by field_simp
  rw [Nat.cast_pow, Nat.cast_ofNat] at h2
  rw [pow_add] at h1 h4 h5
  simp only [cst]
  nlinarith

theorem ns_lower {S : ℤ → ℝ} {B c : ℝ} (hS0 : ∀ x, 0 ≤ S x) (hS : ∀ x, S x ≤ B) (hc : 0 ≤ c) (m s : ℕ)
    (h : ∀ z, 2^s * a m * c ≤ ∑ y ∈ Finset.range (2^s), ∑ l ∈ Finset.range (a m), S ((G a m (y + 2^s*z) + l : ℕ) : ℤ)) :
    c - c / a m ≤ L A (cst S) := by
  have hB : 0 ≤ B := (hS0 0).trans (hS 0)
  have ham : (0:ℝ) < a m := by exact_mod_cast ha.one_le m
  apply le_L_of A (cbd hB fun x => by rw [abs_of_nonneg (hS0 x)]; exact hS x)
  filter_upwards [hN.eventually_ge_atTop (m+s)] with r hr
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  have e : Nf r = m + (s+j) := by omega
  unfold avg
  rw [hAN r, e]
  have h1 := win_lo ha m (s+j) (fun x => S (x:ℤ)) (fun x => hS0 _)
  rw [nest s (fun p => ∑ l ∈ Finset.range (a m), S ((G a m p + l : ℕ) : ℤ)) j] at h1
  have h2 : ∑ z ∈ Finset.range (2^j), (2^s * a m * c)
      ≤ ∑ z ∈ Finset.range (2^j), ∑ y ∈ Finset.range (2^s), ∑ l ∈ Finset.range (a m), S ((G a m (y + 2^s*z) + l : ℕ) : ℤ) :=
    Finset.sum_le_sum fun z _ => h z
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 := win_hi ha m zero_le_one (s+j) (fun _ => 1) (fun _ => le_rfl)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
  push_cast at h3
  rw [Nat.cast_pow, Nat.cast_ofNat] at h2
  have hpos : (0:ℝ) < a (m+(s+j)) := by exact_mod_cast ha.one_le _
  rw [le_div_iff₀ hpos]
  have h4 : (c - c / a m) = c * (a m - 1) / a m := by field_simp
  have h6 : (1:ℝ) ≤ a m := by exact_mod_cast ha.one_le m
  have h5 : (c - c / a m) * a (m+(s+j)) ≤ (c - c / a m) * (2^(s+j) * (a m + 1)) := by
    apply mul_le_mul_of_nonneg_left (by linarith)
    rw [h4]; exact div_nonneg (mul_nonneg hc (by linarith)) ham.le
  have h7 : (c - c / a m) * (2^(s+j) * (a m + 1)) = 2^(s+j) * (a m * c - c / a m) := by field_simp; ring
  have h8 : 0 ≤ c / a m := by positivity
  have h9 : (2:ℝ)^(s+j) * (a m * c - c / a m) ≤ 2^(s+j) * (a m * c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [pow_add] at h9 h7 h5
  simp only [cst]
  nlinarith

omit ha hN hAN in
theorem bad_count (κ z : ℕ) : ∑ y ∈ Finset.range (2^(κ+κ)), ind (2^κ ∣ (y + 2^(κ+κ)*z)/2^κ + 1) ≤ 2^κ := by
  rw [nest κ (fun y => ind (2^κ ∣ (y + 2^(κ+κ)*z)/2^κ + 1)) κ]
  have hp : 0 < 2^κ := by positivity
  have h1 : ∀ y1 ∈ Finset.range (2^κ), ∑ y ∈ Finset.range (2^κ), ind (2^κ ∣ (y + 2^κ*y1 + 2^(κ+κ)*z)/2^κ + 1)
      ≤ if y1 = 2^κ - 1 then (2:ℝ)^κ else 0 := by
    intro y1 hy1
    have hy1 := Finset.mem_range.1 hy1
    have h2 : ∀ y ∈ Finset.range (2^κ), ind (2^κ ∣ (y + 2^κ*y1 + 2^(κ+κ)*z)/2^κ + 1) = if y1 = 2^κ-1 then 1 else 0 := by
      intro y hy
      have hy := Finset.mem_range.1 hy
      have e : y + 2^κ*y1 + 2^(κ+κ)*z = y + 2^κ*(y1 + 2^κ*z) := by rw [pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hy, zero_add]
      unfold ind
      congr 1
      rw [show y1 + 2^κ*z + 1 = (y1+1) + 2^κ*z by ring, ← Nat.dvd_add_iff_left (Dvd.intro _ rfl)]
      apply propext
      constructor
      · intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      · intro he; rw [he, Nat.sub_add_cancel hp]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range]
    split_ifs <;> simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_ite_eq' (Finset.range (2^κ)) (2^κ-1)]
  split_ifs
  · exact le_rfl
  · positivity

theorem ex_bound {Δ : ℤ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hΔ : ∀ x, |Δ x| ≤ D) (n0 m κ : ℕ) (E : ℕ → Prop)
    (h : ∀ p, E p → ¬ 2^κ ∣ p/2^κ + 1 → ∃ X : Finset ℕ, X.card ≤ n0 ∧ ∀ l < a m, l ∉ X → Δ ((G a m p + l : ℕ) : ℤ) = 0) :
    ‖em A (cst (om a m (fun p => ind (E p)) * Δ))‖^2 ≤ D^2 * ((n0+1) / a m + 1/2^κ) := by
  have ham : (0:ℝ) < a m := by exact_mod_cast ha.one_le m
  have h1 : ∀ x, |(om a m (fun p => ind (E p)) * Δ) x| ≤ D := fun x => by
    rw [Pi.mul_apply, abs_mul]
    calc _ ≤ 1 * D := mul_le_mul (om_abs zero_le_one (fun p => ind_abs _) x) (hΔ x) (abs_nonneg _) zero_le_one
      _ = D := one_mul _
  rw [em_norm_sq A (cbd hD h1)]
  set S : ℤ → ℝ := fun x => (om a m (fun p => ind (E p)) * Δ) x * (om a m (fun p => ind (E p)) * Δ) x with hS
  have hSB : ∀ x, S x ≤ D^2 := fun x => by
    rw [hS]; simp only; rw [← abs_mul_abs_self, sq]; exact mul_le_mul (h1 x) (h1 x) (abs_nonneg _) hD
  have hS0 : ∀ x, 0 ≤ S x := fun x => mul_self_nonneg _
  have key := ns_bound ha hN hAN hS0 hSB (c := D^2 * (n0 / a m + 1/2^κ)) (by positivity) m (κ+κ) (fun z => by
    have hy : ∀ y ∈ Finset.range (2^(κ+κ)), ∑ l ∈ Finset.range (a m), S ((G a m (y + 2^(κ+κ)*z) + l : ℕ) : ℤ)
        ≤ n0 * D^2 + ind (2^κ ∣ (y + 2^(κ+κ)*z)/2^κ + 1) * (a m * D^2) := by
      intro y _
      set p := y + 2^(κ+κ)*z
      by_cases hb : 2^κ ∣ p/2^κ + 1
      · have : ind (2^κ ∣ p/2^κ + 1) = 1 := if_pos hb
        rw [this]
        calc _ ≤ ∑ l ∈ Finset.range (a m), D^2 := Finset.sum_le_sum fun l _ => hSB _
          _ = a m * D^2 := by simp
          _ ≤ _ := by have : (0:ℝ) ≤ n0 * D^2 := by positivity
                      linarith
      · have : ind (2^κ ∣ p/2^κ + 1) = 0 := if_neg hb
        rw [this, zero_mul, add_zero]
        by_cases hE : E p
        · obtain ⟨X, hX, hX'⟩ := h p hE hb
          have : ∀ l ∈ Finset.range (a m), S ((G a m p + l : ℕ) : ℤ) ≤ if l ∈ X then D^2 else 0 := by
            intro l hl
            split_ifs with hlX
            · exact hSB _
            · have := hX' l (Finset.mem_range.1 hl) hlX
              simp only [hS, Pi.mul_apply]; rw [this]; simp
          refine (Finset.sum_le_sum this).trans ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.filter (fun l => l ∈ X) (Finset.range (a m))).card ≤ X.card :=
            Finset.card_le_card fun l hl => (Finset.mem_filter.1 hl).2
          exact_mod_cast this.trans hX
        · have : ∀ l ∈ Finset.range (a m), S ((G a m p + l : ℕ) : ℤ) = 0 := by
            intro l hl
            simp only [hS, Pi.mul_apply]
            rw [om_at ha _ p (Finset.mem_range.1 hl)]
            simp [ind, hE]
          rw [Finset.sum_eq_zero this]; positivity
    refine (Finset.sum_le_sum hy).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    have hbc := bad_count κ z
    have h5 : (2:ℝ)^(κ+κ) * a m * (D^2 * (n0 / a m + 1/2^κ)) = 2^(κ+κ) * (n0 * D^2) + 2^κ * (a m * D^2) := by
      rw [pow_add]; field_simp
    rw [h5]; push_cast
    have := mul_le_mul_of_nonneg_right hbc (show 0 ≤ (a m:ℝ) * D^2 by positivity)
    linarith)
  calc _ ≤ _ := key
    _ = _ := by field_simp; ring

omit ha hN hAN in
theorem bits_sum (k j : ℕ) (g : ℕ → ℝ) (u : ℕ → ℝ) :
    ∑ y ∈ Finset.range (2^(k+(3+j))), g ((y/2^k)%8) * u (y/2^(k+3))
      = 2^k * ((∑ c ∈ Finset.range 8, g c) * ∑ z ∈ Finset.range (2^j), u z) := by
  rw [nest k (fun y => g ((y/2^k)%8) * u (y/2^(k+3))) (3+j)]
  have h1 : ∀ z ∈ Finset.range (2^(3+j)), ∑ y ∈ Finset.range (2^k), g (((y+2^k*z)/2^k)%8) * u ((y+2^k*z)/2^(k+3))
      = 2^k * (g (z%8) * u (z/8)) := by
    intro z _
    have : ∀ y ∈ Finset.range (2^k), g (((y+2^k*z)/2^k)%8) * u ((y+2^k*z)/2^(k+3)) = g (z%8) * u (z/8) := by
      intro y hy
      have hz : (y+2^k*z)/2^k = z := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Finset.mem_range.1 hy), zero_add]
      rw [pow_add 2 k 3, ← Nat.div_div_eq_div_mul, hz]; norm_num
    rw [Finset.sum_congr rfl this]; simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, nest 3 (fun z => g (z%8) * u (z/8)) j, Finset.sum_mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr (by norm_num)
  intro c hc
  apply Finset.sum_congr rfl
  intro z _
  have hc := Finset.mem_range.1 hc
  have h2 : (c + 2^3*z)%8 = c := by omega
  have h3 : (c + 2^3*z)/8 = z := by omega
  rw [h2, h3]

theorem eighth {f : ℤ → ℝ} (hf : STG a f) : ∃ (m1 : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ m ≥ m1, ∀ k ρ, ρ < 8 →
    ‖em A (cst f)‖^2 ≤ 8 * ‖em A (cst (om a m (fun p => ind ((p/2^k)%8 = ρ)) * f))‖^2 + c / a m := by
  have hfb := hf.bd
  obtain ⟨C, m0, w, h0, h1, h2⟩ := hf
  refine ⟨m0, C^2 * (4*w+2), by positivity, fun m hm k ρ hρ => ?_⟩
  have ham : (0:ℝ) < a m := by exact_mod_cast ha.one_le m
  set e := om a m (fun p => ind ((p/2^k)%8 = ρ))
  have hef : ∀ x, |(e * f) x| ≤ C := fun x => by
    rw [Pi.mul_apply, abs_mul]
    calc _ ≤ 1 * C := mul_le_mul (om_abs zero_le_one (fun p => ind_abs _) x) (h1 x) (abs_nonneg _) zero_le_one
      _ = C := one_mul _
  rw [em_norm_sq A hfb, em_norm_sq A (cbd h0 hef)]
  have hsq : ∀ v : ℝ, |v| ≤ C → v * v ≤ C^2 := fun v hv => by
    rw [← abs_mul_abs_self, sq]; exact mul_le_mul hv hv (abs_nonneg _) h0
  set σ := ∑ l ∈ Finset.range (a m), f (l:ℤ) * f (l:ℤ) with hσ
  have hσC : σ ≤ a m * C^2 := by
    calc σ ≤ ∑ l ∈ Finset.range (a m), C^2 := Finset.sum_le_sum fun l _ => hsq _ (h1 _)
      _ = _ := by simp
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun l _ => mul_self_nonneg _
  have hdiff : ∀ p, |∑ l ∈ Finset.range (a m), f ((G a m p + l : ℕ):ℤ) * f ((G a m p + l : ℕ):ℤ) - σ| ≤ 2*w*C^2 := by
    intro p
    rw [hσ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∀ l ∈ Finset.range (a m), |f ((G a m p + l : ℕ):ℤ) * f ((G a m p + l : ℕ):ℤ) - f (l:ℤ) * f (l:ℤ)|
        ≤ if l ∈ Finset.range w ∪ Finset.Ico (a m - w) (a m) then C^2 else 0 := by
      intro l hl
      have hl := Finset.mem_range.1 hl
      split_ifs with hX
      · have h5 := hsq _ (h1 ((G a m p + l : ℕ):ℤ)); have h6 := hsq _ (h1 (l:ℤ))
        have h7 := mul_self_nonneg (f ((G a m p + l : ℕ):ℤ)); have h8 := mul_self_nonneg (f (l:ℤ))
        rw [abs_le]; constructor <;> linarith
      · rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, not_or] at hX
        rw [h2 m hm p l (by omega) (by omega)]; simp
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h4 : (Finset.filter (fun l => l ∈ Finset.range w ∪ Finset.Ico (a m - w) (a m)) (Finset.range (a m))).card ≤ 2*w := by
      refine (Finset.card_le_card fun l hl => (Finset.mem_filter.1 hl).2).trans ?_
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_range, Nat.card_Ico]; omega
    exact_mod_cast h4
  have hup := ns_bound ha hN hAN (S := fun x => f x * f x) (B := C^2) (c := (σ + 2*w*C^2)/a m) (fun x => mul_self_nonneg _)
    (fun x => hsq _ (h1 x)) (by positivity) m 0 (fun z => by
      have := (abs_le.1 (hdiff z)).2
      have e1 : (2:ℝ)^0 * a m * ((σ + 2*w*C^2)/a m) = σ + 2*w*C^2 := by field_simp
      rw [e1]; simp only [pow_zero, Finset.sum_range_one, zero_add, one_mul]; linarith)
  have hge : 0 ≤ L A (cst (e*f) * cst (e*f)) := L_nonneg A (Bd.mul (cbd h0 hef) (cbd h0 hef)) fun _ x => mul_self_nonneg _
  have hup' : L A (cst f * cst f) ≤ (σ + 2*w*C^2)/a m + C^2/a m := hup
  have hσ1 : σ / a m ≤ C^2 := by rw [div_le_iff₀ ham]; linarith
  rcases lt_or_ge (σ - 2*w*C^2) 0 with hneg | hpos
  · have : (σ + 2*w*C^2)/a m + C^2/a m ≤ C^2*(4*w+2)/a m := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ ham.le
      nlinarith [sq_nonneg C]
    linarith
  · have hlo := ns_lower ha hN hAN (S := fun x => (e*f) x * (e*f) x) (B := C^2) (c := (σ - 2*w*C^2)/(8*a m)) (fun x => mul_self_nonneg _)
      (fun x => hsq _ (hef x)) (by positivity) m (k+3) (fun z => by
        have hy : ∀ y ∈ Finset.range (2^(k+3)), ind ((y/2^k)%8 = ρ) * (σ - 2*w*C^2)
            ≤ ∑ l ∈ Finset.range (a m), (e*f) ((G a m (y + 2^(k+3)*z) + l : ℕ):ℤ) * (e*f) ((G a m (y + 2^(k+3)*z) + l : ℕ):ℤ) := by
          intro y _
          have hyz : ((y + 2^(k+3)*z)/2^k)%8 = (y/2^k)%8 := by
            rw [show y + 2^(k+3)*z = y + 2^k*(8*z) by rw [pow_add]; ring, Nat.add_mul_div_left _ _ (by positivity)]
            omega
          have hterm : ∀ l ∈ Finset.range (a m), (e*f) ((G a m (y + 2^(k+3)*z) + l : ℕ):ℤ) * (e*f) ((G a m (y + 2^(k+3)*z) + l : ℕ):ℤ)
              = ind ((y/2^k)%8 = ρ) * (f ((G a m (y + 2^(k+3)*z) + l : ℕ):ℤ) * f ((G a m (y + 2^(k+3)*z) + l : ℕ):ℤ)) := by
            intro l hl
            have he : e ((G a m (y + 2^(k+3)*z) + l : ℕ):ℤ) = ind ((y/2^k)%8 = ρ) := by
              show om a m _ _ = _
              rw [om_at ha _ _ (Finset.mem_range.1 hl), hyz]
            rw [Pi.mul_apply, he]
            unfold ind; split_ifs <;> ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left
          · have := (abs_le.1 (hdiff (y + 2^(k+3)*z))).1; linarith
          · unfold ind; split_ifs <;> norm_num
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hy)
        have hb := bits_sum k 0 (fun c => ind (c = ρ)) (fun _ => 1)
        simp only [mul_one, add_zero, pow_zero, Finset.sum_range_one] at hb
        rw [← Finset.sum_mul, hb]
        have : ∑ c ∈ Finset.range 8, ind (c = ρ) = 1 := by
          exact ind_sum hρ
        rw [this, pow_add]; field_simp; ring)
    have hlo' : (σ - 2*w*C^2)/(8*a m) - (σ - 2*w*C^2)/(8*a m)/a m ≤ L A (cst (e*f) * cst (e*f)) := hlo
    have e1 : 8 * ((σ - 2*w*C^2)/(8*a m) - (σ - 2*w*C^2)/(8*a m)/a m) = (σ - 2*w*C^2)/a m - (σ - 2*w*C^2)/a m/a m := by field_simp
    have h9 : (σ - 2*w*C^2)/a m/a m ≤ C^2/a m := by
      apply div_le_div_of_nonneg_right _ ham.le
      refine le_trans (div_le_div_of_nonneg_right ?_ ham.le) hσ1
      nlinarith [sq_nonneg C, mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (sq_nonneg C)]
    have e2 : (σ + 2*w*C^2)/a m + C^2/a m = (σ - 2*w*C^2)/a m - C^2/a m + C^2*(4*w+2)/a m := by field_simp; ring
    linarith
end

/-! common marks -/
structure Cfg (α : ℝ) (t m κ q k : ℕ) : Prop where
  hk : k + 3 ≤ κ
  hq : q + 2 ≤ 2^κ
  hodd : fl α (m+k+2) = 2 * fl α (m+k+1) + 1
  hb : ∃ c, (c = 1 ∨ c = 2 ∨ c = 5 ∨ c = 6) ∧ q/2^k%8 = c ∧ (q+1)/2^k%8 = c
  ht1 : (2:ℝ)^m * α * q ≤ t + 1
  ht2 : (t:ℝ) ≤ 2^m * α * (q+1)

def rho (c : ℕ) : ℕ := if c = 1 then 1 else if c = 2 then 0 else if c = 5 then 5 else 4

def EE (α : ℝ) (m q k : ℕ) : ℤ → ℝ := om (fl α) m (fun p => ind ((p/2^k)%8 = rho (q/2^k%8)))

theorem EE_abs (α : ℝ) (m q k : ℕ) (x : ℤ) : |EE α m q k x| ≤ 1 := om_abs zero_le_one (fun p => ind_abs _) x

theorem key_pos {α : ℝ} (hα : 1 ≤ α) {t m κ q k : ℕ} (hc : Cfg α t m κ q k) {p : ℕ} (hg : ¬ 2^κ ∣ p/2^κ + 1) :
    G (fl α) m (p+q) ≤ G (fl α) m p + t + 2*κ + 2 ∧
    G (fl α) m p + t ≤ G (fl α) m (p+q+1) + κ + 2 ∧
    G (fl α) m (p+q+1) ≤ G (fl α) m (p+q) + fl α m + 3*κ + 4 := by
  have ha := fl_Fl hα
  have h0 : 0 ≤ α := by linarith
  have hp0 : p % 2^κ < 2^κ := Nat.mod_lt _ (by positivity)
  have hdif : ∀ j ≤ 1, ∃ δ ≤ κ, G (fl α) m (p+q+j) = G (fl α) m (p%2^κ + (q+j)) + G (fl α) (m+κ) (p/2^κ) + δ := by
    intro j hj
    have hq := hc.hq
    have hpd := Nat.mod_add_div p (2^κ)
    rcases Nat.lt_or_ge (p%2^κ + (q+j)) (2^κ) with h1 | h1
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have : p + q + j = (p%2^κ + (q+j)) + 2^κ * (p/2^κ) := by omega
      rw [this, G_add _ _ _ _ _ h1]; rfl
    · obtain ⟨Y, hY⟩ : ∃ Y, p%2^κ + (q+j) = Y + 2^κ := ⟨p%2^κ + (q+j) - 2^κ, by omega⟩
      have hY1 : Y < 2^κ := by omega
      have e : p + q + j = Y + 2^κ * (p/2^κ + 1) := by rw [mul_add, mul_one]; omega
      have h2 := G_succ_lo ha (p/2^κ) (m+κ)
      have h3 := G_succ_hi ha κ (p/2^κ) (m+κ) hg
      have h4 := G_add (fl α) κ m Y 1 hY1
      rw [mul_one, G_one] at h4
      refine ⟨G (fl α) (m+κ) (p/2^κ+1) - (G (fl α) (m+κ) (p/2^κ) + fl α (m+κ)), by omega, ?_⟩
      rw [e, G_add _ _ _ _ _ hY1, hY, h4]; omega
  have hs := G_split (fl α) m κ p
  obtain ⟨δ0, hδ0, e0⟩ := hdif 0 (by norm_num)
  obtain ⟨δ1, hδ1, e1⟩ := hdif 1 le_rfl
  have hq := hc.hq
  have hk1 : (2:ℕ)^(κ+1) = 2^κ + 2^κ := by rw [pow_succ]; ring
  obtain ⟨r1, r2⟩ := G_real h0 κ m _ hp0
  obtain ⟨r3, r4⟩ := G_real h0 (κ+1) m (p%2^κ + (q+0)) (by omega)
  obtain ⟨r5, r6⟩ := G_real h0 (κ+1) m (p%2^κ + (q+1)) (by omega)
  have ht1 := hc.ht1
  have ht2 := hc.ht2
  have hfl := lt_fl α m
  have hs' : (G (fl α) m p : ℝ) = G (fl α) m (p%2^κ) + G (fl α) (m+κ) (p/2^κ) := by exact_mod_cast hs
  have e0' : (G (fl α) m (p+q) : ℝ) = G (fl α) m (p%2^κ + (q+0)) + G (fl α) (m+κ) (p/2^κ) + δ0 := by exact_mod_cast e0
  have e1' : (G (fl α) m (p+q+1) : ℝ) = G (fl α) m (p%2^κ + (q+1)) + G (fl α) (m+κ) (p/2^κ) + δ1 := by exact_mod_cast e1
  have hδ0' : (δ0:ℝ) ≤ κ := by exact_mod_cast hδ0
  have hδ1' : (δ1:ℝ) ≤ κ := by exact_mod_cast hδ1
  have hδ0'' : (0:ℝ) ≤ δ0 := Nat.cast_nonneg _
  have hδ1'' : (0:ℝ) ≤ δ1 := Nat.cast_nonneg _
  push_cast at r3 r4 r5 r6
  refine ⟨?_, ?_, ?_⟩
  · have : (G (fl α) m (p+q) : ℝ) ≤ G (fl α) m p + t + 2*κ + 2 := by rw [e0', hs']; nlinarith
    exact_mod_cast this
  · have : (G (fl α) m p : ℝ) + t ≤ G (fl α) m (p+q+1) + κ + 2 := by rw [e1', hs']; nlinarith
    exact_mod_cast this
  · have : (G (fl α) m (p+q+1) : ℝ) ≤ G (fl α) m (p+q) + fl α m + 3*κ + 4 := by rw [e0', e1']; nlinarith
    exact_mod_cast this

theorem key_flip {α : ℝ} {t m κ q k : ℕ} (hc : Cfg α t m κ q k) {p : ℕ} (hp : (p/2^k)%8 = rho (q/2^k%8)) :
    G (fl α) m (p + 2^(k+1)) = G (fl α) m p + fl α (m+k+1) ∧
    ∀ j ≤ 1, G (fl α) m (p + q + j + 2^(k+1)) = G (fl α) m (p+q+j) + fl α (m+k+1) + 1 := by
  obtain ⟨c, hc1, hc2, hc3⟩ := hc.hb
  have hd : ∀ y, y/2^(k+1) = y/2^k/2 := fun y => by rw [pow_succ, Nat.div_div_eq_div_mul]
  constructor
  · apply G_flip_even
    rw [hd]
    rw [hc2] at hp
    rcases hc1 with rfl | rfl | rfl | rfl <;> simp [rho] at hp <;> omega
  · intro j hj
    have h1 : ((p+q+j)/2^(k+1))%4 = 1 := by
      rw [hd]
      have hqj : (q+j)/2^k%8 = c := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
        · exact hc2
        · exact hc3
      have h2 : (p+q+j)/2^k = p/2^k + (q+j)/2^k ∨ (p+q+j)/2^k = p/2^k + (q+j)/2^k + 1 := by
        rw [add_assoc, Nat.add_div (by positivity)]
        split_ifs <;> simp
      rw [hc2] at hp
      rcases hc1 with rfl | rfl | rfl | rfl <;> simp [rho] at hp <;> omega
    have h3 := G_flip_carry (fl α) m (k+1) (p+q+j) h1
    have h4 := hc.hodd
    have e1 : m + (k+1) = m+k+1 := by ring
    have e2 : m + (k+1) + 1 = m+k+2 := by ring
    rw [e2, e1] at h3
    omega

def sm (α : ℝ) (m κ : ℕ) : ℝ := (κ+1) / fl α m + 1/2^κ

section
variable {A : ℕ → ℕ} {α : ℝ} (hα : 1 ≤ α) {Nf : ℕ → ℕ} (hN : Tendsto Nf atTop atTop) (hAN : ∀ r, A r = fl α (Nf r))
include hα hN hAN

theorem K1N {h : ℤ → ℝ} (hh : STG (fl α) h) : ∃ m1 : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ t m κ q k, Cfg α t m κ q k → m1 ≤ m →
    ‖em A (cst (EE α m q k * fun x => h (x + ((t:ℤ) + fl α (m+k+1))) - h (x + ((t:ℤ) - 1))))‖^2 ≤ c * sm α m κ := by
  have ha := fl_Fl hα
  obtain ⟨C, m0, w, h0, h1, h2⟩ := hh
  refine ⟨m0, (2*C)^2 * (4*w+10), by positivity, fun t m κ q k hc hm => ?_⟩
  have ham : (0:ℝ) < fl α m := by exact_mod_cast ha.one_le m
  have key := ex_bound ha hN hAN (Δ := fun x => h (x + ((t:ℤ) + fl α (m+k+1))) - h (x + ((t:ℤ) - 1))) (D := 2*C) (by positivity)
    (fun x => (abs_sub _ _).trans (by have := h1 (x + ((t:ℤ) + fl α (m+k+1))); have := h1 (x + ((t:ℤ) - 1)); linarith))
    (4*w+6*κ+9) m κ (fun p => (p/2^k)%8 = rho (q/2^k%8)) (fun p hp hg => by
      obtain ⟨H1, H2, H3⟩ := key_pos hα hc hg
      have H4 := G_succ_lo ha (p+q) m
      obtain ⟨-, F2⟩ := key_flip hc hp
      have F20 := F2 0 (by norm_num)
      have F21 := F2 1 le_rfl
      simp only [add_zero] at F20
      set gp := G (fl α) m p
      set g0 := G (fl α) m (p+q) with hg0
      set g1 := G (fl α) m (p+q+1) with hg1
      set am := fl α m
      set a' := fl α (m+k+1)
      refine ⟨Finset.range (w+2*κ+3) ∪ (Finset.Ico (g0+am+1-(w+gp+t)) (g0+am+1-(w+gp+t) + (2*w+3*κ+4)) ∪ Finset.Ico (am-(w+κ+2)) am), ?_, ?_⟩
      · refine (Finset.card_union_le _ _).trans ?_
        have := Finset.card_union_le (Finset.Ico (g0+am+1-(w+gp+t)) (g0+am+1-(w+gp+t) + (2*w+3*κ+4))) (Finset.Ico (am-(w+κ+2)) am)
        rw [Nat.card_Ico, Nat.card_Ico] at this
        rw [Finset.card_range]; omega
      · intro l hl hX
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_Ico] at hX
        push_neg at hX
        obtain ⟨X1, X2, X3⟩ := hX
        show h _ - h _ = 0
        rcases Nat.lt_or_ge (gp + l + t - 1 + w) (g0 + am) with hy | hy
        · obtain ⟨μ, hμ⟩ : ∃ μ, gp + l + t = g0 + μ + 1 := ⟨gp + l + t - g0 - 1, by omega⟩
          have e1 : (((gp + l : ℕ) : ℤ) + ((t:ℤ) - 1)) = ((G (fl α) m (p+q) + μ : ℕ) : ℤ) := by
            rw [← hg0]; push_cast; omega
          have e2 : (((gp + l : ℕ) : ℤ) + ((t:ℤ) + a')) = ((G (fl α) m (p+q+2^(k+1)) + μ : ℕ) : ℤ) := by
            rw [F20]; push_cast; omega
          rw [e1, e2, h2 m hm _ μ (by omega) (by omega), h2 m hm _ μ (by omega) (by omega), sub_self]
        · obtain ⟨μ, hμ⟩ : ∃ μ, gp + l + t = g1 + μ + 1 := ⟨gp + l + t - g1 - 1, by omega⟩
          have e1 : (((gp + l : ℕ) : ℤ) + ((t:ℤ) - 1)) = ((G (fl α) m (p+q+1) + μ : ℕ) : ℤ) := by
            rw [← hg1]; push_cast; omega
          have e2 : (((gp + l : ℕ) : ℤ) + ((t:ℤ) + a')) = ((G (fl α) m (p+q+1+2^(k+1)) + μ : ℕ) : ℤ) := by
            rw [F21]; push_cast; omega
          rw [e1, e2, h2 m hm _ μ (by omega) (by omega), h2 m hm _ μ (by omega) (by omega), sub_self])
  refine key.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold sm
  rw [mul_add]
  apply add_le_add
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ham.le
    push_cast
    have : (0:ℝ) ≤ w * κ := by positivity
    have : (0:ℝ) ≤ κ := by positivity
    nlinarith
  · have : (0:ℝ) ≤ 1/2^κ := by positivity
    have hw : (0:ℝ) ≤ w := by positivity
    nlinarith

theorem K2N {h : ℤ → ℝ} (hh : STG (fl α) h) : ∃ m1 : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ t m κ q k, Cfg α t m κ q k → m1 ≤ m →
    ‖em A (cst (EE α m q k * fun x => h (x + (fl α (m+k+1) : ℤ)) - h x))‖^2 ≤ c * sm α m κ := by
  have ha := fl_Fl hα
  obtain ⟨C, m0, w, h0, h1, h2⟩ := hh
  refine ⟨m0, (2*C)^2 * (2*w+1), by positivity, fun t m κ q k hc hm => ?_⟩
  have ham : (0:ℝ) < fl α m := by exact_mod_cast ha.one_le m
  have key := ex_bound ha hN hAN (Δ := fun x => h (x + (fl α (m+k+1) : ℤ)) - h x) (D := 2*C) (by positivity)
    (fun x => (abs_sub _ _).trans (by have := h1 (x + (fl α (m+k+1) : ℤ)); have := h1 x; linarith))
    (2*w) m κ (fun p => (p/2^k)%8 = rho (q/2^k%8)) (fun p hp hg => by
      obtain ⟨F1, -⟩ := key_flip hc hp
      refine ⟨Finset.range w ∪ Finset.Ico (fl α m - w) (fl α m), ?_, ?_⟩
      · refine (Finset.card_union_le _ _).trans ?_
        rw [Nat.card_Ico, Finset.card_range]; omega
      · intro l hl hX
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hX
        push_neg at hX
        obtain ⟨X1, X2⟩ := hX
        show h _ - h _ = 0
        have e2 : (((G (fl α) m p + l : ℕ) : ℤ) + (fl α (m+k+1) : ℤ)) = ((G (fl α) m (p+2^(k+1)) + l : ℕ) : ℤ) := by
          rw [F1]; push_cast; ring
        rw [e2, h2 m hm _ l (by omega) (by omega), h2 m hm _ l (by omega) (by omega), sub_self])
  refine key.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold sm
  rw [mul_add]
  apply add_le_add
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ham.le
    push_cast
    have : (0:ℝ) ≤ w * κ := by positivity
    have : (0:ℝ) ≤ κ := by positivity
    nlinarith
  · have : (0:ℝ) ≤ 1/2^κ := by positivity
    have hw : (0:ℝ) ≤ w := by positivity
    nlinarith

theorem sm_ge (m κ : ℕ) : 1 / (fl α m : ℝ) ≤ sm α m κ := by
  have ham : (0:ℝ) < fl α m := by exact_mod_cast (fl_Fl hα).one_le m
  unfold sm
  have h1 : 1 / (fl α m : ℝ) ≤ (κ+1) / fl α m := div_le_div_of_nonneg_right (by have : (0:ℝ) ≤ κ := by positivity
                                                                                linarith) ham.le
  have : (0:ℝ) ≤ 1/2^κ := by positivity
  linarith

theorem A_top : Tendsto A atTop atTop := by
  have h1 : Tendsto (fun r => fl α (Nf r)) atTop atTop := by
    refine tendsto_atTop_mono (fun r => ?_) hN
    exact (Nat.lt_two_pow_self).le.trans ((fl_Fl hα).two_pow _)
  exact h1.congr fun r => (hAN r).symm

omit hα hN hAN in
theorem EEmul_le {g : ℤ → ℝ} (hg : Bd (cst g)) (m q k : ℕ) : Bd (cst (EE α m q k * g)) ∧ ‖em A (cst (EE α m q k * g))‖ ≤ ‖em A (cst g)‖ := by
  have hb : Bd (cst (EE α m q k)) := cbd zero_le_one (EE_abs α m q k)
  have : Bd (cst (EE α m q k * g)) := hb.mul hg
  refine ⟨this, em_norm_mono A this hg fun r x => ?_⟩
  show |EE α m q k x * g x| ≤ |g x|
  rw [abs_mul]
  calc _ ≤ 1 * |g x| := mul_le_mul_of_nonneg_right (EE_abs α m q k x) (abs_nonneg _)
    _ = _ := one_mul _

theorem single (hA : Tendsto A atTop atTop) {F : Filter ℕ} [NeBot F] {t m κ q k : ℕ → ℕ}
    (hc : ∀ᶠ R in F, Cfg α (t R) (m R) (κ R) (q R) (k R)) (hm : Tendsto m F atTop)
    (hs : Tendsto (fun R => sm α (m R) (κ R)) F (𝓝 0)) {Φ : H A} (hΦ : Φ ∈ XX A (fl α))
    (hT : Tendsto (fun R => T hA (t R) Φ) F (𝓝 Φ)) : T hA (-1) Φ = Φ := by
  have ha := fl_Fl hα
  by_contra hne
  have hδ : 0 < ‖Φ - T hA (-1) Φ‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  set δ := ‖Φ - T hA (-1) Φ‖
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ 30 * η = δ := ⟨δ/30, by positivity, by ring⟩
  obtain ⟨h, hh, hX⟩ := XX_dense hΦ hη0
  have hhb := hh.bd
  set X := em A (cst h) with hXdef
  obtain ⟨m1, c1, hc1, K1⟩ := K1N hα hN hAN hh
  obtain ⟨m2, c2, hc2, K2⟩ := K2N hα hN hAN hh
  have hfS : STG (fl α) (h - fun x => h (x + (-1))) := hh.sub (hh.shift (-1))
  obtain ⟨m3, c3, hc3, K3⟩ := eighth ha hN hAN hfS
  have hs' : ∀ c : ℝ, 0 ≤ c → ∀ᶠ R in F, c * sm α (m R) (κ R) < η^2 := fun c _ => by
    have := hs.const_mul c; rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨R, hcR, hTR, hm1, hm2, hm3, s1, s2, s3⟩ := (hc.and ((Metric.tendsto_nhds.1 hT η hη0).and
    ((hm.eventually_ge_atTop m1).and ((hm.eventually_ge_atTop m2).and ((hm.eventually_ge_atTop m3).and
    ((hs' c1 hc1).and ((hs' c2 hc2).and (hs' c3 hc3)))))))).exists
  have B1 := K1 _ _ _ _ _ hcR hm1
  have B2 := K2 _ _ _ _ _ hcR hm2
  have hrho : rho (q R / 2^(k R) % 8) < 8 := by unfold rho; split_ifs <;> norm_num
  have B3 := K3 _ hm3 (k R) _ hrho
  have B3' : c3 / fl α (m R) ≤ c3 * sm α (m R) (κ R) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (sm_ge hα hN hAN _ _) hc3
  set a' : ℤ := (fl α (m R + k R + 1) : ℤ)
  set tt : ℤ := (t R : ℤ)
  have hTX : ‖X - T hA tt X‖ ≤ 3*η := by
    have e : X - T hA tt X = -(Φ - X) + (Φ - T hA tt Φ) + T hA tt (Φ - X) := by rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_add_le (-(Φ - X)) (Φ - T hA tt Φ)
    rw [norm_neg] at h1
    rw [LinearIsometry.norm_map]
    rw [dist_eq_norm, norm_sub_rev] at hTR
    linarith
  have sq_le : ∀ v : ℝ, 0 ≤ v → v^2 ≤ η^2 → v ≤ η := fun v hv h => le_of_sq_le_sq h hη0.le
  have N1 := sq_le _ (norm_nonneg _) (B1.trans s1.le)
  have N2 := sq_le _ (norm_nonneg _) (B2.trans s2.le)
  -- pieces
  have b1 : Bd (cst fun x => h (x + (tt + a')) - h (x + (tt - 1))) := (hhb.sh (tt + a')).sub (hhb.sh (tt - 1))
  have b2 : Bd (cst fun x => h (x + a') - h x) := (hhb.sh a').sub hhb
  have b3 : Bd (cst fun x => h (x + a') - h (x + (tt + a'))) := (hhb.sh a').sub (hhb.sh (tt + a'))
  have b4 : Bd (cst fun x => h (x + (tt - 1)) - h (x + (-1))) := (hhb.sh (tt-1)).sub (hhb.sh (-1))
  obtain ⟨p1, _⟩ := EEmul_le (A := A) (α := α) b1 (m R) (q R) (k R)
  obtain ⟨p2, _⟩ := EEmul_le (A := A) (α := α) b2 (m R) (q R) (k R)
  obtain ⟨p3, n3⟩ := EEmul_le (A := A) (α := α) b3 (m R) (q R) (k R)
  obtain ⟨p4, n4⟩ := EEmul_le (A := A) (α := α) b4 (m R) (q R) (k R)
  have n3' : ‖em A (cst fun x => h (x + a') - h (x + (tt + a')))‖ ≤ 3*η := by
    have e : em A (cst fun x => h (x + a') - h (x + (tt + a'))) = T hA a' (X - T hA tt X) := by
      rw [map_sub, T_T, hXdef, T_em hA _ hhb, T_em hA _ hhb, ← em_sub A (hhb.sh _) (hhb.sh _), add_comm a' tt]; rfl
    rw [e, LinearIsometry.norm_map]; exact hTX
  have n4' : ‖em A (cst fun x => h (x + (tt - 1)) - h (x + (-1)))‖ ≤ 3*η := by
    have e : em A (cst fun x => h (x + (tt - 1)) - h (x + (-1))) = -T hA (-1) (X - T hA tt X) := by
      rw [map_sub, T_T, neg_sub, hXdef, T_em hA _ hhb, T_em hA _ hhb, ← em_sub A (hhb.sh _) (hhb.sh _), add_comm (-1) tt]; rfl
    rw [e, norm_neg, LinearIsometry.norm_map]; exact hTX
  have dec : em A (cst (EE α (m R) (q R) (k R) * (h - fun x => h (x + (-1)))))
      = - em A (cst (EE α (m R) (q R) (k R) * fun x => h (x + a') - h x))
        + em A (cst (EE α (m R) (q R) (k R) * fun x => h (x + a') - h (x + (tt + a'))))
        + em A (cst (EE α (m R) (q R) (k R) * fun x => h (x + (tt + a')) - h (x + (tt - 1))))
        + em A (cst (EE α (m R) (q R) (k R) * fun x => h (x + (tt - 1)) - h (x + (-1)))) := by
    have e1 : - em A (cst (EE α (m R) (q R) (k R) * fun x => h (x + a') - h x))
      = em A ((-1:ℝ) • (cst (EE α (m R) (q R) (k R) * fun x => h (x + a') - h x))) := by rw [em_smul A _ p2]; simp
    rw [e1, ← em_add A (p2.smul _) p3, ← em_add A ((p2.smul _).add p3) p1, ← em_add A (((p2.smul _).add p3).add p1) p4]
    congr 1; ext r x
    simp only [cst, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have N : ‖em A (cst (EE α (m R) (q R) (k R) * (h - fun x => h (x + (-1)))))‖ ≤ 8*η := by
    rw [dec]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
    rw [norm_neg]
    linarith [n3.trans n3', n4.trans n4']
  have N5 : ‖em A (cst (h - fun x => h (x + (-1))))‖ ≤ 23*η := by
    apply le_of_sq_le_sq _ (by positivity)
    have : ‖em A (cst (EE α (m R) (q R) (k R) * (h - fun x => h (x + (-1)))))‖^2 ≤ (8*η)^2 := by gcongr
    have B3'' : ‖em A (cst (h - fun x => h (x + (-1))))‖^2 ≤ 8 * ‖em A (cst (EE α (m R) (q R) (k R) * (h - fun x => h (x + (-1)))))‖^2
       + c3 / fl α (m R) := B3
    nlinarith
  have e6 : em A (cst (h - fun x => h (x + (-1)))) = X - T hA (-1) X := by
    rw [hXdef, T_em hA _ hhb, ← em_sub A hhb (hhb.sh _)]; rfl
  rw [e6] at N5
  have e7 : Φ - T hA (-1) Φ = (Φ - X) + (X - T hA (-1) X) - T hA (-1) (Φ - X) := by rw [map_sub]; abel
  have : δ ≤ 25*η := by
    show ‖Φ - T hA (-1) Φ‖ ≤ _
    rw [e7]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (Φ - X) (X - T hA (-1) X)
    rw [LinearIsometry.norm_map]
    linarith
  linarith
end

/-! many marks -/
theorem orth (κ : ℕ) (Ks : Finset ℕ) (hK : ∀ k ∈ Ks, k + 3 ≤ κ) (hsp : ∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → k + 3 ≤ k')
    (g : ℕ → ℕ → ℝ) (hg : ∀ k ∈ Ks, ∑ c ∈ Finset.range 8, g k c = 0) (hb : ∀ k ∈ Ks, ∀ c, |g k c| ≤ 1) :
    ∑ y ∈ Finset.range (2^κ), (∑ k ∈ Ks, g k ((y/2^k)%8))^2 ≤ 2^κ * Ks.card := by
  have hlt : ∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → ∑ y ∈ Finset.range (2^κ), g k ((y/2^k)%8) * g k' ((y/2^k')%8) = 0 := by
    intro k hk k' hk' hkk
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (hsp k hk k' hk' hkk)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hK k hk)
    have e : κ = k + (3 + j) := by omega
    have := bits_sum k j (g k) (fun z => g k' ((z/2^i)%8))
    rw [hg k hk, zero_mul, mul_zero] at this
    rw [e, ← this]
    apply Finset.sum_congr rfl
    intro y _
    rw [hi, pow_add 2 (k+3) i, Nat.div_div_eq_div_mul]
  have h1 : ∀ y, (∑ k ∈ Ks, g k ((y/2^k)%8))^2 = ∑ k ∈ Ks, ∑ k' ∈ Ks, g k ((y/2^k)%8) * g k' ((y/2^k')%8) := fun y => by
    rw [sq, Finset.sum_mul_sum]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ k ∈ Ks, ∑ y ∈ Finset.range (2^κ), ∑ k' ∈ Ks, g k ((y/2^k)%8) * g k' ((y/2^k')%8) ≤ 2^κ := by
    intro k hk
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · calc _ ≤ ∑ y ∈ Finset.range (2^κ), (1:ℝ) := Finset.sum_le_sum fun y _ => by
            rw [← abs_mul_abs_self]
            have := hb k hk ((y/2^k)%8)
            nlinarith [abs_nonneg (g k ((y/2^k)%8))]
        _ = 2^κ := by simp
    · intro k' hk' hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [← hlt k' hk' k hk h]; exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      · exact hlt k hk k' hk' h
    · intro h; exact absurd hk h
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem L_sub (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : L A (F - G) = L A F - L A G := by
  have : F - G = F + (-1:ℝ) • G := by ext r x; simp [sub_eq_add_neg]
  rw [this, L_add A hF (hG.smul _), L_smul A _ hG]; ring

theorem L_sum (A : ℕ → ℕ) {ι : Type} (s : Finset ι) {F : ι → ℕ → ℤ → ℝ} (h : ∀ i ∈ s, Bd (F i)) :
    L A (∑ i ∈ s, F i) = ∑ i ∈ s, L A (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := L_smul A 0 Bd.zero; simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, L_add A (h i (Finset.mem_insert_self _ _))
      (Bd.sum s fun j hj => h j (Finset.mem_insert_of_mem hj)), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem L_cs (A : ℕ → ℕ) {F G : ℕ → ℤ → ℝ} (hF : Bd F) (hG : Bd G) : |L A (F * G)| ≤ ‖em A F‖ * ‖em A G‖ := by
  rw [← em_inner A hF hG]; exact abs_real_inner_le_norm _ _

section
variable {A : ℕ → ℕ} {α : ℝ} (hα : 1 ≤ α) {Nf : ℕ → ℕ} (hN : Tendsto Nf atTop atTop) (hAN : ∀ r, A r = fl α (Nf r))
include hα hN hAN

theorem cnorm {S : ℤ → ℝ} {m κ : ℕ} (Ks : Finset ℕ) (hK : ∀ k ∈ Ks, k + 3 ≤ κ) (hsp : ∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → k + 3 ≤ k')
    (g : ℕ → ℕ → ℝ) (hg : ∀ k ∈ Ks, ∑ c ∈ Finset.range 8, g k c = 0) (hb : ∀ k ∈ Ks, ∀ c, |g k c| ≤ 1)
    (hS : ∀ x, |S x| ≤ Ks.card) (hv : ∀ p l, l < fl α m → S ((G (fl α) m p + l : ℕ) : ℤ) = ∑ k ∈ Ks, g k ((p/2^k)%8)) :
    ‖em A (cst S)‖^2 ≤ Ks.card + (Ks.card:ℝ)^2 / fl α m := by
  have ha := fl_Fl hα
  have hSb : Bd (cst S) := ⟨Ks.card, by positivity, fun _ x => hS x⟩
  rw [em_norm_sq A hSb]
  refine ns_bound ha hN hAN (S := fun x => S x * S x) (B := (Ks.card:ℝ)^2) (fun x => mul_self_nonneg _) (fun x => ?_) (by positivity) m κ (fun z => ?_)
  · rw [← abs_mul_abs_self, sq]; exact mul_le_mul (hS x) (hS x) (abs_nonneg _) (by positivity)
  · have h1 : ∀ y ∈ Finset.range (2^κ), ∑ l ∈ Finset.range (fl α m), S ((G (fl α) m (y + 2^κ*z) + l : ℕ) : ℤ) * S ((G (fl α) m (y + 2^κ*z) + l : ℕ) : ℤ)
        = fl α m * (∑ k ∈ Ks, g k ((y/2^k)%8))^2 := by
      intro y _
      have hp : ∑ k ∈ Ks, g k (((y + 2^κ*z)/2^k)%8) = ∑ k ∈ Ks, g k ((y/2^k)%8) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hK k hk)
        congr 1
        rw [show y + 2^κ*z = y + 2^k*(8*(2^j*z)) by rw [hj, pow_add, pow_add]; ring, Nat.add_mul_div_left _ _ (by positivity)]
        omega
      have : ∀ l ∈ Finset.range (fl α m), S ((G (fl α) m (y + 2^κ*z) + l : ℕ) : ℤ) * S ((G (fl α) m (y + 2^κ*z) + l : ℕ) : ℤ)
          = (∑ k ∈ Ks, g k ((y/2^k)%8))^2 := by
        intro l hl
        rw [hv _ l (Finset.mem_range.1 hl), hp, sq]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (orth κ Ks hK hsp g hg hb) (Nat.cast_nonneg (α := ℝ) (fl α m))
    linarith

theorem multi_fin (hA : Tendsto A atTop atTop) {h h' : ℤ → ℝ} (hh : STG (fl α) h) (hh' : STG (fl α) h') :
    ∃ m1 : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ t m κ q, ∀ Ks : Finset ℕ, 0 < Ks.card → (∀ k ∈ Ks, Cfg α t m κ q k) →
      (∀ k ∈ Ks, ∀ k' ∈ Ks, k < k' → k + 3 ≤ k') → m1 ≤ m →
      |inner ℝ (T hA t (em A (cst h) - T hA (-1) (em A (cst h)))) (em A (cst h'))|
        ≤ c * (Real.sqrt (sm α m κ) + Real.sqrt (1/Ks.card + 1/fl α m)) := by
  have ha := fl_Fl hα
  have hhb := hh.bd
  have hhb' := hh'.bd
  obtain ⟨m1, c1, hc1, K1⟩ := K1N hα hN hAN hh
  obtain ⟨m2, c2, hc2, K2⟩ := K2N hα hN hAN hh'
  obtain ⟨C, _, _, h0, hC, _⟩ := hh
  obtain ⟨C', _, _, h0', hC', _⟩ := hh'
  refine ⟨max m1 m2, 8*(Real.sqrt c1 * C' + C * Real.sqrt c2) + 24*(C*C'), by positivity, fun t m κ q Ks hKs hc hsp hm => ?_⟩
  have ham : (0:ℝ) < fl α m := by exact_mod_cast ha.one_le m
  have hsm : 0 ≤ sm α m κ := le_trans (by positivity) (sm_ge hα hN hAN m κ)
  set n : ℝ := (Ks.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hKs
  set A1 : ℕ → ℤ → ℝ := sh t (cst h) with hA1
  set A2 : ℕ → ℤ → ℝ := sh ((t:ℤ)-1) (cst h) with hA2
  set B : ℕ → ℤ → ℝ := cst h' with hB
  set a' : ℕ → ℤ := fun k => (fl α (m+k+1) : ℤ) with ha'
  set E : ℕ → ℕ → ℤ → ℝ := fun k => cst (EE α m q k) with hE
  set E' : ℕ → ℕ → ℤ → ℝ := fun k => sh (-a' k) (E k) with hE'
  have bA1 : Bd A1 := hhb.sh _
  have bA2 : Bd A2 := hhb.sh _
  have bE : ∀ k, Bd (E k) := fun k => ⟨1, zero_le_one, fun _ x => EE_abs α m q k x⟩
  have bE' : ∀ k, Bd (E' k) := fun k => (bE k).sh _
  have nA1 : ‖em A A1‖ ≤ C := em_norm_le A h0 fun r x => hC _
  have nA2 : ‖em A A2‖ ≤ C := em_norm_le A h0 fun r x => hC _
  -- the inner product
  have hQ : inner ℝ (T hA t (em A (cst h) - T hA (-1) (em A (cst h)))) (em A (cst h')) = L A ((A1 - A2) * B) := by
    rw [map_sub, T_T, T_em hA _ hhb, T_em hA _ hhb, ← sub_eq_add_neg, ← em_sub A bA1 bA2, em_inner A (bA1.sub bA2) hhb']
  rw [hQ]
  set Q := L A ((A1 - A2) * B)
  have hrho : ∀ c, rho c + 2 < 8 := fun c => by unfold rho; split_ifs <;> norm_num
  -- one mark
  have one : ∀ k ∈ Ks, |L A (E k * (A1 - A2) * B) - L A ((E k - E' k) * A1 * B)|
      ≤ Real.sqrt (sm α m κ) * (Real.sqrt c1 * C' + C * Real.sqrt c2) := by
    intro k hk
    have B1 := K1 _ _ _ _ _ (hc k hk) (le_trans (le_max_left _ _) hm)
    have B2 := K2 _ _ _ _ _ (hc k hk) (le_trans (le_max_right _ _) hm)
    have N1 := Real.le_sqrt_of_sq_le B1
    have N2 := Real.le_sqrt_of_sq_le B2
    rw [Real.sqrt_mul hc1] at N1
    rw [Real.sqrt_mul hc2] at N2
    set U1 : ℕ → ℤ → ℝ := cst (EE α m q k * fun x => h (x + ((t:ℤ) + fl α (m+k+1))) - h (x + ((t:ℤ) - 1))) with hU1
    set U2 : ℕ → ℤ → ℝ := cst (EE α m q k * fun x => h' (x + (fl α (m+k+1) : ℤ)) - h' x) with hU2
    have bU1 : Bd U1 := (bE k).mul ((hhb.sh ((t:ℤ) + fl α (m+k+1))).sub (hhb.sh ((t:ℤ)-1)))
    have bU2 : Bd U2 := (bE k).mul ((hhb'.sh (fl α (m+k+1) : ℤ)).sub hhb')
    have e1 : E k * (A1 - A2) * B - (E k - E' k) * A1 * B = E' k * A1 * B - E k * A2 * B := by ring
    have e2 : L A (E' k * A1 * B) = L A (sh (a' k) (E' k * A1 * B)) := (L_sh hA (((bE' k).mul bA1).mul hhb') _).symm
    have e3 : sh (a' k) (E' k * A1 * B) - E k * A2 * B = U1 * sh (a' k) B + A2 * U2 := by
      ext r x
      show (EE α m q k (x + a' k + -a' k) * h (x + a' k + t) * h' (x + a' k)) - EE α m q k x * h (x + ((t:ℤ)-1)) * h' x
        = (EE α m q k x * (h (x + ((t:ℤ) + fl α (m+k+1))) - h (x + ((t:ℤ) - 1)))) * h' (x + a' k)
          + h (x + ((t:ℤ)-1)) * (EE α m q k x * (h' (x + (fl α (m+k+1) : ℤ)) - h' x))
      rw [show x + a' k + -a' k = x by ring, show x + a' k + (t:ℤ) = x + ((t:ℤ) + fl α (m+k+1)) by simp only [ha']; ring]
      simp only [ha']; ring
    have bs : Bd (sh (a' k) (E' k * A1 * B)) := (((bE' k).mul bA1).mul hhb').sh _
    rw [← L_sub A (((bE k).mul (bA1.sub bA2)).mul hhb') ((((bE k).sub (bE' k)).mul bA1).mul hhb'), e1,
      L_sub A (((bE' k).mul bA1).mul hhb') (((bE k).mul bA2).mul hhb'), e2,
      ← L_sub A bs (((bE k).mul bA2).mul hhb'), e3, L_add A (bU1.mul (hhb'.sh _)) (bA2.mul bU2)]
    have i1 := L_cs A bU1 (hhb'.sh (a' k))
    have i2 := L_cs A bA2 bU2
    have nB : ‖em A (sh (a' k) B)‖ ≤ C' := em_norm_le A h0' fun r x => hC' _
    have j1 : ‖em A U1‖ * ‖em A (sh (a' k) B)‖ ≤ (Real.sqrt c1 * Real.sqrt (sm α m κ)) * C' :=
      mul_le_mul N1 nB (norm_nonneg _) (by positivity)
    have j2 : ‖em A A2‖ * ‖em A U2‖ ≤ C * (Real.sqrt c2 * Real.sqrt (sm α m κ)) :=
      mul_le_mul nA2 N2 (norm_nonneg _) h0
    refine (abs_add_le _ _).trans ?_
    linarith
  -- sums
  have s1 : L A ((∑ k ∈ Ks, E k) * (A1 - A2) * B) = ∑ k ∈ Ks, L A (E k * (A1 - A2) * B) := by
    rw [← L_sum A Ks fun k _ => ((bE k).mul (bA1.sub bA2)).mul hhb', Finset.sum_mul, Finset.sum_mul]
  have s2 : L A ((∑ k ∈ Ks, (E k - E' k)) * A1 * B) = ∑ k ∈ Ks, L A ((E k - E' k) * A1 * B) := by
    rw [← L_sum A Ks fun k _ => (((bE k).sub (bE' k)).mul bA1).mul hhb', Finset.sum_mul, Finset.sum_mul]
  have s3 : |L A ((∑ k ∈ Ks, E k) * (A1 - A2) * B) - L A ((∑ k ∈ Ks, (E k - E' k)) * A1 * B)|
      ≤ n * (Real.sqrt (sm α m κ) * (Real.sqrt c1 * C' + C * Real.sqrt c2)) := by
    rw [s1, s2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  -- first weight
  set W1 : ℤ → ℝ := fun x => ∑ k ∈ Ks, (EE α m q k x - 1/8) with hW1
  set W2 : ℤ → ℝ := fun x => ∑ k ∈ Ks, (EE α m q k x - EE α m q k (x + -a' k)) with hW2
  have EE01 : ∀ k x, 0 ≤ EE α m q k x ∧ EE α m q k x ≤ 1 := fun k x => by
    refine ⟨?_, (le_abs_self _).trans (EE_abs α m q k x)⟩
    unfold EE om; split_ifs
    · exact ind_nonneg _
    · exact le_rfl
  have hW1b : ∀ x, |W1 x| ≤ n := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ks, (1:ℝ) := Finset.sum_le_sum fun k _ => by
          obtain ⟨u, v⟩ := EE01 k x; rw [abs_le]; constructor <;> linarith
      _ = n := by simp [hn]
  have hW2b : ∀ x, |W2 x| ≤ n := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ks, (1:ℝ) := Finset.sum_le_sum fun k _ => by
          obtain ⟨u, v⟩ := EE01 k x; obtain ⟨u', v'⟩ := EE01 k (x + -a' k); rw [abs_le]; constructor <;> linarith
      _ = n := by simp [hn]
  have hkκ : ∀ k ∈ Ks, k + 3 ≤ κ := fun k hk => (hc k hk).hk
  have M1 : ‖em A (cst W1)‖^2 ≤ n + n^2 / fl α m := by
    refine cnorm hα hN hAN (κ := κ) Ks hkκ hsp (fun k c => ind (c = rho (q/2^k%8)) - 1/8) (fun k hk => ?_) (fun k hk c => ?_) hW1b (fun p l hl => ?_)
    · have := hrho (q/2^k%8)
      rw [Finset.sum_sub_distrib]
      rw [ind_sum (by omega)]; norm_num
    · unfold ind; split_ifs <;> norm_num [abs_le]
    · apply Finset.sum_congr rfl; intro k _
      unfold EE; rw [om_at ha _ p hl]
  have M2 : ‖em A (cst W2)‖^2 ≤ n + n^2 / fl α m := by
    refine cnorm hα hN hAN (κ := κ) Ks hkκ hsp (fun k c => ind (c = rho (q/2^k%8)) - ind (c = rho (q/2^k%8) + 2)) (fun k hk => ?_) (fun k hk c => ?_) hW2b (fun p l hl => ?_)
    · have := hrho (q/2^k%8)
      rw [Finset.sum_sub_distrib]
      rw [ind_sum (by omega), ind_sum (by omega)]; norm_num
    · unfold ind; split_ifs <;> norm_num
    · apply Finset.sum_congr rfl; intro k hk
      have hr := hrho (q/2^k%8)
      have hdiv : ∀ y, (y + 2^(k+1))/2^k = y/2^k + 2 := fun y => by
        rw [pow_succ, Nat.add_mul_div_left _ _ (by positivity)]
      have h2 : EE α m q k (((G (fl α) m p + l : ℕ) : ℤ) + -a' k) = ind ((p/2^k)%8 = rho (q/2^k%8) + 2) := by
        by_cases hp : (p/2^k)%8 = rho (q/2^k%8) + 2
        · have hle : 2^(k+1) ≤ p := by
            by_contra hlt
            have : p/2^k < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hlt; omega
            have key : ∀ u v : ℕ, u < 2 → u % 8 = v + 2 → False := by intro u v h1 h2; omega
            exact key _ _ this hp
          obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2^(k+1) := ⟨p - 2^(k+1), by omega⟩
          rw [hdiv] at hp
          have hp' : (p'/2^k)%8 = rho (q/2^k%8) := by omega
          have e := (key_flip (hc k hk) hp').1
          have e2 : ((G (fl α) m (p' + 2^(k+1)) + l : ℕ) : ℤ) + -a' k = ((G (fl α) m p' + l : ℕ) : ℤ) := by
            rw [e]; simp only [ha']; push_cast; ring
          rw [e2]; unfold EE; rw [om_at ha _ p' hl, hdiv]
          unfold ind; rw [if_pos hp', if_pos (by omega)]
        · have h3 : ind ((p/2^k)%8 = rho (q/2^k%8) + 2) = 0 := if_neg hp
          rw [h3]
          by_contra hne
          obtain ⟨p', l', hp', hl', e⟩ := om_ind_ne hne
          have e1 := (key_flip (hc k hk) hp').1
          have e2 : G (fl α) m p + l = G (fl α) m (p' + 2^(k+1)) + l' := by
            rw [e1]; simp only [ha'] at e; push_cast at e; omega
          have := (G_sep ha hl hl' e2).1
          subst this; rw [hdiv] at hp; omega
      rw [h2]; unfold EE; rw [om_at ha _ p hl]
  have eS1 : (∑ k ∈ Ks, E k) = cst W1 + (n/8) • (1 : ℕ → ℤ → ℝ) := by
    ext r x
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, cst, hW1, hE, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← hn]; ring
  have eS2 : (∑ k ∈ Ks, (E k - E' k)) = cst W2 := by
    ext r x
    simp only [Finset.sum_apply, Pi.sub_apply, cst, hW2, hE, hE', sh]
  have bW1 : Bd (cst W1) := ⟨n, hn0.le, fun _ x => hW1b x⟩
  have bW2 : Bd (cst W2) := ⟨n, hn0.le, fun _ x => hW2b x⟩
  set θ := Real.sqrt (n + n^2 / fl α m) with hθ
  have M1' : ‖em A (cst W1)‖ ≤ θ := Real.le_sqrt_of_sq_le M1
  have M2' : ‖em A (cst W2)‖ ≤ θ := Real.le_sqrt_of_sq_le M2
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have nD : ‖em A ((A1 - A2) * B)‖ ≤ 2*(C*C') := em_norm_le A (by positivity) fun r x => by
    show |(h (x + t) - h (x + ((t:ℤ)-1))) * h' x| ≤ _
    rw [abs_mul]
    have u : |h (x + t) - h (x + ((t:ℤ)-1))| ≤ 2*C := (abs_sub _ _).trans (by have := hC (x+t); have := hC (x + ((t:ℤ)-1)); linarith)
    calc _ ≤ (2*C)*C' := mul_le_mul u (hC' x) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have nD2 : ‖em A (A1 * B)‖ ≤ C*C' := em_norm_le A (by positivity) fun r x => by
    show |h (x + t) * h' x| ≤ _
    rw [abs_mul]; exact mul_le_mul (hC _) (hC' x) (abs_nonneg _) h0
  have f1 : L A ((∑ k ∈ Ks, E k) * (A1 - A2) * B) = L A (cst W1 * ((A1 - A2) * B)) + n/8 * Q := by
    rw [eS1, ← L_smul A _ ((bA1.sub bA2).mul hhb'), ← L_add A (bW1.mul ((bA1.sub bA2).mul hhb')) (((bA1.sub bA2).mul hhb').smul _)]
    congr 1
    rw [mul_assoc, add_mul, smul_mul_assoc, one_mul]
  rw [f1, eS2, mul_assoc (cst W2)] at s3
  have g1 : |L A (cst W1 * ((A1 - A2) * B))| ≤ θ * (2*(C*C')) :=
    (L_cs A bW1 ((bA1.sub bA2).mul hhb')).trans (mul_le_mul M1' nD (norm_nonneg _) hθ0)
  have g2 : |L A (cst W2 * (A1 * B))| ≤ θ * (C*C') :=
    (L_cs A bW2 (bA1.mul hhb')).trans (mul_le_mul M2' nD2 (norm_nonneg _) hθ0)
  have hθn : θ = n * Real.sqrt (1/n + 1/fl α m) := by
    rw [hθ, show n + n^2 / fl α m = n^2 * (1/n + 1/fl α m) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
  set τ := Real.sqrt (1/n + 1/fl α m)
  set ς := Real.sqrt (sm α m κ)
  have hQn : n/8 * |Q| ≤ n * (ς * (Real.sqrt c1 * C' + C * Real.sqrt c2)) + 3 * (θ * (C*C')) := by
    have : |n/8 * Q| ≤ n * (ς * (Real.sqrt c1 * C' + C * Real.sqrt c2)) + 3 * (θ * (C*C')) := by
      rw [abs_le] at s3 g1 g2 ⊢
      constructor <;> linarith [s3.1, s3.2, g1.1, g1.2, g2.1, g2.2]
    rwa [abs_mul, abs_of_pos (by positivity : (0:ℝ) < n/8)] at this
  rw [hθn] at hQn
  have hfin : |Q| ≤ 8 * (ς * (Real.sqrt c1 * C' + C * Real.sqrt c2)) + 24 * (τ * (C*C')) := by
    have h5 : n/8 * |Q| ≤ n/8 * (8 * (ς * (Real.sqrt c1 * C' + C * Real.sqrt c2)) + 24 * (τ * (C*C'))) := by
      refine hQn.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  refine hfin.trans ?_
  have hς : 0 ≤ ς := Real.sqrt_nonneg _
  have hτ : 0 ≤ τ := Real.sqrt_nonneg _
  have k1 : 0 ≤ Real.sqrt c1 * C' + C * Real.sqrt c2 := by positivity
  have k2 : 0 ≤ C * C' := by positivity
  nlinarith [mul_nonneg hτ k1, mul_nonneg hς k2]
end

theorem pow_small (c : ℝ) : Tendsto (fun u : ℕ => ((u:ℝ) + c) / 2^u) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
  have h2 : Tendsto (fun u : ℕ => c / (2:ℝ)^u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun u => ?_
  rw [pow_one, add_div]

section
variable {A : ℕ → ℕ} {α : ℝ} (hα : 1 ≤ α) {Nf : ℕ → ℕ} (hN : Tendsto Nf atTop atTop) (hAN : ∀ r, A r = fl α (Nf r))
include hα hN hAN

theorem multi (hA : Tendsto A atTop atTop) {F : Filter ℕ} [NeBot F] {t m κ q : ℕ → ℕ} {Ks : ℕ → Finset ℕ}
    (hc : ∀ᶠ R in F, ∀ k ∈ Ks R, Cfg α (t R) (m R) (κ R) (q R) k)
    (hsp : ∀ᶠ R in F, ∀ k ∈ Ks R, ∀ k' ∈ Ks R, k < k' → k + 3 ≤ k')
    (hcard : Tendsto (fun R => (Ks R).card) F atTop) (hm : Tendsto m F atTop)
    (hs : Tendsto (fun R => sm α (m R) (κ R)) F (𝓝 0)) {Φ K : H A} (hΦ : Φ ∈ XX A (fl α)) (hK : K ∈ XX A (fl α)) :
    Tendsto (fun R => inner ℝ (T hA (t R) (Φ - T hA (-1) Φ)) K) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hS : 0 < ‖K‖ + ‖Φ‖ + 1 := by positivity
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 2*η*(‖K‖ + ‖Φ‖ + 1) ≤ ε/2 := by
    refine ⟨min 1 (ε/(4*(‖K‖ + ‖Φ‖ + 1))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 2*(ε/(4*(‖K‖ + ‖Φ‖ + 1)))*(‖K‖ + ‖Φ‖ + 1) := by
          have := min_le_right 1 (ε/(4*(‖K‖ + ‖Φ‖ + 1))); gcongr
      _ = ε/2 := by field_simp; norm_num
  obtain ⟨h, hh, hX⟩ := XX_dense hΦ hη0
  obtain ⟨h', hh', hX'⟩ := XX_dense hK hη0
  obtain ⟨m1, c, hc0, Kf⟩ := multi_fin hα hN hAN hA hh hh'
  set X := em A (cst h)
  set X' := em A (cst h')
  have hτ : Tendsto (fun R => c * (Real.sqrt (sm α (m R) (κ R)) + Real.sqrt (1/(Ks R).card + 1/fl α (m R)))) F (𝓝 0) := by
    have t1 : Tendsto (fun R => Real.sqrt (sm α (m R) (κ R))) F (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hs; rwa [Real.sqrt_zero] at this
    have t2 : Tendsto (fun R => 1/((Ks R).card : ℝ)) F (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hcard)
    have t3 : Tendsto (fun R => 1/(fl α (m R) : ℝ)) F (𝓝 0) :=
      squeeze_zero (fun R => by positivity) (fun R => sm_ge hα hN hAN (m R) (κ R)) hs
    have t4 : Tendsto (fun R => Real.sqrt (1/(Ks R).card + 1/fl α (m R))) F (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto (0+0)).comp (t2.add t3)
      rw [add_zero, Real.sqrt_zero] at this; exact this
    simpa using (t1.add t4).const_mul c
  filter_upwards [hc, hsp, hcard.eventually_ge_atTop 1, hm.eventually_ge_atTop m1, hτ.eventually_lt_const (show 0 < ε/2 by positivity)]
    with R e1 e2 e3 e4 e5
  have key := (Kf (t R) (m R) (κ R) (q R) (Ks R) e3 e1 e2 e4).trans_lt e5
  rw [Real.dist_eq, sub_zero]
  have dec : inner ℝ (T hA (t R) (Φ - T hA (-1) Φ)) K = inner ℝ (T hA (t R) (X - T hA (-1) X)) X'
      + inner ℝ (T hA (t R) ((Φ - X) - T hA (-1) (Φ - X))) K + inner ℝ (T hA (t R) (X - T hA (-1) X)) (K - X') := by
    rw [inner_sub_right]
    have : Φ - T hA (-1) Φ = (X - T hA (-1) X) + ((Φ - X) - T hA (-1) (Φ - X)) := by rw [map_sub]; abel
    conv_lhs => rw [this, map_add, inner_add_left]
    ring
  have n1 : ∀ y : H A, ‖T hA (t R) (y - T hA (-1) y)‖ ≤ 2 * ‖y‖ := fun y => by
    rw [LinearIsometry.norm_map]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometry.norm_map]; linarith
  have i1 := (abs_real_inner_le_norm (T hA (t R) ((Φ - X) - T hA (-1) (Φ - X))) K).trans
    (mul_le_mul_of_nonneg_right (n1 (Φ - X)) (norm_nonneg _))
  have i2 := (abs_real_inner_le_norm (T hA (t R) (X - T hA (-1) X)) (K - X')).trans
    (mul_le_mul_of_nonneg_right (n1 X) (norm_nonneg _))
  have nX : ‖X‖ ≤ ‖Φ‖ + 1 := by
    have : X = Φ - (Φ - X) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have j1 : 2 * ‖Φ - X‖ * ‖K‖ ≤ 2 * η * ‖K‖ := by gcongr
  have j2 : 2 * ‖X‖ * ‖K - X'‖ ≤ 2 * (‖Φ‖ + 1) * η := by gcongr
  rw [dec]
  refine (abs_add_le _ _).trans_lt ?_
  have := abs_add_le (inner ℝ (T hA (t R) (X - T hA (-1) X)) X') (inner ℝ (T hA (t R) ((Φ - X) - T hA (-1) (Φ - X))) K)
  linarith

theorem fin_contra (hA : Tendsto A atTop atTop) {Φ : H A} (h2 : T hA (-2) Φ = Φ) (hodd : ∃ᶠ m in atTop, fl α m % 2 = 1)
    (h0 : inner ℝ (em A (cst (ch (fl α) 0))) Φ = 0) (h1 : inner ℝ (em A (cst fun _ => 1)) Φ ≠ 0) : False := by
  have ha := fl_Fl hα
  set a := fl α with haa
  let x : ℕ → H A := fun m => em A (cst (ch a m))
  have hb : ∀ m, Bd (cst (ch a m)) := fun m => (STG.ch ha m).bd
  -- periodicity
  have h2' : T hA 2 Φ = Φ := by conv_lhs => rw [← h2]
                                rw [T_T]; exact T_zero hA Φ
  have per : ∀ u : ℤ, T hA (2*u) Φ = Φ := by
    intro u
    induction u using Int.induction_on with
    | zero => exact T_zero hA Φ
    | succ i ih => rw [show 2*((i:ℤ)+1) = 2*i + 2 by ring, ← T_T, h2', ih]
    | pred i ih => rw [show 2*(-(i:ℤ)-1) = 2*(-i) + (-2) by ring, ← T_T, h2, ih]
  have perv : ∀ (y : H A) (z z' : ℤ), z % 2 = z' % 2 → inner ℝ (T hA z y) Φ = inner ℝ (T hA z' y) Φ := by
    intro y z z' hz
    rw [T_adj, T_adj]
    obtain ⟨u, hu⟩ : ∃ u, -z = -z' + 2*u := ⟨(z' - z)/2, by omega⟩
    rw [hu, ← T_T, per]
  have hsplit : ∀ m, x m = x (m+1) + T hA (-(a m : ℤ)) (x (m+1)) := by
    intro m
    show em A _ = em A _ + T hA _ (em A _)
    rw [T_em hA _ (hb _), ← em_add A (hb _) ((hb _).sh _)]
    congr 1; ext r y
    show ch a m y = ch a (m+1) y + ch a (m+1) (y + -(a m : ℤ))
    unfold ch
    by_cases e1 : ∃ P : ℕ, y = (G a (m+1) P : ℤ)
    · have e2 : ¬ ∃ P : ℕ, y + -(a m : ℤ) = (G a (m+1) P : ℤ) := by
        rintro ⟨Q, hQ⟩; obtain ⟨P, hP⟩ := e1
        have : G a m (2*P) = G a m (2*Q+1) := by rw [G_even, G_odd]; omega
        have := G_inj ha m this; omega
      have e3 : ∃ P : ℕ, y = (G a m P : ℤ) := by obtain ⟨P, hP⟩ := e1; exact ⟨2*P, by rw [G_even]; exact hP⟩
      rw [if_pos e1, if_neg e2, if_pos e3, add_zero]
    · by_cases e2 : ∃ P : ℕ, y + -(a m : ℤ) = (G a (m+1) P : ℤ)
      · have e3 : ∃ P : ℕ, y = (G a m P : ℤ) := by
          obtain ⟨P, hP⟩ := e2; exact ⟨2*P+1, by rw [G_odd]; push_cast; linarith⟩
        rw [if_neg e1, if_pos e2, if_pos e3, zero_add]
      · have e3 : ¬ ∃ P : ℕ, y = (G a m P : ℤ) := by
          rintro ⟨P, hP⟩
          obtain ⟨Q, rfl | rfl⟩ := Nat.even_or_odd' P
          · exact e1 ⟨Q, by rw [hP, G_even]⟩
          · exact e2 ⟨Q, by rw [hP, G_odd]; push_cast; ring⟩
        rw [if_neg e1, if_neg e2, if_neg e3, add_zero]
  have hzero : ∀ m, a m % 2 = 1 → ∀ z : ℤ, inner ℝ (T hA z (x m)) Φ = 0 := by
    intro m hm
    obtain ⟨c, hc⟩ : ∃ c, ∀ z : ℤ, inner ℝ (T hA z (x m)) Φ = c := by
      refine ⟨inner ℝ (T hA 0 (x (m+1))) Φ + inner ℝ (T hA 1 (x (m+1))) Φ, fun z => ?_⟩
      rw [hsplit m, map_add, T_T, inner_add_left]
      rcases Int.emod_two_eq_zero_or_one z with hz | hz
      · rw [perv _ z 0 (by omega), perv _ (z + -(a m : ℤ)) 1 (by omega)]
      · rw [perv _ z 1 (by omega), perv _ (z + -(a m : ℤ)) 0 (by omega), add_comm]
    have hi : ∀ i ≤ m, ∀ z : ℤ, inner ℝ (T hA z (x (m-i))) Φ = 2^i * c := by
      intro i
      induction i with
      | zero => intro _ z; simpa using hc z
      | succ i ih =>
        intro hi z
        have e : m - (i+1) + 1 = m - i := by omega
        rw [hsplit (m-(i+1)), e, map_add, T_T, inner_add_left, ih (by omega), ih (by omega), pow_succ]; ring
    have := hi m le_rfl 0
    rw [Nat.sub_self, T_zero, h0] at this
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h (by positivity)
      · exact h
    intro z; rw [hc z, hc0]
  -- the constant function
  have hone : ∀ m, a m % 2 = 1 → |inner ℝ (em A (cst fun _ => 1)) Φ| ≤ Real.sqrt (1 / a m) * ‖Φ‖ := by
    intro m hm
    set o : ℤ → ℝ := om a m (fun _ => 1) with ho
    have ho1 : ∀ y, |o y| ≤ 1 := fun y => om_abs zero_le_one (fun _ => by simp) y
    have ho01 : ∀ y, 0 ≤ 1 - o y ∧ 1 - o y ≤ 1 := fun y => by
      have : o y = 0 ∨ o y = 1 := by simp only [ho]; unfold om; split_ifs <;> simp
      rcases this with h | h <;> rw [h] <;> norm_num
    have bo : Bd (cst o) := cbd zero_le_one ho1
    have b1 : Bd (cst fun _ : ℤ => (1:ℝ)) := (STG.one a).bd
    have eo : cst o = ∑ l ∈ Finset.range (a m), sh (-(l:ℤ)) (cst (ch a m)) := by
      ext r y
      rw [Finset.sum_apply, Finset.sum_apply]
      show o y = ∑ l ∈ Finset.range (a m), ch a m (y + -(l:ℤ))
      by_cases hy : ∃ p l : ℕ, l < a m ∧ y = ((G a m p + l : ℕ) : ℤ)
      · obtain ⟨p, l, hl, rfl⟩ := hy
        rw [ho, om_at ha _ p hl, Finset.sum_eq_single l]
        · unfold ch; rw [if_pos ⟨p, by push_cast; ring⟩]
        · intro l' hl' hne
          unfold ch; rw [if_neg]
          rintro ⟨P, hP⟩
          exact hne ((G_sep ha (P := P) (Q := p) (Finset.mem_range.1 hl') hl (by push_cast at hP; omega)).2)
        · intro h; exact absurd (Finset.mem_range.2 hl) h
      · have : o y = 0 := by rw [ho]; unfold om; rw [dif_neg hy]
        rw [this, Finset.sum_eq_zero]
        intro l hl
        unfold ch; rw [if_neg]
        rintro ⟨P, hP⟩
        exact hy ⟨P, l, Finset.mem_range.1 hl, by push_cast; omega⟩
    have e1 : inner ℝ (em A (cst o)) Φ = 0 := by
      rw [eo, em_sum A _ fun l _ => (hb m).sh _, sum_inner]
      apply Finset.sum_eq_zero
      intro l _
      rw [← T_em hA _ (hb m)]; exact hzero m hm _
    have e2 : inner ℝ (em A (cst fun _ => 1)) Φ = inner ℝ (em A (cst (fun y => 1 - o y))) Φ := by
      have : cst (fun y => 1 - o y) = (cst fun _ => 1) - cst o := rfl
      rw [this, em_sub A b1 bo, inner_sub_left, e1, sub_zero]
    rw [e2]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply Real.le_sqrt_of_sq_le
    have b2 : Bd (cst (fun y => 1 - o y)) := cbd zero_le_one fun y => by rw [abs_of_nonneg (ho01 y).1]; exact (ho01 y).2
    rw [em_norm_sq A b2]
    have := ns_bound ha hN hAN (S := fun y => (1 - o y) * (1 - o y)) (B := 1) (c := 0) (fun y => mul_self_nonneg _)
      (fun y => by have := ho01 y; nlinarith) le_rfl m 0 (fun z => by
        rw [mul_zero]
        apply le_of_eq
        apply Finset.sum_eq_zero; intro y _
        apply Finset.sum_eq_zero; intro l hl
        rw [ho, om_at ha _ _ (Finset.mem_range.1 hl)]; ring)
    rw [zero_add] at this; exact this
  have hlim : Tendsto (fun m => Real.sqrt (1 / a m) * ‖Φ‖) atTop (𝓝 0) := by
    have t1 : Tendsto (fun m => 1 / (a m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun m => (Nat.lt_two_pow_self).le.trans (ha.two_pow m)) tendsto_id))
    have := ((Real.continuous_sqrt.tendsto 0).comp t1).mul_const ‖Φ‖
    rwa [Real.sqrt_zero, zero_mul] at this
  obtain ⟨m, hm, hm'⟩ := (hodd.and_eventually (hlim.eventually_lt_const (abs_pos.2 h1))).exists
  exact absurd (hone m hm) (not_le.2 hm')
end

def Pr (α β : ℝ) : Prop := ∃ N, ∀ M ≥ N, ∃ p q, G (fl α) 0 p + G (fl β) 0 q = M

theorem pos_density {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {Nf M : ℕ → ℕ} (hN : Tendsto Nf atTop atTop)
    (h1 : ∀ r, fl α (Nf r) ≤ M r) (h2 : ∀ r, M r < fl α (Nf r + 1)) :
    0 < L (fun r => fl α (Nf r)) (ps (fl β) M Set.univ) := by
  have ha := fl_Fl hα
  have hb := fl_Fl hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (3*α) (one_lt_two (α := ℝ))
  refine lt_of_lt_of_le (show 0 < 1/(2*β) by positivity) (le_L_of _ (ps_Bd _ _ _) ?_)
  have hsmall := (pow_small (s + β)).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hN.eventually hsmall] with r hr
  set N := Nf r
  set aN := fl α N
  have hM1 : aN ≤ M r := h1 r
  have hM2 : M r < fl α (N+1) := h2 r
  have hhi : fl α (N+1) ≤ 2 * aN + 1 := ha.hi N
  have hone : 1 ≤ aN := ha.one_le N
  have h2N : (2:ℝ)^N ≤ aN := by exact_mod_cast ha.two_pow N
  have hpN : (0:ℝ) < 2^N := by positivity
  rw [div_lt_iff₀ hpN] at hr
  have haN : (0:ℝ) < aN := by exact_mod_cast hone
  have hM3 : (M r : ℝ) < 3 * aN := by
    have : M r < 3 * aN := by omega
    exact_mod_cast this
  have hMa : (aN:ℝ) ≤ M r := by exact_mod_cast hM1
  set lo : ℝ := (M r - aN + (N+s:ℕ))/β with hlo
  have hlo0 : 0 ≤ lo := div_nonneg (by have : (0:ℝ) ≤ ((N+s:ℕ):ℝ) := Nat.cast_nonneg _
                                       linarith) hβ0.le
  set I := Finset.Ioc ⌊lo⌋₊ ⌊(M r:ℝ)/β⌋₊ with hI
  have hbd : ∀ P ∈ I, G (fl β) 0 P ≤ M r ∧ M r < G (fl β) 0 P + aN := by
    intro P hP
    obtain ⟨p1, p2⟩ := Finset.mem_Ioc.1 hP
    have q1 : lo < P := Nat.lt_of_floor_lt p1
    have q2 : (P:ℝ) ≤ M r/β := (Nat.le_floor_iff (by positivity)).1 p2
    rw [le_div_iff₀ hβ0] at q2
    rw [hlo, div_lt_iff₀ hβ0] at q1
    have hPK : P < 2^(N+s) := by
      have : (P:ℝ) < 2^(N+s) := by
        have hPn : (0:ℝ) ≤ P := Nat.cast_nonneg _
        have u1 : (P:ℝ) ≤ P*β := le_mul_of_one_le_right hPn hβ
        have u2 := fl_le (by linarith : (0:ℝ) ≤ α) N
        have u3 : 3 * ((2:ℝ)^N*α) < 2^(N+s) := by rw [pow_add]; nlinarith
        have u4 : (aN:ℝ) ≤ 2^N*α := u2
        linarith
      exact_mod_cast this
    obtain ⟨r1, r2⟩ := G_real hβ0.le (N+s) 0 P hPK
    rw [pow_zero, one_mul] at r1 r2
    constructor
    · have : (G (fl β) 0 P : ℝ) ≤ M r := by linarith
      exact_mod_cast this
    · have : (M r : ℝ) < G (fl β) 0 P + aN := by linarith
      exact_mod_cast this
  have hcard : (aN:ℝ)/(2*β) ≤ I.card := by
    rw [hI, Nat.card_Ioc]
    have c1 : (M r:ℝ)/β < ⌊(M r:ℝ)/β⌋₊ + 1 := Nat.lt_floor_add_one _
    have c2 := Nat.floor_le hlo0
    have c3 : (⌊(M r:ℝ)/β⌋₊:ℝ) - ⌊lo⌋₊ ≤ ((⌊(M r:ℝ)/β⌋₊ - ⌊lo⌋₊ : ℕ):ℝ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast (by omega : ⌊(M r:ℝ)/β⌋₊ ≤ ⌊(M r:ℝ)/β⌋₊ - ⌊lo⌋₊ + ⌊lo⌋₊)
    have c4 : (M r:ℝ)/β - lo - 1 ≤ ((⌊(M r:ℝ)/β⌋₊ - ⌊lo⌋₊ : ℕ):ℝ) := by linarith
    refine le_trans ?_ c4
    have c5 : (M r:ℝ)/β - lo - 1 = (aN - (N+s:ℕ) - β)/β := by rw [hlo]; field_simp; ring
    rw [c5, div_le_div_iff₀ (by positivity) hβ0]
    push_cast
    have : (aN:ℝ) ≤ 2 * (aN - (N+s) - β) := by linarith
    nlinarith
  unfold avg
  rw [le_div_iff₀ (by exact_mod_cast hone)]
  have hsum : (I.card : ℝ) ≤ ∑ x ∈ Finset.range aN, ps (fl β) M Set.univ r (x:ℤ) := by
    have himg : I.image (fun P => M r - G (fl β) 0 P) ⊆ Finset.range aN := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
      have := hbd P hP
      rw [Finset.mem_range]; omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ => by unfold ps; split_ifs <;> norm_num)
    have hinj : Set.InjOn (fun P => M r - G (fl β) 0 P) (I : Set ℕ) := by
      intro P hP Q hQ e
      have := hbd P hP; have := hbd Q hQ
      simp only at e
      exact G_inj hb 0 (by omega)
    rw [Finset.sum_image hinj]
    have : ∀ P ∈ I, ps (fl β) M Set.univ r ((M r - G (fl β) 0 P : ℕ) : ℤ) = 1 := by
      intro P hP
      have := (hbd P hP).1
      unfold ps; rw [if_pos ⟨P, Set.mem_univ _, by omega⟩]
    rw [Finset.sum_congr rfl this]; simp
  calc _ = (aN:ℝ)/(2*β) := by ring
    _ ≤ _ := hcard.trans hsum

theorem QQ_inner {A : ℕ → ℕ} (hA : Tendsto A atTop atTop) (e : ℕ → ℤ) (J : ℕ) (x K : H A) :
    inner ℝ (QQ hA e J x) K = ∑ j ∈ Finset.range J, (1/2:ℝ)^(j+1) * inner ℝ x (T hA (ww e j) K) := by
  unfold QQ
  rw [sum_inner]
  apply Finset.sum_congr rfl; intro j _
  rw [inner_smul_left, T_adj, neg_neg]; simp

theorem core {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hodd : ∃ᶠ m in atTop, fl α m % 2 = 1)
    (hseq : ∃ (ν m κ q : ℕ → ℕ) (Ks : ℕ → Finset ℕ), Tendsto ν atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun R => sm α (m R) (κ R)) atTop (𝓝 0) ∧ (∀ R, ∀ k ∈ Ks R, Cfg α (fl β (ν R)) (m R) (κ R) (q R) k) ∧
      ((∃ k : ℕ → ℕ, ∀ R, k R ∈ Ks R ∧ ∀ i < R, fl β (ν R + i + 1) = 2 * fl β (ν R + i)) ∨
       ((∀ R, ∀ k ∈ Ks R, ∀ k' ∈ Ks R, k < k' → k + 3 ≤ k') ∧ Tendsto (fun R => (Ks R).card) atTop atTop))) :
    Pr α β := by
  have ha := fl_Fl hα
  have hb := fl_Fl hβ
  by_contra hn
  unfold Pr at hn
  push_neg at hn
  choose M hM1 hM2 using fun r => hn (fl α r)
  have hNex : ∀ r, ∃ n, r ≤ n ∧ fl α n ≤ M r ∧ M r < fl α (n+1) := by
    intro r
    have hub : ∃ n, M r < fl α n := ⟨M r, lt_of_lt_of_le Nat.lt_two_pow_self (ha.two_pow _)⟩
    have hmono : StrictMono (fl α) := strictMono_nat_of_lt_succ fun i => by
      have := ha.lo i; have := ha.one_le i; omega
    have h1 := Nat.find_spec hub
    have h2 : r < Nat.find hub := hmono.lt_iff_lt.1 (lt_of_le_of_lt (hM1 r) h1)
    refine ⟨Nat.find hub - 1, by omega, ?_, ?_⟩
    · exact not_lt.1 (Nat.find_min hub (by omega))
    · rw [Nat.sub_add_cancel (by omega)]; exact h1
  choose Nf hN1 hN2 hN3 using hNex
  have hN : Tendsto Nf atTop atTop := tendsto_atTop_mono hN1 tendsto_id
  let A : ℕ → ℕ := fun r => fl α (Nf r)
  have hAN : ∀ r, A r = fl α (Nf r) := fun r => rfl
  have hA : Tendsto A atTop atTop := A_top hα hN hAN
  have hpos : 0 < L A (ps (fl β) M Set.univ) := pos_density hα hβ hN hN2 hN3
  set p := p0 A (fl β) M with hp
  haveI : CompleteSpace (XX A (fl α)) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨Φ, hΦ, z, hz, hpz⟩ := (XX A (fl α)).exists_add_mem_mem_orthogonal p
  have hproj : ∀ K ∈ XX A (fl α), inner ℝ p K = inner ℝ Φ K := fun K hK => by
    rw [hpz, inner_add_left, (Submodule.mem_orthogonal' _ z).1 hz K hK, add_zero]
  have c0 : inner ℝ (em A (cst (ch (fl α) 0))) Φ = 0 := by
    have hm : em A (cst (ch (fl α) 0)) ∈ XX A (fl α) := mem_XX (STG.ch ha 0)
    rw [real_inner_comm, ← hproj _ hm, real_inner_comm, hp]
    unfold p0
    rw [em_inner A (STG.ch ha 0).bd (ps_Bd _ _ _)]
    have hbz := (STG.ch ha 0).bd.mul (ps_Bd (fl β) M Set.univ)
    have hz : ∀ r, avg (A r) ((cst (ch (fl α) 0) * ps (fl β) M Set.univ) r) = 0 := by
      intro r
      unfold avg
      rw [Finset.sum_eq_zero, zero_div]
      intro x _
      show ch (fl α) 0 x * ps (fl β) M Set.univ r x = 0
      unfold ch ps
      split_ifs with u1 u2
      · obtain ⟨P, hP⟩ := u1; obtain ⟨Q, _, hQ⟩ := u2
        exact absurd (by omega) (hM2 r P Q)
      all_goals simp
    exact le_antisymm (L_le_of A hbz (Filter.Eventually.of_forall fun r => (hz r).le))
      (le_L_of A hbz (Filter.Eventually.of_forall fun r => (hz r).ge))
  have c1 : inner ℝ (em A (cst fun _ => 1)) Φ ≠ 0 := by
    have hm : em A (cst fun _ => 1) ∈ XX A (fl α) := mem_XX (STG.one _)
    rw [real_inner_comm, ← hproj _ hm, hp]
    unfold p0
    rw [em_inner A (ps_Bd _ _ _) (STG.one (fl α)).bd]
    have : ps (fl β) M Set.univ * cst (fun _ => 1) = ps (fl β) M Set.univ := by
      ext r x; show _ * (1:ℝ) = _; rw [mul_one]
    rw [this]; exact hpos.ne'
  obtain ⟨ν, m, κ, q, Ks, hν, hm, hs, hc, hcase⟩ := hseq
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hsqrt : Tendsto (fun J : ℕ => Real.sqrt ((1/2:ℝ)^J)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
    rwa [Real.sqrt_zero] at this
  have htr : ∀ (w : ℤ) (K : H A), K ∈ XX A (fl α) → inner ℝ (T hA w p) K = inner ℝ (T hA w Φ) K := fun w K hK => by
    rw [T_adj, T_adj, hproj _ (T_XX hA _ hK)]
  refine fin_contra hα hN hAN hA (Φ := Φ) ?_ hodd c0 c1
  rcases hcase with ⟨k, hk⟩ | ⟨hsp, hcard⟩
  · -- rigid
    have hlim : Tendsto (fun R => inner ℝ (T hA (fl β (ν R)) p) Φ) (hyperfilter ℕ : Filter ℕ) (𝓝 (inner ℝ p Φ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have t1 : Tendsto (fun J : ℕ => Real.sqrt ((1/2:ℝ)^J) * (‖p‖ * ‖Φ‖) + (1/2:ℝ)^J * |inner ℝ p Φ|) atTop (𝓝 0) := by
        have := (hsqrt.mul_const (‖p‖ * ‖Φ‖)).add ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const |inner ℝ p Φ|)
        simpa using this
      obtain ⟨J, hJ⟩ := (t1.eventually_lt_const (show 0 < ε/2 by positivity)).exists
      have hw := WY hA hb M (hν.mono_left hle) (fun _ => 0) (fun i => by
        filter_upwards [hle (eventually_gt_atTop i)] with R hR
        rw [(hk R).2 i hR]; push_cast; ring) J Φ (show 0 < ε/2 by positivity)
      filter_upwards [hw] with R hR
      have e1 : inner ℝ (QQ hA (fun _ => 0) J p) Φ = (1 - (1/2:ℝ)^J) * inner ℝ p Φ := by
        rw [QQ_inner]
        have : ∀ j ∈ Finset.range J, (1/2:ℝ)^(j+1) * inner ℝ p (T hA (ww (fun _ => 0) j) Φ) = (1/2:ℝ)^(j+1) * inner ℝ p Φ := fun j _ => by
          have : ww (fun _ => 0) j = 0 := by simp [ww]
          rw [this, T_zero]
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
        congr 1
        clear this hJ hw hR
        induction J with
        | zero => simp
        | succ J ih => rw [Finset.sum_range_succ, ih]; ring
      rw [← hp, e1] at hR
      rw [Real.dist_eq]
      have e2 : inner ℝ (T hA (fl β (ν R)) p) Φ - inner ℝ p Φ = (inner ℝ (T hA (fl β (ν R)) p) Φ - (1 - (1/2:ℝ)^J) * inner ℝ p Φ)
        + -((1/2:ℝ)^J * inner ℝ p Φ) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_neg, abs_mul, abs_of_pos (show (0:ℝ) < (1/2)^J by positivity)]
      linarith
    have hT : Tendsto (fun R => T hA (fl β (ν R)) Φ) (hyperfilter ℕ : Filter ℕ) (𝓝 Φ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 : Tendsto (fun R => ‖T hA (fl β (ν R)) Φ - Φ‖^2) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
        have h4 := (hlim.const_mul 2).const_sub (2 * ‖Φ‖^2)
        rw [hproj Φ hΦ, real_inner_self_eq_norm_sq, sub_self] at h4
        refine h4.congr fun R => ?_
        rw [htr _ _ hΦ, norm_sub_sq_real, LinearIsometry.norm_map]; ring
      have h5 := (Real.continuous_sqrt.tendsto 0).comp h3
      rw [Real.sqrt_zero] at h5
      refine h5.congr fun R => ?_
      simp only [Function.comp]; rw [Real.sqrt_sq (norm_nonneg _)]
    have h1 := single hα hN hAN hA (F := (hyperfilter ℕ : Filter ℕ)) (t := fun R => fl β (ν R)) (k := k)
      (Filter.Eventually.of_forall fun R => hc R _ (hk R).1) (hm.mono_left hle) (hs.mono_left hle) hΦ hT
    rw [show (-2:ℤ) = -1 + -1 by norm_num, ← T_T, h1, h1]
  · -- many marks
    have hex : ∀ i, ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ ∀ᶠ R in (hyperfilter ℕ : Filter ℕ), (fl β (ν R + i + 1) : ℤ) - 2 * fl β (ν R + i) = e := by
      intro i
      by_cases h : ∀ᶠ R in (hyperfilter ℕ : Filter ℕ), (fl β (ν R + i + 1) : ℤ) - 2 * fl β (ν R + i) = 0
      · exact ⟨0, Or.inl rfl, h⟩
      · refine ⟨1, Or.inr rfl, ?_⟩
        rw [← Ultrafilter.eventually_not] at h
        filter_upwards [h] with R hR
        have := hb.lo (ν R + i); have := hb.hi (ν R + i); omega
    choose e he01 he using hex
    set f := Φ - T hA (-1) Φ with hf
    have hfX : f ∈ XX A (fl α) := Submodule.sub_mem _ hΦ (T_XX hA _ hΦ)
    have key : ∀ J, ‖QQ hA e J f‖ ≤ 2 * (Real.sqrt ((1/2)^J) * ‖p‖) := by
      intro J
      set H0 := QQ hA e J f with hH0
      have hHX : H0 ∈ XX A (fl α) := by
        rw [hH0]; unfold QQ
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (T_XX hA _ hfX)
      set K := H0 - T hA 1 H0 with hK
      have hKX : K ∈ XX A (fl α) := Submodule.sub_mem _ hHX (T_XX hA _ hHX)
      have nK : ‖K‖ ≤ 2 * ‖H0‖ := by
        rw [hK]; refine (norm_sub_le _ _).trans ?_
        rw [LinearIsometry.norm_map]; linarith
      have move : ∀ (w : ℤ) (K' : H A), inner ℝ (T hA w (Φ - T hA (-1) Φ)) K' = inner ℝ (T hA w Φ) (K' - T hA 1 K') := by
        intro w K'
        rw [map_sub, inner_sub_left, inner_sub_right, T_T, add_comm w, ← T_T, T_adj hA (-1)]; norm_num
      have e1 : ‖H0‖^2 = inner ℝ (QQ hA e J p) K := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [hH0]
        rw [← hH0, QQ_inner, QQ_inner]
        apply Finset.sum_congr rfl; intro j _
        congr 1
        rw [hproj _ (T_XX hA _ hKX)]
        have := move (-ww e j) H0
        rw [T_adj, T_adj, neg_neg] at this
        exact this
      have e2 : Tendsto (fun R => inner ℝ (T hA (fl β (ν R)) p) K) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
        have := multi hα hN hAN hA (F := (hyperfilter ℕ : Filter ℕ)) (t := fun R => fl β (ν R)) (Filter.Eventually.of_forall hc)
          (Filter.Eventually.of_forall hsp) (hcard.mono_left hle) (hm.mono_left hle) (hs.mono_left hle) hΦ hHX
        refine this.congr fun R => ?_
        rw [move, htr _ _ hKX]
      have e3 : ‖H0‖^2 ≤ Real.sqrt ((1/2)^J) * ‖p‖ * ‖K‖ := by
        apply le_of_forall_pos_le_add
        intro ε hε
        have w1 := WY hA hb M (hν.mono_left hle) e he J K (show 0 < ε/2 by positivity)
        have w2 := Metric.tendsto_nhds.1 e2 (ε/2) (by positivity)
        obtain ⟨R, r1, r2⟩ := (w1.and w2).exists
        rw [Real.dist_eq, sub_zero] at r2
        rw [← hp] at r1
        rw [e1]
        have := (abs_le.1 r1).1; have := (abs_lt.1 r2).2
        linarith
      by_cases h0 : ‖H0‖ = 0
      · rw [h0]; positivity
      · have hpos0 : 0 < ‖H0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have : ‖H0‖ * ‖H0‖ ≤ (2 * (Real.sqrt ((1/2)^J) * ‖p‖)) * ‖H0‖ := by
          rw [← sq]; refine e3.trans ?_
          calc _ ≤ Real.sqrt ((1/2)^J) * ‖p‖ * (2 * ‖H0‖) := mul_le_mul_of_nonneg_left nK (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right this hpos0
    have key2 : ‖(1/2:ℝ) • f + (1/4:ℝ) • T hA (-e 0) f‖ ≤ 1/4 * ‖f‖ := by
      have h1 : ∀ J : ℕ, ‖(1/2:ℝ) • f + (1/4:ℝ) • T hA (-e 0) f‖ ≤ 1/4 * ‖f‖ + 2 * (Real.sqrt ((1/2)^(J+2)) * ‖p‖) := by
        intro J
        have e1 : QQ hA e (J+2) f = (∑ j ∈ Finset.range J, ((1/2:ℝ)^(j+1+1+1)) • T hA (-ww e (j+1+1)) f)
            + ((1/2:ℝ) • f + (1/4:ℝ) • T hA (-e 0) f) := by
          unfold QQ
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have w0 : ww e 0 = 0 := by simp [ww]
          have w1 : ww e (0+1) = e 0 := by simp [ww]
          rw [w0, w1, neg_zero, T_zero]
          norm_num
          abel
        have e2 : ‖∑ j ∈ Finset.range J, ((1/2:ℝ)^(j+1+1+1)) • T hA (-ww e (j+1+1)) f‖ ≤ 1/4 * ‖f‖ := by
          refine (norm_sum_le _ _).trans ?_
          have : ∀ j ∈ Finset.range J, ‖((1/2:ℝ)^(j+1+1+1)) • T hA (-ww e (j+1+1)) f‖ = (1/2:ℝ)^(j+1+1+1) * ‖f‖ := fun j _ => by
            rw [norm_smul, LinearIsometry.norm_map, Real.norm_of_nonneg (by positivity)]
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have : ∑ j ∈ Finset.range J, (1/2:ℝ)^(j+1+1+1) = 1/4 - 1/4 * (1/2)^J := by
            clear * -
            induction J with
            | zero => simp
            | succ J ih => rw [Finset.sum_range_succ, ih]; ring
          rw [this]; have : (0:ℝ) ≤ 1/4 * (1/2)^J := by positivity
          linarith
        have e3 : (1/2:ℝ) • f + (1/4:ℝ) • T hA (-e 0) f = QQ hA e (J+2) f
            - ∑ j ∈ Finset.range J, ((1/2:ℝ)^(j+1+1+1)) • T hA (-ww e (j+1+1)) f := by rw [e1]; abel
        rw [e3]
        refine (norm_sub_le _ _).trans ?_
        have := key (J+2); linarith
      have t1 : Tendsto (fun J : ℕ => 1/4 * ‖f‖ + 2 * (Real.sqrt ((1/2:ℝ)^(J+2)) * ‖p‖)) atTop (𝓝 (1/4 * ‖f‖)) := by
        have := (((hsqrt.comp (tendsto_add_atTop_nat 2)).mul_const ‖p‖).const_mul 2).const_add (1/4 * ‖f‖)
        simpa using this
      exact ge_of_tendsto' t1 h1
    have hf2 : f + T hA (-1) f = 0 := by
      rcases he01 0 with h | h
      · rw [h, neg_zero, T_zero, ← add_smul, norm_smul] at key2
        have : ‖f‖ = 0 := by
          have := norm_nonneg f
          norm_num at key2; linarith
        rw [norm_eq_zero] at this
        rw [this, map_zero, add_zero]
      · rw [h] at key2
        have k1 := mul_self_le_mul_self (norm_nonneg _) key2
        have k2 := norm_add_sq_real ((1/2:ℝ) • f) ((1/4:ℝ) • T hA (-1) f)
        rw [norm_smul, norm_smul, LinearIsometry.norm_map, inner_smul_left, inner_smul_right] at k2
        have k3 := norm_add_sq_real f (T hA (-1) f)
        rw [LinearIsometry.norm_map] at k3
        have : ‖f + T hA (-1) f‖^2 ≤ 0 := by
          norm_num at k1 k2
          nlinarith
        have : ‖f + T hA (-1) f‖ = 0 := by nlinarith [norm_nonneg (f + T hA (-1) f)]
        exact norm_eq_zero.1 this
    rw [hf, map_sub, T_T] at hf2
    have : Φ - T hA (-1 + -1) Φ = 0 := by rw [← hf2]; abel
    exact (sub_eq_zero.1 this).symm

/-! digits -/
theorem fl_lohi {c : ℝ} (hc : 0 ≤ c) (i : ℕ) : 2 * fl c i ≤ fl c (i+1) ∧ fl c (i+1) ≤ 2 * fl c i + 1 := by
  have h0 : ∀ i, (0:ℝ) ≤ 2^i * c := fun i => by positivity
  constructor
  · unfold fl
    apply Nat.le_floor
    have := Nat.floor_le (h0 i)
    push_cast; rw [pow_succ]; linarith
  · unfold fl
    rw [← Nat.lt_succ_iff, Nat.floor_lt (h0 _)]
    have := Nat.lt_floor_add_one ((2:ℝ)^i * c)
    push_cast; rw [pow_succ]; linarith

theorem fl_div {c : ℝ} (hc : 0 ≤ c) (b k : ℕ) : fl c (b+k) / 2^k = fl c b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := fl_lohi hc (b+k)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← add_assoc]
    rw [show fl c (b+k+1)/2 = fl c (b+k) by omega, ih]

/-- a transition of the binary digits of c -/
def Tr (c : ℝ) (b : ℕ) : Prop := fl c b % 2 ≠ fl c b / 2 % 2

theorem le_of_pow_bound {x C : ℝ} (h : ∀ i : ℕ, 2^i * x ≤ C) : x ≤ 0 := by
  by_contra hx
  push_neg at hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C/x) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hx] at hn
  exact absurd (h n) (not_le.2 hn)

theorem even_tail {c : ℝ} (hc : 0 ≤ c) (B : ℕ) (h : ∀ b ≥ B, fl c (b+1) = 2 * fl c b) :
    Prove2MeFloorDoubling.Dyadic c := by
  have h1 : ∀ i, fl c (B+i) = 2^i * fl c B := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [← add_assoc, h _ (by omega), ih, pow_succ]; ring
  have h2 : (2:ℝ)^B * c - fl c B ≤ 0 := by
    apply le_of_pow_bound (C := 1)
    intro i
    have := lt_fl c (B+i)
    rw [h1 i, pow_add] at this; push_cast at this
    linarith
  have h3 := fl_le hc B
  refine ⟨fl c B, B, ?_⟩
  rw [eq_div_iff (by positivity)]; push_cast; linarith

theorem odd_tail {c : ℝ} (hc : 0 ≤ c) (B : ℕ) (h : ∀ b ≥ B, fl c (b+1) = 2 * fl c b + 1) : False := by
  have h1 : ∀ i, fl c (B+i) + 1 = 2^i * (fl c B + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc, h _ (by omega), pow_succ]
      have : 2 * fl c (B+i) + 1 + 1 = 2 * (fl c (B+i) + 1) := by ring
      rw [this, ih]; ring
  have h2 : (fl c B : ℝ) + 1 - 2^B * c ≤ 0 := by
    apply le_of_pow_bound (C := 1)
    intro i
    have h3 := fl_le hc (B+i)
    have h4 : (fl c (B+i) : ℝ) + 1 = 2^i * (fl c B + 1) := by exact_mod_cast h1 i
    rw [pow_add] at h3
    linarith
  have := lt_fl c B
  linarith

theorem Tr_inf {c : ℝ} (hc : 0 ≤ c) (hd : ¬ Prove2MeFloorDoubling.Dyadic c) (B : ℕ) : ∃ b ≥ B, Tr c b := by
  by_contra hn
  push_neg at hn
  have h1 : ∀ b ≥ B, fl c (b+1) % 2 = fl c b % 2 := by
    intro b hb
    have h2 := hn (b+1) (by omega)
    unfold Tr at h2
    push_neg at h2
    have := fl_lohi hc b
    have h4 : fl c (b+1) / 2 = fl c b := by omega
    rw [h2, h4]
  have h3 : ∀ b ≥ B, fl c b % 2 = fl c B % 2 := fun b hb => by
    induction b, hb using Nat.le_induction with
    | base => rfl
    | succ b hb ih => rw [h1 b hb, ih]
  rcases Nat.mod_two_eq_zero_or_one (fl c B) with h | h
  · exact hd (even_tail hc B fun b hb => by have := fl_lohi hc b; have := h3 (b+1) (by omega); omega)
  · exact odd_tail hc B fun b hb => by have := fl_lohi hc b; have := h3 (b+1) (by omega); omega

theorem odd_inf {c : ℝ} (hc : 0 ≤ c) (hd : ¬ Prove2MeFloorDoubling.Dyadic c) (B : ℕ) : ∃ b ≥ B, fl c b % 2 = 1 := by
  by_contra hn
  push_neg at hn
  exact hd (even_tail hc B fun b hb => by have := fl_lohi hc b; have := hn (b+1) (by omega); omega)

theorem Tr_ex {c : ℝ} (hc : 0 < c) (h1 : c < 1) : ∃ b, Tr c b := by
  have hex : ∃ b, 1 ≤ fl c b := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/c) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hc] at hn
    exact ⟨n, by unfold fl; rw [Nat.one_le_floor_iff]; exact hn.le⟩
  have h2 := Nat.find_spec hex
  have h0 : fl c 0 = 0 := by unfold fl; rw [Nat.floor_eq_zero]; simpa using h1
  obtain ⟨b, hb⟩ : ∃ b, Nat.find hex = b + 1 := Nat.exists_eq_succ_of_ne_zero (fun h => by rw [h, h0] at h2; omega)
  have h3 := Nat.find_min hex (m := b) (by omega)
  have := fl_lohi hc.le b
  rw [hb] at h2
  refine ⟨b+1, ?_⟩
  have h4 : fl c (b+1) = 1 := by omega
  unfold Tr; rw [h4]; norm_num

theorem cfg_of {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {s : ℕ} (hs3 : 3 ≤ s) (hs : β/α + 2 ≤ 2^s) {n b : ℕ} (hb : b ≤ n - n/2)
    (hT : Tr (β/α) b) (hk : 1 < (2:ℝ)^(n-n/2-b) * (fl (β/α) b + 1 - 2^b * (β/α))) (hodd : fl α (n+2-b) % 2 = 1) :
    Cfg α (fl β n) (n/2) (n-n/2+s) (fl (β/α) (n-n/2)) (n-n/2-b) := by
  have hα0 : 0 < α := by linarith
  have hc0 : 0 ≤ β/α := by positivity
  set c := β/α with hc
  have hβc : β = α * c := by rw [hc]; field_simp
  obtain ⟨L, hL⟩ : ∃ L, n - n/2 = L := ⟨_, rfl⟩
  obtain ⟨k, hkL⟩ : ∃ k, L = b + k := ⟨L - b, by omega⟩
  rw [hL] at hb hk ⊢
  have hkk : L - b = k := by omega
  rw [hkk] at hk ⊢
  have hq := fl_le hc0 L
  have hq' := lt_fl c L
  have hdiv : fl c L / 2^k = fl c b := by rw [hkL]; exact fl_div hc0 b k
  have hn : (2:ℝ)^n = 2^(n/2) * 2^L := by rw [← pow_add]; congr 1; omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
    have : (fl c L : ℝ) + 2 ≤ 2^(L+s) := by rw [pow_add]; nlinarith
    exact_mod_cast this
  · have e : n + 2 - b = n/2 + k + 1 + 1 := by omega
    rw [e] at hodd
    have := (fl_Fl hα).lo (n/2+k+1); have := (fl_Fl hα).hi (n/2+k+1)
    show fl α (n/2+k+1+1) = _
    omega
  · have hdiv2 : (fl c L + 1) / 2^k = fl c b := by
      apply Nat.div_eq_of_lt_le
      · have := Nat.div_mul_le_self (fl c L) (2^k)
        rw [hdiv] at this; omega
      · have : ((fl c L + 1 : ℕ) : ℝ) < ((fl c b).succ * 2^k : ℕ) := by
          push_cast
          rw [hkL, pow_add] at hq
          rw [hkL]; nlinarith
        exact_mod_cast this
    refine ⟨fl c b % 8, ?_, by rw [hdiv], by rw [hdiv2]⟩
    unfold Tr at hT; omega
  · have h1 := lt_fl β n
    rw [hn] at h1
    have h2 : (2:ℝ)^(n/2) * α * fl c L ≤ 2^(n/2) * α * (2^L * c) := by gcongr
    have h3 : (2:ℝ)^(n/2) * α * (2^L * c) = 2^(n/2) * 2^L * β := by rw [hβc]; ring
    linarith
  · have h1 := fl_le (by linarith : (0:ℝ) ≤ β) n
    rw [hn] at h1
    have h2 : (2:ℝ)^(n/2) * α * (2^L * c) ≤ 2^(n/2) * α * (fl c L + 1) := by gcongr
    have h3 : (2:ℝ)^(n/2) * α * (2^L * c) = 2^(n/2) * 2^L * β := by rw [hβc]; ring
    linarith

theorem ev_k (c : ℝ) (B : ℕ) : ∃ n0, ∀ n ≥ n0, ∀ b ≤ B, b ≤ n - n/2 ∧ 1 < (2:ℝ)^(n-n/2-b) * (fl c b + 1 - 2^b * c) := by
  have h : ∀ b, ∃ n0, ∀ n ≥ n0, b ≤ n - n/2 ∧ 1 < (2:ℝ)^(n-n/2-b) * (fl c b + 1 - 2^b * c) := by
    intro b
    have hδ : 0 < (fl c b : ℝ) + 1 - 2^b * c := by have := lt_fl c b; linarith
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1/((fl c b : ℝ) + 1 - 2^b * c)) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hδ] at hj
    refine ⟨2*(j+b), fun n hn => ⟨by omega, lt_of_lt_of_le hj ?_⟩⟩
    apply mul_le_mul_of_nonneg_right _ hδ.le
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  choose f hf using h
  refine ⟨∑ b ∈ Finset.range (B+1), f b, fun n hn b hb => hf b n (le_trans ?_ hn)⟩
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))

theorem half_top : Tendsto (fun n : ℕ => n/2) atTop atTop :=
  tendsto_atTop.2 fun b => by filter_upwards [eventually_ge_atTop (2*b)] with n hn; omega

theorem sm_lim {α : ℝ} (hα : 1 ≤ α) (s : ℕ) : Tendsto (fun n : ℕ => sm α (n/2) (n-n/2+s)) atTop (𝓝 0) := by
  have h1 := (pow_small (s+3)).comp half_top
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h1
  · unfold sm; positivity
  · unfold sm
    simp only [Function.comp]
    have ha : (2:ℝ)^(n/2) ≤ fl α (n/2) := by exact_mod_cast (fl_Fl hα).two_pow (n/2)
    have hp : (0:ℝ) < 2^(n/2) := by positivity
    have h2 : (((n-n/2+s : ℕ):ℝ)+1)/fl α (n/2) ≤ (((n/2:ℕ):ℝ) + s + 2)/2^(n/2) := by
      apply div_le_div₀ (by positivity) _ hp ha
      have : n - n/2 + s + 1 ≤ n/2 + s + 2 := by omega
      exact_mod_cast this
    have h3 : 1/(2:ℝ)^(n-n/2+s) ≤ 1/2^(n/2) := by
      apply one_div_le_one_div_of_le hp
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (((n/2:ℕ):ℝ) + s + 2)/2^(n/2) + 1/2^(n/2) := add_le_add h2 h3
      _ = _ := by rw [← add_div]; congr 1; ring

theorem ex_s (c : ℝ) : ∃ s : ℕ, 3 ≤ s ∧ c + 2 ≤ 2^s := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (c+2) (one_lt_two (α := ℝ))
  exact ⟨s+3, by omega, hs.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

theorem transport {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hn : ¬ Pr α β) {b : ℕ} (hT : Tr (β/α) b) :
    ∃ W N0, ∀ i ≥ N0, fl α i % 2 = 1 → ∃ j, i + b ≤ j + 1 ∧ j < i + b + W ∧ fl β j % 2 = 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨s, hs3, hs⟩ := ex_s (β/α)
  obtain ⟨n0, hn0⟩ := ev_k (β/α) b
  choose i hi1 hi2 hi3 using fun R => hcon (R+2) (R+n0+2)
  have hiR : ∀ R, R ≤ i R + b - 2 := fun R => by have := hi1 R; omega
  apply hn
  refine core hα hβ ?_ ⟨fun R => i R + b - 2, fun R => (i R + b - 2)/2, fun R => (i R + b - 2) - (i R + b - 2)/2 + s,
    fun R => fl (β/α) ((i R + b - 2) - (i R + b - 2)/2), fun R => {(i R + b - 2) - (i R + b - 2)/2 - b}, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frequently_atTop]; intro N; exact ⟨i N, by have := hi1 N; omega, hi2 N⟩
  · exact tendsto_atTop_mono hiR tendsto_id
  · exact half_top.comp (tendsto_atTop_mono hiR tendsto_id)
  · exact (sm_lim hα s).comp (tendsto_atTop_mono hiR tendsto_id)
  · intro R k hk
    rw [Finset.mem_singleton] at hk; subst hk
    have h1 := hi1 R
    obtain ⟨g1, g2⟩ := hn0 (i R + b - 2) (by omega) b le_rfl
    refine cfg_of hα hβ hs3 hs g1 hT g2 ?_
    rw [show i R + b - 2 + 2 - b = i R by omega]; exact hi2 R
  · refine Or.inl ⟨fun R => (i R + b - 2) - (i R + b - 2)/2 - b, fun R => ⟨Finset.mem_singleton_self _, fun j hj => ?_⟩⟩
    have h1 := hi1 R
    have h2 := hi3 R (i R + b - 2 + j + 1) (by omega) (by omega)
    have := fl_lohi (by linarith : (0:ℝ) ≤ β) (i R + b - 2 + j)
    show fl β (i R + b - 2 + j + 1) = 2 * fl β (i R + b - 2 + j)
    omega

theorem many {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hT : ∀ B, ∃ b ≥ B, Tr (β/α) b)
    (hgap : ∃ D N0, 0 < D ∧ ∀ n ≥ N0, ∃ i, n ≤ i ∧ i < n + D ∧ fl α i % 2 = 1) : Pr α β := by
  obtain ⟨D, N0, hD, hgap⟩ := hgap
  obtain ⟨s, hs3, hs⟩ := ex_s (β/α)
  choose g hg1 hg2 using hT
  let f : ℕ → ℕ := fun i => Nat.rec (g 0) (fun _ x => g (x+3)) i
  have hf1 : ∀ i, Tr (β/α) (f i) := fun i => by cases i with
    | zero => exact hg2 _
    | succ i => exact hg2 _
  have hf2 : ∀ i, f i + 3 ≤ f (i+1) := fun i => hg1 _
  have hf3 : StrictMono f := strictMono_nat_of_lt_succ fun i => by have := hf2 i; omega
  have hf4 : ∀ i j, i < j → f i + 3 ≤ f j := fun i j h => (hf2 i).trans (hf3.monotone h)
  have main : ∀ R, ∃ n, R ≤ n ∧ ∃ I : Finset ℕ, R ≤ I.card ∧ ∀ i ∈ I, fl α (n+2-f i) % 2 = 1 ∧ f i ≤ n - n/2 ∧
      1 < (2:ℝ)^(n-n/2-f i) * (fl (β/α) (f i) + 1 - 2^(f i) * (β/α)) := by
    intro R
    obtain ⟨n0, hn0⟩ := ev_k (β/α) (f (D*R))
    set n1 := R + n0 + N0 + f (D*R) with hn1
    have hle : ∀ i ∈ Finset.range (D*R), f i ≤ f (D*R) := fun i hi => hf3.monotone (Finset.mem_range.1 hi).le
    have hc : ∀ i ∈ Finset.range (D*R), ∃ n, n ∈ Finset.Ico n1 (n1+D) ∧ fl α (n+2-f i) % 2 = 1 := by
      intro i hi
      have := hle i hi
      obtain ⟨j, j1, j2, j3⟩ := hgap (n1 + 2 - f i) (by omega)
      refine ⟨j + f i - 2, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      rw [show j + f i - 2 + 2 - f i = j by omega]; exact j3
    choose! nn h1 h2 using hc
    obtain ⟨n, hnI, hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := Finset.range (D*R))
      (t := Finset.Ico n1 (n1+D)) (f := nn) (n := R) h1 ⟨n1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
      (by rw [Nat.card_Ico, Finset.card_range, Nat.add_sub_cancel_left])
    have hnI' := Finset.mem_Ico.1 hnI
    refine ⟨n, by omega, _, hcard, fun i hi => ?_⟩
    obtain ⟨i1, i2⟩ := Finset.mem_filter.1 hi
    have := hn0 n (by omega) (f i) (hle i i1)
    refine ⟨?_, this⟩
    rw [← i2]; exact h2 i i1
  choose n hnR I hI1 hI2 using main
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hnR tendsto_id
  refine core hα hβ ?_ ⟨n, fun R => n R/2, fun R => n R - n R/2 + s, fun R => fl (β/α) (n R - n R/2),
    fun R => (I R).image (fun i => n R - n R/2 - f i), hnt, half_top.comp hnt, (sm_lim hα s).comp hnt, ?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [frequently_atTop]; intro N
    obtain ⟨i, i1, _, i3⟩ := hgap (N + N0) (by omega)
    exact ⟨i, by omega, i3⟩
  · intro R k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨u1, u2, u3⟩ := hI2 R i hi
    exact cfg_of hα hβ hs3 hs u2 (hf1 i) u3 u1
  · intro R k hk k' hk' hlt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hk'
    obtain ⟨-, u2, -⟩ := hI2 R i hi
    obtain ⟨-, u2', -⟩ := hI2 R i' hi'
    have : i' < i := by
      by_contra hh
      have := hf3.monotone (not_lt.1 hh); omega
    have := hf4 i' i this
    omega
  · refine tendsto_atTop_mono (fun R => ?_) tendsto_id
    rw [Finset.card_image_of_injOn]
    · exact hI1 R
    · intro i hi i' hi' e
      obtain ⟨-, u2, -⟩ := hI2 R i hi
      obtain ⟨-, u2', -⟩ := hI2 R i' hi'
      simp only at e
      exact hf3.injective (by omega)

theorem fl_scale (β : ℝ) (J i : ℕ) : fl (2^J*β) i = fl β (J+i) := by
  unfold fl; congr 1; rw [pow_add]; ring

theorem G_scale (β : ℝ) (J : ℕ) : ∀ p m, G (fl (2^J*β)) m p = G (fl β) (J+m) p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro m
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [G_zero]
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · rw [G_even, G_even, ih q (by omega)]; rfl
    · rw [G_odd, G_odd, ih q (by omega), fl_scale]; rfl

theorem Pr_symm {α β : ℝ} (h : Pr α β) : Pr β α := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨p, q, e⟩ := hN M hM
  exact ⟨q, p, by rw [add_comm]; exact e⟩

theorem Pr_scale {α β : ℝ} (J : ℕ) (h : Pr (2^J*α) β) : Pr α β := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨p, q, e⟩ := hN M hM
  refine ⟨2^J*p, q, ?_⟩
  rw [G_scale] at e
  have := G_add (fl α) J 0 0 p (by positivity)
  rw [zero_add, G_zero, zero_add, zero_add] at this
  rw [this]; exact e

theorem dich {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (h1 : ¬ Prove2MeFloorDoubling.Dyadic (β/α))
    (h2 : ¬ (Prove2MeFloorDoubling.Dyadic α ∧ Prove2MeFloorDoubling.Dyadic β)) : Pr α β := by
  by_contra hn
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hTi := Tr_inf (c := β/α) (by positivity) h1
  -- weak transport from β to α
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (α/β) (one_lt_two (α := ℝ))
  have hJ1 : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  have hc1 : α/(2^J*β) < 1 := by
    rw [div_lt_iff₀ hβ0] at hJ
    rw [div_lt_one (by positivity)]; exact hJ
  obtain ⟨b, hb⟩ := Tr_ex (c := α/(2^J*β)) (by positivity) hc1
  obtain ⟨W, N0, hW⟩ := transport (α := 2^J*β) (β := α) (by nlinarith) hα (fun h => hn (Pr_symm (Pr_scale J h))) hb
  obtain ⟨b1, hb1, hT1⟩ := hTi (J+3)
  obtain ⟨W1, N1, hW1⟩ := transport hα hβ hn hT1
  have step : ∀ i ≥ N0 + N1 + J, fl α i % 2 = 1 → ∃ i', i < i' ∧ i' ≤ i + (b1 + W1 + b + W) ∧ fl α i' % 2 = 1 := by
    intro i hi ho
    obtain ⟨j, j1, j2, j3⟩ := hW1 i (by omega) ho
    obtain ⟨i', k1, k2, k3⟩ := hW (j - J) (by omega) (by rw [fl_scale, show J + (j-J) = j by omega]; exact j3)
    exact ⟨i', by omega, by omega, k3⟩
  have start : ∃ i ≥ N0 + N1 + J, fl α i % 2 = 1 := by
    by_cases hd : Prove2MeFloorDoubling.Dyadic α
    · have hdβ : ¬ Prove2MeFloorDoubling.Dyadic β := fun h => h2 ⟨hd, h⟩
      obtain ⟨j, hj, hjo⟩ := odd_inf hβ0.le hdβ (2*(N0+N1+J)+J+1)
      obtain ⟨i', k1, k2, k3⟩ := hW (j - J) (by omega) (by rw [fl_scale, show J + (j-J) = j by omega]; exact hjo)
      exact ⟨i', by omega, k3⟩
    · exact odd_inf hα0.le hd _
  obtain ⟨i0, hi0, ho0⟩ := start
  refine hn (many hα hβ hTi ⟨b1 + W1 + b + W + 1, i0, by omega, fun n hn' => ?_⟩)
  induction n, hn' using Nat.le_induction with
  | base => exact ⟨i0, le_rfl, by omega, ho0⟩
  | succ n hn' ih =>
    obtain ⟨i, i1, i2, i3⟩ := ih
    rcases Nat.lt_or_ge n i with h | h
    · exact ⟨i, h, by omega, i3⟩
    · obtain rfl : i = n := by omega
      obtain ⟨i', k1, k2, k3⟩ := step i (by omega) i3
      exact ⟨i', by omega, by omega, k3⟩

theorem dyadic_both {c : ℝ} (hc : 0 < c) (h1 : Prove2MeFloorDoubling.Dyadic c) (h2 : Prove2MeFloorDoubling.Dyadic c⁻¹) :
    ∃ k : ℤ, c = (2:ℝ)^k := by
  obtain ⟨a, b, e⟩ := h1
  obtain ⟨a', b', e'⟩ := h2
  have hp : (0:ℝ) < 2^b := by positivity
  have hp' : (0:ℝ) < 2^b' := by positivity
  have ea : (a:ℝ) = c * 2^b := by rw [e]; field_simp
  have ea' : (a':ℝ) = c⁻¹ * 2^b' := by rw [e']; field_simp
  have ha : 0 < a := by have : (0:ℝ) < a := by rw [ea]; positivity
                        exact_mod_cast this
  have ha' : 0 < a' := by have : (0:ℝ) < a' := by rw [ea']; positivity
                          exact_mod_cast this
  have hm : (a:ℝ) * a' = 2^(b+b') := by rw [ea, ea', pow_add]; field_simp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le ha'.le
  have hm' : n * n' = 2^(b+b') := by exact_mod_cast hm
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hm')
  refine ⟨(s:ℤ) - b, ?_⟩
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, e, hs]; push_cast; rfl

theorem dyadic_scale {x : ℝ} (K : ℕ) (h : Prove2MeFloorDoubling.Dyadic (2^K*x)) : Prove2MeFloorDoubling.Dyadic x := by
  obtain ⟨a, b, e⟩ := h
  refine ⟨a, b + K, ?_⟩
  rw [pow_add, ← div_div, ← e]; field_simp

/-- no coincidences far out -/
theorem no_coin {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : ∀ k : ℤ, α/β ≠ (2:ℝ)^k) :
    ∃ K0, ∀ i j, K0 ≤ j → fl α i ≠ fl β j := by
  obtain ⟨z, hz1, hz2⟩ := exists_mem_Ico_zpow (show 0 < α/β by positivity) (one_lt_two (α := ℝ))
  have hz1' : (2:ℝ)^z < α/β := lt_of_le_of_ne hz1 (Ne.symm (hr z))
  have hzp : (0:ℝ) < 2^z := by positivity
  have hβz : ∀ w : ℤ, (0:ℝ) < 2^w := fun w => by positivity
  -- δ
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ (2:ℝ)^z * (1+δ) ≤ α/β ∧ α/β ≤ 2^(z+1) * (1-δ) := by
    refine ⟨min (α/β/2^z - 1) (1 - α/β/2^(z+1)), lt_min ?_ ?_, ?_, ?_⟩
    · rw [sub_pos, one_lt_div hzp]; exact hz1'
    · rw [sub_pos, div_lt_one (hβz _)]; exact hz2
    · calc _ ≤ (2:ℝ)^z * (1 + (α/β/2^z - 1)) := by gcongr; exact min_le_left _ _
        _ = α/β := by field_simp; ring
    · calc α/β = 2^(z+1) * (1 - (1 - α/β/2^(z+1))) := by field_simp; ring
        _ ≤ _ := by gcongr; exact min_le_right _ _
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt (1/(β*δ)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by positivity)] at hK0
  refine ⟨K0, fun i j hj he => ?_⟩
  have hjK : (2:ℝ)^K0 ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
  have big : 1 < (2:ℝ)^j * β * δ := by nlinarith [mul_pos hβ hδ]
  have u1 := fl_le hα.le i
  have u2 := lt_fl α i
  have u3 := fl_le hβ.le j
  have u4 := lt_fl β j
  rw [he] at u1 u2
  have hαe : α = (α/β) * β := by field_simp
  have hzz : (2:ℝ)^i = 2^((i:ℤ)) := (zpow_natCast _ _).symm
  have hzj : (2:ℝ)^j = 2^((j:ℤ)) := (zpow_natCast _ _).symm
  rcases le_or_gt (0:ℤ) ((i:ℤ) + z - j) with hc | hc
  · -- 2^i α ≥ 2^j β (1+δ)
    have h1 : (2:ℝ)^j ≤ 2^i * 2^z := by
      rw [hzz, hzj, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2:ℝ)^j * (1+δ) * β ≤ 2^i * α := by
      calc (2:ℝ)^j * (1+δ) * β ≤ 2^i * 2^z * (1+δ) * β := by gcongr
        _ = 2^i * (2^z * (1+δ)) * β := by ring
        _ ≤ 2^i * (α/β) * β := by gcongr
        _ = 2^i * α := by field_simp
    linarith
  · have h1 : (2:ℝ)^i * 2^(z+1) ≤ 2^j := by
      rw [hzz, hzj, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hδ1 : 0 ≤ 1 - δ := by
      by_contra hneg
      have : (2:ℝ)^(z+1) * (1-δ) < 0 := mul_neg_of_pos_of_neg (hβz _) (not_le.1 hneg)
      have : 0 < α/β := by positivity
      linarith
    have h2 : (2:ℝ)^i * α ≤ 2^j * (1-δ) * β := by
      calc (2:ℝ)^i * α = 2^i * (α/β) * β := by field_simp
        _ ≤ 2^i * (2^(z+1) * (1-δ)) * β := by gcongr
        _ = (2^i * 2^(z+1)) * (1-δ) * β := by ring
        _ ≤ _ := by gcongr
    linarith

theorem Fl.mono {a : ℕ → ℕ} (ha : Fl a) : StrictMono a := strictMono_nat_of_lt_succ fun i => by
  have := ha.lo i; have := ha.one_le i; omega

theorem ge_one_scale {x : ℝ} (hx : 0 < x) : ∃ K0, ∀ K ≥ K0, 1 ≤ (2:ℝ)^K * x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/x) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hx] at hn
  refine ⟨n, fun K hK => hn.le.trans ?_⟩
  have : (2:ℝ)^n ≤ 2^K := pow_le_pow_right₀ (by norm_num) hK
  gcongr

theorem final {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hratio : ∀ k : ℤ, α / β ≠ (2 : ℝ)^k)
    (hdy : ¬ (Prove2MeFloorDoubling.Dyadic α ∧ Prove2MeFloorDoubling.Dyadic β)) (F : Finset ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ Prove2MeFloorDoubling.rays α β ∧ x ∉ F) ∧ (∑ x ∈ S, x) = m := by
  obtain ⟨K1, hK1⟩ := ge_one_scale hα
  obtain ⟨K2, hK2⟩ := ge_one_scale hβ
  obtain ⟨K3, hK3⟩ := no_coin hα hβ hratio
  set K := (K1 + K2 + K3) + (K1 + K2 + F.sup id + 1) with hK
  have hα1 := hK1 K (by omega)
  have hβ1 := hK2 K (by omega)
  have hscale : ∀ {x : ℝ} {K' : ℕ}, 1 ≤ (2:ℝ)^K' * x → ∀ i, 2^i ≤ fl x (K'+i) := fun {x K'} h i => by
    rw [← fl_scale]; exact (fl_Fl h).two_pow i
  have hbigα : ∀ i, F.sup id < fl α (K+i) ∧ 0 < fl α (K+i) := fun i => by
    have h := hscale (hK1 (K1+K2+K3) (by omega)) (K1 + K2 + F.sup id + 1 + i)
    rw [← add_assoc, ← hK] at h
    have := Nat.lt_two_pow_self (n := K1 + K2 + F.sup id + 1 + i)
    omega
  have hbigβ : ∀ i, F.sup id < fl β (K+i) ∧ 0 < fl β (K+i) := fun i => by
    have h := hscale (hK2 (K1+K2+K3) (by omega)) (K1 + K2 + F.sup id + 1 + i)
    rw [← add_assoc, ← hK] at h
    have := Nat.lt_two_pow_self (n := K1 + K2 + F.sup id + 1 + i)
    omega
  have hdy' : ¬ (Prove2MeFloorDoubling.Dyadic (2^K*α) ∧ Prove2MeFloorDoubling.Dyadic (2^K*β)) :=
    fun h => hdy ⟨dyadic_scale K h.1, dyadic_scale K h.2⟩
  have hPr : Pr (2^K*α) (2^K*β) := by
    by_cases h : Prove2MeFloorDoubling.Dyadic (β/α)
    · have h' : ¬ Prove2MeFloorDoubling.Dyadic (α/β) := fun h'' => by
        obtain ⟨k, hk⟩ := dyadic_both (c := α/β) (by positivity) h'' (by rw [inv_div]; exact h)
        exact hratio k hk
      apply Pr_symm
      refine dich hβ1 hα1 ?_ (fun h => hdy' ⟨h.2, h.1⟩)
      rw [mul_div_mul_left _ _ (by positivity : (2:ℝ)^K ≠ 0)]; exact h'
    · refine dich hα1 hβ1 ?_ hdy'
      rw [mul_div_mul_left _ _ (by positivity : (2:ℝ)^K ≠ 0)]; exact h
  obtain ⟨N, hN⟩ := hPr
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨p, q, e⟩ := hN m hm
  obtain ⟨S, -, hS⟩ := G_subset (fl (2^K*α)) p 0
  obtain ⟨T, -, hT⟩ := G_subset (fl (2^K*β)) q 0
  have hdisj : Disjoint (S.image (fl (2^K*α))) (T.image (fl (2^K*β))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hx'
    rw [fl_scale, fl_scale] at hj
    exact hK3 (K+i) (K+j) (by omega) hj.symm
  refine ⟨S.image (fl (2^K*α)) ∪ T.image (fl (2^K*β)), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      rw [fl_scale]
      refine ⟨⟨(hbigα i).2, K+i, Or.inl rfl⟩, fun hF => ?_⟩
      have := Finset.le_sup (f := id) hF
      have := (hbigα i).1
      simp only [id] at *; omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      rw [fl_scale]
      refine ⟨⟨(hbigβ i).2, K+i, Or.inr rfl⟩, fun hF => ?_⟩
      have := Finset.le_sup (f := id) hF
      have := (hbigβ i).1
      simp only [id] at *; omega
  · rw [Finset.sum_union hdisj, Finset.sum_image fun i _ j _ h => (fl_Fl hα1).mono.injective h,
      Finset.sum_image fun i _ j _ h => (fl_Fl hβ1).mono.injective h, hS, hT, e]

end U286

end

theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hratio : ∀ k : ℤ, α / β ≠ (2 : ℝ)^k) (hdyadic : ¬ (Dyadic α ∧ Dyadic β)) :
    StronglyComplete (rays α β) := by
  intro F
  exact U286.final hα hβ hratio hdyadic F
