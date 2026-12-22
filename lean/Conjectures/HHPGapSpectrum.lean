import Conjectures.HHPGapMissing
import Conjectures.HHPGapPacking

/-!
# Exact spectrum and the counterexample to Conjecture 6

The source defines the gap as the limsup between consecutive members of
the sumset. Equivalently, let the smaller member tend to infinity within
the sumset, and take the least positive step reaching another member.
-/

namespace HHPGap
open Filter
open scoped ENat

variable {q : ℕ}

theorem covered (hq : 24 ≤ q) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ∉ sums (basis q) (q+3+a) → a = 1 ∧ n%q = 5 := by
  have hcov : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Ico a (a+q), ¬(t=1 ∧ t+1-a=1) →
      n%q = (4+t)%q → n ∈ sums (basis q) (q+3+a) := by
    rw [eventually_all_finite (Set.finite_Ico _ _)]
    intro t ht
    obtain ⟨hlo,hhi⟩ := ht
    by_cases he : t=1 ∧ t+1-a=1
    · exact Eventually.of_forall fun _ h => (h he).elim
    have h := fill_class hq (available hq (by omega) (by omega) (by omega) he)
    rw [show q-(t+1-a)+(4+t) = q+3+a by omega] at h
    exact h.mono (fun _ hh _ => hh)
  filter_upwards [hcov,eventually_ge_atTop (4+a)] with n hn hn' hmiss
  let t := a + (n-(4+a))%q
  have ht : t ∈ Set.Ico a (a+q) := by
    have := Nat.mod_lt (n-(4+a)) (by omega : 0 < q)
    unfold t
    exact ⟨by omega,by omega⟩
  have hr : n%q = (4+t)%q := by
    unfold t
    rw [← add_assoc, Nat.add_mod_mod, Nat.add_sub_of_le hn']
  have he : t=1 ∧ t+1-a=1 := by
    by_contra h
    exact hmiss (hn t ht h hr)
  rw [he.1,Nat.mod_eq_of_lt (by omega : 4+1 < q)] at hr
  omega

theorem frequent_hole (hq : 24 ≤ q) :
    ∃ᶠ n : ℕ in atTop, n ∉ sums (basis q) (q+4) := by
  rw [frequently_atTop]
  intro b
  refine ⟨_,?_,hole hq b⟩
  have h : b < 23^b := Nat.lt_pow_self (by decide : 1 < 23)
  have := Nat.le_mul_of_pos_left (total q + 900*(23^b-1)) (by omega : 0 < q)
  omega

theorem spectrum (hq : 24 ≤ q) (r : ℕ) :
    (∀ᶠ n : ℕ in atTop, n ∈ sums (basis q) r) ↔ r = q+3 ∨ q+5 ≤ r := by
  constructor
  · intro h
    by_cases he : r = q+4
    · subst r
      obtain ⟨n,hn,hn'⟩ := ((frequent_hole hq).and_eventually h).exists
      contradiction
    obtain ⟨b,hb⟩ := eventually_atTop.mp h
    by_cases hr : r < q
    · have := Nat.le_mul_of_pos_left (total q+b+1) (by omega : 0 < q)
      exact (early_hole hq hr b (hb _ (by omega))).elim
    by_cases hl : r < q+3
    · let k := r+1-q
      have hk : 1 ≤ k := by unfold k; omega
      have hk' : k ≤ 3 := by unfold k; omega
      rw [show r = q+k-1 by unfold k; omega] at hb
      have := Nat.le_mul_of_pos_left (total q+(shift k+900*b)) (by omega : 0 < q)
      exact (small_hole hq hk hk' b (hb _ (by omega))).elim
    omega
  · intro h
    let a := r-(q+3)
    have ha : a ≠ 1 := by unfold a; omega
    have hr : r = q+3+a := by unfold a; omega
    rw [hr]
    filter_upwards [covered hq a] with n hn
    by_contra he
    exact ha (hn he).1

noncomputable def nextStep (S : Set ℕ) (n : ℕ) : ℕ∞ :=
  ⨅ d : {k : ℕ // 0 < k ∧ n+k ∈ S}, (d.val : ℕ∞)

noncomputable def gap (S : Set ℕ) : ℕ∞ := limsup (nextStep S) (atTop ⊓ principal S)

theorem step_le {S : Set ℕ} {n k : ℕ} (hk : 0 < k) (h : n+k ∈ S) : nextStep S n ≤ k :=
  iInf_le (fun d : {k : ℕ // 0 < k ∧ n+k ∈ S} => (d.val : ℕ∞)) ⟨k,hk,h⟩

theorem gap_one {S : Set ℕ} (hs : ∀ᶠ n : ℕ in atTop, n ∈ S) : gap S = 1 := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hs
  apply le_antisymm
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop b] with n hn _
    exact step_le (Nat.zero_lt_one) (hb _ (by omega))
  · refine le_limsup_of_frequently_le ?_
    rw [frequently_inf_principal, frequently_atTop]
    intro c
    refine ⟨b+c,by omega,hb _ (by omega),le_iInf ?_⟩
    intro d
    exact_mod_cast (show 1 ≤ d.val from d.property.1)

theorem gap_two (hq : 24 ≤ q) : gap (sums (basis q) (q+4)) = 2 := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (covered hq 1)
  have adj : ∀ n ≥ b, n ∈ sums (basis q) (q+4) ∨ n+1 ∈ sums (basis q) (q+4) := by
    intro n hn
    by_contra! h
    have h₁ := (hb n hn h.1).2
    have h₂ := (hb (n+1) (by omega) h.2).2
    rw [Nat.add_mod, h₁, Nat.mod_eq_of_lt (by omega : 1 < q),
      Nat.mod_eq_of_lt (by omega : 5+1 < q)] at h₂
    contradiction
  apply le_antisymm
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop b] with n hn _
    rcases adj (n+1) (by omega) with h|h
    · exact (step_le Nat.zero_lt_one h).trans (by norm_num)
    · exact step_le (by decide : 0 < 2) h
  · refine le_limsup_of_frequently_le ?_
    rw [frequently_inf_principal, frequently_atTop]
    intro c
    obtain ⟨n,hn,h⟩ := frequently_atTop.mp (frequent_hole hq) (b+c+1)
    have hm : n-1 ∈ sums (basis q) (q+4) := by
      have hh := adj (n-1) (by omega)
      rwa [show n-1+1=n by omega,or_iff_left h] at hh
    refine ⟨n-1,by omega,hm,le_iInf ?_⟩
    intro d
    have hne : d.val ≠ 1 := by
      intro he
      have hh := d.property.2
      rw [he,show n-1+1=n by omega] at hh
      exact h hh
    have hd := d.property.1
    exact_mod_cast (show 2 ≤ d.val by omega)

/-- A single exceptional order in the cofinite tail for every h at least 27. -/
theorem exact_spectrum (h : ℕ) (hh : 27 ≤ h) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n ∈ A, 0 < n) ∧
      (∀ r : ℕ, ((sums A r)ᶜ).Finite ↔ r=h ∨ h+2 ≤ r) ∧
      gap (sums A h) = 1 ∧ gap (sums A (h+1)) = 2 := by
  let q := h-3
  have hq : 24 ≤ q := by unfold q; omega
  have eh : h = q+3 := by unfold q; omega
  refine ⟨basis q,infinite hq,positive hq,?_,?_,?_⟩
  · intro r
    have hc : (∀ᶠ n : ℕ in atTop, n ∈ sums (basis q) r) ↔ ((sums (basis q) r)ᶜ).Finite := by
      rw [← Nat.cofinite_eq_atTop,eventually_cofinite]
      rfl
    rw [← hc,spectrum hq]
    omega
  · exact gap_one ((spectrum hq _).mpr (.inl eh))
  · rw [eh]
    exact gap_two hq

theorem conjecture_six_false :
    ¬∀ A : Set ℕ, A.Infinite → (∀ n ∈ A, 0 < n) → ∀ h : ℕ, 0 < h →
      gap (sums A (h+1)) ≤ gap (sums A h) := by
  intro h
  obtain ⟨A,ha,hp,_,h₁,h₂⟩ := exact_spectrum 27 le_rfl
  have he := h A ha hp 27 (by decide)
  rw [h₁,h₂] at he
  norm_num at he

end HHPGap
