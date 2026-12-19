import Conjectures.MisereDominationGame.HeapEven
import Conjectures.MisereDominationGame.HeapOdd

namespace MisereDominationGame

/-! ## Multiset positions -/

/-- Summary of a multiset of heaps. -/
def msum (s : Multiset ℕ) : Sm := (s.map sig).sum

@[simp] theorem msum_cons (h : ℕ) (s : Multiset ℕ) : msum (h ::ₘ s) = sig h + msum s := by
  simp [msum]

@[simp] theorem msum_zero : msum 0 = 0 := by simp [msum]

theorem msum_induct (Q : Sm → Prop) (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b)) :
    ∀ s : Multiset ℕ, (∀ x ∈ s, Q (sig x)) → Q (msum s) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simpa using h0
  | cons a s ih =>
    intro hs
    rw [msum_cons]
    exact hadd _ _ (hs a (Multiset.mem_cons_self _ _))
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

theorem Inv_msum (s : Multiset ℕ) : Inv (msum s) :=
  msum_induct Inv Inv_zero (fun _ _ => Inv_add) s (fun x _ => Inv_sig x)

theorem split_mem {x : ℕ} {s : Multiset ℕ} (h : x ∈ s) : ∃ r, s = x ::ₘ r :=
  ⟨s.erase x, (Multiset.cons_erase h).symm⟩

theorem sig_K_le (x : ℕ) : (sig x).K ≤ 1 ∧ ((sig x).K = 0 → (sig x).W = 0 ∧ (sig x).E = 0) := by
  have := sig_SC x; simp only [SC] at this; omega

theorem E_le_msum {x : ℕ} {s : Multiset ℕ} (h : x ∈ s) : (sig x).E ≤ (msum s).E := by
  obtain ⟨r, rfl⟩ := split_mem h; simp

theorem argmax (s : Multiset ℕ) (hK : (msum s).K ≠ 0) :
    ∃ p ∈ s, (sig p).K = 1 ∧ (sig p).E = (msum s).E := by
  induction s using Multiset.induction_on with
  | empty => simp at hK
  | cons a t ih =>
    have Ia := sig_K_le a
    have It := Inv_msum t
    simp only [Inv, IN] at It
    simp only [msum_cons, Sm.add_K, Sm.add_E] at hK ⊢
    by_cases ha : (sig a).K = 1 ∧ (msum t).E ≤ (sig a).E
    · exact ⟨a, Multiset.mem_cons_self _ _, ha.1, by omega⟩
    · have hKt : (msum t).K ≠ 0 := by
        intro h0
        omega
      obtain ⟨p, hp, h1, h2⟩ := ih hKt
      refine ⟨p, Multiset.mem_cons_of_mem hp, h1, ?_⟩
      omega

theorem exists_odd (s : Multiset ℕ) (h : (msum s).S % 2 = 1) : ∃ x ∈ s, x % 2 = 1 := by
  by_contra hc
  push Not at hc
  have := msum_induct (fun t => t.S % 2 = 0) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x hx => by simp only [sig_S]; have := hc x hx; omega)
  omega

theorem exists_nonzero (s : Multiset ℕ) (h : (msum s).S ≠ 0) : ∃ x ∈ s, x ≠ 0 := by
  by_contra hc
  push Not at hc
  have := msum_induct (fun t => t.S = 0) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x hx => by simp only [sig_S]; exact hc x hx)
  exact h this

theorem W_le_K (s : Multiset ℕ) (h : ∀ x ∈ s, (sig x).W ≤ 1) : (msum s).W ≤ (msum s).K :=
  msum_induct (fun t => t.W ≤ t.K) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x hx => by
      have := sig_SC x; have := h x hx; simp only [SC] at *; omega)

theorem E_bound (s : Multiset ℕ) (b : ℕ) (h : ∀ x ∈ s, (sig x).E ≤ b) : (msum s).E ≤ b :=
  msum_induct (fun t => t.E ≤ b) (by simp) (fun a b ha hb => by simp; omega) s h


theorem msum_cons_swap (p q : ℕ) (t : Multiset ℕ) :
    msum (q ::ₘ p ::ₘ t) = msum t + sig p + sig q := by
  simp only [msum_cons]; rw [add_comm (sig q), add_comm (sig p)]

theorem msum_cons' (h : ℕ) (r : Multiset ℕ) : msum (h ::ₘ r) = msum r + sig h := by
  rw [msum_cons, add_comm]

theorem sig_bad {x : ℕ} (hx : (sig x).K = 1) :
    2 ≤ x ∧ (sig x).E % 2 = 1 ∧ 1 ≤ (sig x).W := by
  have := sig_SC x; simp only [SC] at this; omega

theorem K_erase {p : ℕ} {s : Multiset ℕ} (hp : p ∈ s) :
    (msum s).K = (sig p).K + (msum (s.erase p)).K := by
  conv_lhs => rw [← Multiset.cons_erase hp]
  simp

theorem pick2 {p q : ℕ} {s : Multiset ℕ} (hp : p ∈ s) (hq : q ∈ s.erase p) :
    ∃ t, s = q ::ₘ p ::ₘ t := by
  obtain ⟨t, ht⟩ := split_mem hq
  refine ⟨t, ?_⟩
  rw [← Multiset.cons_erase hp, ht, Multiset.cons_swap]

/-- At odd virtual weight with no heap of peak `W + 2`, every peak is at most `W`. -/
theorem all_le (s : Multiset ℕ) (hE : (msum s).E ≤ (msum s).W + 2)
    (hex : ¬ ∃ q ∈ s, (sig q).K = 1 ∧ (sig q).E = (msum s).W + 2)
    (hW : (msum s).W % 2 = 1) : ∀ x ∈ s, (sig x).E ≤ (msum s).W := by
  intro x hx
  have h1 := E_le_msum hx
  have h2 := sig_K_le x
  by_cases hxk : (sig x).K = 1
  · have h3 := sig_bad hxk
    have : (sig x).E ≠ (msum s).W + 2 := fun h => hex ⟨x, hx, hxk, h⟩
    omega
  · omega

/-- A virtual pile whose decrement keeps at least two virtual piles. -/
theorem choose_q (s : Multiset ℕ) (hK : 2 ≤ (msum s).K) (hW : (msum s).W % 2 = 1) :
    ∃ q ∈ s, (sig q).K = 1 ∧ (2 ≤ (sig q).W ∨ 2 ≤ (msum (s.erase q)).K) := by
  by_cases hex2 : ∃ q ∈ s, 2 ≤ (sig q).W
  · obtain ⟨q, hq, hw⟩ := hex2
    have := sig_SC q
    simp only [SC] at this
    exact ⟨q, hq, by omega, Or.inl hw⟩
  · push Not at hex2
    have hWK := W_le_K s (fun x hx => by have := hex2 x hx; omega)
    have hI := Inv_msum s
    simp only [Inv, IN] at hI
    obtain ⟨q, hq, qk, -⟩ := argmax s (by omega)
    refine ⟨q, hq, qk, Or.inr ?_⟩
    have := K_erase hq
    omega

/-! ## The P/N rule is closed under single heap moves -/

/-- No move from a formula-P position reaches a formula-P position. -/
theorem HA (h : ℕ) (r : Multiset ℕ) (C : Sm) (hP : isP (msum (h ::ₘ r))) (hC : Opt h C) :
    ¬ isP (msum r + C) := by
  rw [msum_cons, add_comm] at hP
  have hR := Inv_msum r
  rcases hC with ⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    simpa using HA1 _ k hR hP
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    simpa using HA2 _ k hR hP
  · exact HA3 _ a b hR hP

/-- From a formula-N position with at least one token there is a move to a formula-P position. -/
theorem HB (s : Multiset ℕ) (hN : ¬ isP (msum s)) (hS : (msum s).S ≠ 0) :
    ∃ h r C, s = h ::ₘ r ∧ Opt h C ∧ isP (msum r + C) := by
  have hI := Inv_msum s
  have hN2 : ¬ P2 (msum s) := fun h => hN (isP_of_P2 h)
  have hN3 : ¬ P3 (msum s) := fun h => hN (isP_of_P3 h)
  simp only [Inv, IN] at hI
  simp only [P2, P3] at hN2 hN3
  by_cases hpar : (msum s).S % 2 = 0
  · by_cases hK0 : (msum s).K = 0
    · obtain ⟨h, hm, h0⟩ := exists_nonzero s hS
      obtain ⟨r, rfl⟩ := split_mem hm
      have hk := sig_K_le h
      rw [msum_cons'] at hK0 hpar
      simp only [Sm.add_K] at hK0
      obtain ⟨C, hC, hPC⟩ := HB_E1 (msum r) h (by omega) (by omega) h0 hpar
      exact ⟨h, r, C, rfl, hC, hPC⟩
    by_cases hK1 : (msum s).K = 1
    · obtain ⟨h, hm, hk, -⟩ := argmax s hK0
      obtain ⟨r, rfl⟩ := split_mem hm
      rw [msum_cons'] at hK1 hpar hN
      simp only [Sm.add_K] at hK1
      obtain ⟨C, hC, hPC⟩ := HB_E2 (msum r) h (Inv_msum r) (by omega) hk hpar hN
      exact ⟨h, r, C, rfl, hC, hPC⟩
    by_cases hW : (msum s).W % 2 = 0
    · obtain ⟨p, hp, pk, pe⟩ := argmax s hK0
      have hE : (msum s).W + 3 ≤ (msum s).E := by omega
      have pb := sig_bad pk
      by_cases hbig : (msum s).W + 5 ≤ (sig p).E
      · obtain ⟨r, rfl⟩ := split_mem hp
        rw [msum_cons'] at hpar hK0 hK1 hW hbig
        refine ⟨p, r, _, rfl, opt2 pb.1,
          isP_of_P2 (HB_E3a (msum r) p (Inv_msum r) hpar ?_ hW hbig)⟩
        simp only [Sm.add_K] at hK0 hK1 ⊢; omega
      · have hKr : (msum (s.erase p)).K ≠ 0 := by have := K_erase hp; omega
        obtain ⟨q, hq, qk, -⟩ := argmax _ hKr
        obtain ⟨t, rfl⟩ := pick2 hp hq
        rw [msum_cons_swap] at hpar hW pe hE hbig hI
        refine ⟨q, p ::ₘ t, _, rfl, opt2 (sig_bad qk).1, ?_⟩
        rw [msum_cons, add_comm (sig p)]
        exact isP_of_P2 (HB_E3b (msum t) p q (Inv_msum t) hpar hW qk (by omega))
    · have hE : (msum s).E ≤ (msum s).W + 2 := by omega
      by_cases hex : ∃ p ∈ s, (sig p).K = 1 ∧ (sig p).E = (msum s).W + 2
      · obtain ⟨p, hp, pk, pe⟩ := hex
        obtain ⟨r, rfl⟩ := split_mem hp
        rw [msum_cons'] at hpar hK0 hK1 hW pe
        refine ⟨p, r, _, rfl, opt2 (sig_bad pk).1,
          isP_of_P3 (HB_E4a (msum r) p (Inv_msum r) hpar ?_ (by omega) pk pe)⟩
        simp only [Sm.add_K] at hK0 hK1 ⊢; omega
      · have hall := all_le s hE hex (by omega)
        obtain ⟨q, hq, qk, hc⟩ := choose_q s (by omega) (by omega)
        have hRE : (msum (s.erase q)).E ≤ (msum s).W :=
          E_bound _ _ (fun x hx => hall x (Multiset.mem_of_mem_erase hx))
        have hqE := hall q hq
        obtain ⟨r, rfl⟩ := split_mem hq
        rw [Multiset.erase_cons_head] at hc hRE
        rw [msum_cons'] at hpar hW hRE hqE
        exact ⟨q, r, _, rfl, opt2 (sig_bad qk).1,
          isP_of_P3 (HB_E4b (msum r) q (Inv_msum r) hpar (by omega) qk hRE hqE hc)⟩
  · have hpar' : (msum s).S % 2 = 1 := by omega
    have hK0 : (msum s).K ≠ 0 := by
      intro h; exact hN (by simp only [isP, PN]; omega)
    by_cases href : refP (msum s)
    · by_cases hg : ∃ g ∈ s, g = 1 ∨ g = 5
      · obtain ⟨g, hg, hg15⟩ := hg
        obtain ⟨r, rfl⟩ := split_mem hg
        rw [msum_cons'] at hpar' href
        exact ⟨g, r, _, rfl, opt1 (by omega), HB_O1a (msum r) g hg15 hpar' href⟩
      · push Not at hg
        obtain ⟨h, hm, hodd⟩ := exists_odd s hpar'
        have hk : (sig h).K = 1 := by
          have := sig_SC h; have := hg h hm; simp only [SC] at *; omega
        have hb := sig_bad hk
        have hle : (sig h).E ≤ (msum s).E := E_le_msum hm
        obtain ⟨r, rfl⟩ := split_mem hm
        rw [msum_cons'] at hpar' href hle
        by_cases hx : (msum r + sig h).W % 2 = 0 ∧ (sig h).E = (msum r + sig h).W + 1
        · have hK2 : 2 ≤ (msum r + sig h).K := by simp only [refP] at href; omega
          have hE : (msum r + sig h).E ≤ (msum r + sig h).W + 1 := by
            simp only [refP] at href; omega
          obtain ⟨h4, hP3⟩ := HB_O1c (msum r) h (Inv_msum r) hodd hk hpar' hK2 hE hx.1 hx.2
          exact ⟨h, r, _, rfl, opt3 1 (h - 4) (by omega), isP_of_P3 hP3⟩
        · have hc : (msum r + sig h).W % 2 = 1 ∨ (sig h).E + 1 ≤ (msum r + sig h).W := by
            simp only [refP] at href; omega
          exact ⟨h, r, _, rfl, opt1 (by omega), HB_O1b (msum r) h (Inv_msum r) hodd hk hpar' href hc⟩
    · by_cases hK1 : (msum s).K = 1
      · obtain ⟨h, hm, hk, -⟩ := argmax s hK0
        obtain ⟨r, rfl⟩ := split_mem hm
        rw [msum_cons'] at hK1 hpar' href
        simp only [Sm.add_K] at hK1
        obtain ⟨C, hC, hPC⟩ := HB_O4 (msum r) h (Inv_msum r) (by omega) hk hpar' href
        exact ⟨h, r, C, rfl, hC, hPC⟩
      by_cases hW : (msum s).W % 2 = 0
      · have hE : (msum s).W + 3 ≤ (msum s).E := by simp only [refP] at href; omega
        obtain ⟨p, hp, pk, pe⟩ := argmax s hK0
        have hKr : (msum (s.erase p)).K ≠ 0 := by have := K_erase hp; omega
        obtain ⟨q, hq, qk, -⟩ := argmax _ hKr
        obtain ⟨t, rfl⟩ := pick2 hp hq
        rw [msum_cons_swap] at hpar' hW pe hE
        have key := HB_O2 (msum t) p q (Inv_msum t) hpar' hW qk (by omega)
        have qb := sig_bad qk
        rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
        · refine ⟨q, p ::ₘ t, _, rfl, opt1 (by omega), ?_⟩
          rw [msum_cons, add_comm (sig p)]; exact isP_of_P2 (key.1 hq2)
        · obtain ⟨h3, hP⟩ := key.2 hq2
          refine ⟨q, p ::ₘ t, _, rfl, opt3 (q - 3) 0 (by omega), ?_⟩
          rw [msum_cons, add_comm (sig p)]; exact isP_of_P2 hP
      · have hE : (msum s).E ≤ (msum s).W + 2 := by simp only [refP] at href; omega
        by_cases hex : ∃ q ∈ s, (sig q).K = 1 ∧ (sig q).E = (msum s).W + 2
        · obtain ⟨q, hq, qk, qe⟩ := hex
          obtain ⟨r, rfl⟩ := split_mem hq
          rw [msum_cons'] at hpar' hW qe hK0 hK1
          have hK2 : 2 ≤ (msum r + sig q).K := by
            simp only [Sm.add_K] at hK0 hK1 ⊢; omega
          have key := HB_O3ab (msum r) q (Inv_msum r) hpar' (by omega) hK2 qk qe
          have qb := sig_bad qk
          rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
          · exact ⟨q, r, _, rfl, opt1 (by omega), isP_of_P3 (key.2 hq2)⟩
          · exact ⟨q, r, _, rfl, opt1 (by omega), isP_of_P2 (key.1 hq2)⟩
        · have hall := all_le s hE hex (by omega)
          obtain ⟨q, hq, qk, hc⟩ := choose_q s (by omega) (by omega)
          have hRE : (msum (s.erase q)).E ≤ (msum s).W :=
            E_bound _ _ (fun x hx => hall x (Multiset.mem_of_mem_erase hx))
          have hqE := hall q hq
          obtain ⟨r, rfl⟩ := split_mem hq
          rw [Multiset.erase_cons_head] at hc hRE
          rw [msum_cons'] at hpar' hW hRE hqE
          have key := HB_O3c (msum r) q (Inv_msum r) hpar' (by omega) qk hRE hqE hc
          have qb := sig_bad qk
          rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
          · exact ⟨q, r, _, rfl, opt1 (by omega), isP_of_P3 (key.1 hq2)⟩
          · obtain ⟨h3, hP⟩ := key.2 hq2
            exact ⟨q, r, _, rfl, opt3 (q - 3) 0 (by omega), isP_of_P3 hP⟩

end MisereDominationGame
