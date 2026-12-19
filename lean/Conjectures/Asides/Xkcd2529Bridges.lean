import Conjectures.Asides.Xkcd2529Risk

/-! # Strict half-space walks and bridges -/

namespace MarbleWalk
open Finset Filter Topology
open scoped Classical
noncomputable section

theorem SAW.has_origin {n : ℕ} {w : Path} (h : SAW n w) : origin ∈ w := by
  conv => lhs; rw [← h.recover]
  simp

theorem SAW.has_tip {n : ℕ} {w : Path} (h : SAW n w) : tip w ∈ w := by
  obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp h.first
  conv => lhs; rw [ht]
  exact List.mem_cons_self

theorem SAW.high {n : ℕ} {w : Path} (h : SAW n w) (p : Point) (hp : p ∈ w) :
    p.2 ≤ n := by have := h.diamond p hp; omega

theorem SAW.tip_ne {n : ℕ} {w : Path} (h : SAW n w) (hn : 0 < n) : tip w ≠ origin := by
  intro he
  apply h.no_origin
  rw [← he]
  cases w with
  | nil => have := h.1; simp at this
  | cons x t =>
    cases t with
    | nil => have := h.1; simp at this; omega
    | cons => exact List.mem_cons_self

theorem join_tip {m : ℕ} {b : Path} (a : Path) (hb : SAW m b) :
    tip (join a b) = tip a + tip b := by
  cases b with
  | nil => have := hb.1; simp at this
  | cons x t =>
    cases t with
    | nil =>
      have hx : x = origin := hb.2.1
      simp [join,shift,hx,tip,origin_zero]
    | cons => rfl

theorem mem_join {m : ℕ} {b : Path} (a : Path) (hb : SAW m b) {p : Point} :
    p ∈ join a b → p ∈ a ∨ ∃ q ∈ b, q ≠ origin ∧ tip a + q = p := by
  intro hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨q,hq,e⟩ := shift_mem.mp hp
    have hq' : q ∈ b := by rw [← hb.recover]; exact List.mem_append_left _ hq
    exact Or.inr ⟨q,hq',fun e => hb.no_origin (e ▸ hq),e⟩
  · exact Or.inl hp

namespace Bridges

def Half (w : Path) := ∀ p ∈ w, p ≠ origin → 0 < p.2
def Bridge (w : Path) := Half w ∧ ∀ p ∈ w, p.2 ≤ (tip w).2
def bridges (n : ℕ) := (space n).filter Bridge

variable {n m : ℕ} {a b : Path}

theorem Half.nonneg (h : Half a) {p : Point} (hp : p ∈ a) : 0 ≤ p.2 := by
  by_cases e : p = origin
  · subst p; exact le_rfl
  · exact (h p hp e).le

theorem bridge_join (ha : SAW n a) (hb : SAW m b) (h₁ : Bridge a) (h₂ : Bridge b) :
    SAW (n+m) (join a b) ∧ Bridge (join a b) := by
  have h₀ := h₁.1.nonneg ha.has_tip
  have h₃ := h₂.1.nonneg hb.has_tip
  refine ⟨(join_saw_iff ha hb).mpr ?_,?_,?_⟩
  · intro p hp hin
    obtain ⟨q,hq,rfl⟩ := shift_mem.mp hp
    have hq' : q ∈ b := by rw [← hb.recover]; exact List.mem_append_left _ hq
    have hq₁ := h₂.1 q hq' (fun e => hb.no_origin (e ▸ hq))
    have hq₂ := h₁.2 _ hin
    rw [Prod.snd_add] at hq₂
    omega
  · intro p hp ne
    rcases mem_join a hb hp with h|⟨q,hq,hne,rfl⟩
    · exact h₁.1 p h ne
    · rw [Prod.snd_add]
      exact add_pos_of_nonneg_of_pos h₀ (h₂.1 _ hq hne)
  · intro p hp
    rw [join_tip a hb,Prod.snd_add]
    rcases mem_join a hb hp with h|⟨q,hq,_,rfl⟩
    · exact (h₁.2 _ h).trans (le_add_of_nonneg_right h₃)
    · rw [Prod.snd_add]
      exact add_le_add le_rfl (h₂.2 _ hq)

theorem mult (n m : ℕ) : (bridges n).card * (bridges m).card ≤ (bridges (n+m)).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => join p.1 p.2) ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    obtain ⟨h,h'⟩ := bridge_join (mem_space.mp ha) (mem_space.mp hb) h₁ h₂
    exact mem_filter.mpr ⟨mem_space.mpr h,h'⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq e
    have h := join_injective (mem_space.mp (mem_filter.mp (mem_product.mp hp).2).1)
      (mem_space.mp (mem_filter.mp (mem_product.mp hq).2).1) e
    exact Prod.ext h.1 h.2

theorem power (n j : ℕ) : (bridges n).card ^ j ≤ (space (n*j)).card := by
  have h : (bridges n).card ^ j ≤ (bridges (n*j)).card := by
    induction j with
    | zero =>
      rw [pow_zero,Nat.mul_zero]
      apply card_pos.mpr
      refine ⟨[origin],mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp [walks]),?_⟩⟩
      simp [Bridge,Half,tip]
    | succ j ih =>
      rw [pow_succ,Nat.mul_succ]
      exact (Nat.mul_le_mul_right _ ih).trans (mult _ _)
  exact h.trans (card_filter_le _ _)

theorem bridge_bound (n : ℕ) : ((bridges n).card:ℝ) ≤ Real.exp (n*Real.log μ) := by
  by_cases hn : n = 0
  · subst n
    have e : (bridges 0).card ≤ 1 := (card_filter_le _ _).trans_eq (space_card 0)
    simpa using (show ((bridges 0).card:ℝ) ≤ 1 by exact_mod_cast e)
  by_cases hb : 0 < (bridges n).card
  · have h₁ : (0:ℝ) < (bridges n).card := by exact_mod_cast hb
    rw [← Real.log_le_iff_le_exp h₁]
    have h₂ : Tendsto (fun j : ℕ => n*j) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)) tendsto_id
    apply ge_of_tendsto ((log_growth.comp h₂).const_mul (n:ℝ))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have e := Real.log_le_log (pow_pos h₁ j)
      (show ((bridges n).card : ℝ)^j ≤ (space (n*j)).card by exact_mod_cast power n j)
    rw [Real.log_pow] at e
    dsimp only [Function.comp_def,logCount]
    rw [Nat.cast_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n) using 1
    ring
  · rw [Nat.eq_zero_of_not_pos hb,Nat.cast_zero]
    exact (Real.exp_pos _).le

end Bridges
end
end MarbleWalk
