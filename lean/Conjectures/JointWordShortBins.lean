import Conjectures.JointWordExposure

/-! Asymptotic invariance of the entire short profile. The same root can
appear several times, with different exponents. Each bin counts labels,
so dividing its value by the positive bin index gives the cycle count. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def ticket (p : Prop) : ℝ := if p then 1 else 0

theorem ticket_range (p : Prop) : ticket p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ticket
  split <;> simp

namespace Circuits

variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    (b : {z // target z = true}) {N : ℕ}
    (g : {z // target z = true} → Perm (Fin (N+1)))

/-- Generator tuples are sampled at degree N+1. -/
abbrev Inputs (target : A → Bool) (N : ℕ) := {z // target z = true} → Perm (Fin (N+1))

def variation (E : Inputs target N → Prop) :=
  switchMean fun a u v => |ticket (E (change a b u v)) - ticket (E a)|

def Robust (E : (N : ℕ) → Inputs target N → Prop) :=
  ∀ a : {z // target z = true}, Tendsto (fun N => variation a (E N)) atTop (𝓝 0)

def shortBins (len : I → ℕ) (e : J → I) (d : J → ℕ) (D : ℕ) (a : Inputs target N)
    (j : J) (k : Fin (D+1)) :=
  cycleProfile (walk ht a (e j) (len (e j)) ^ d j) k.val

omit [Fintype A] in
theorem Roots.keep_power (h : c.Roots len) (e : J → I) (hs : ∀ j, s.base (e j) = e j)
    (d : J → ℕ) (hd : ∀ j, 0 < d j) {D : ℕ} {u v : Fin (N+1)}
    (hh : exposure ht b g s len e d D u v < 1)
    (j : J) (x : Fin (N+1))
    (hx : cycleLength (walk ht g (e j) (len (e j)) ^ d j) x ≤ D) :
    cycleLength (walk ht (change g b u v) (e j) (len (e j)) ^ d j) x =
      cycleLength (walk ht g (e j) (len (e j)) ^ d j) x := by
  let : NeZero (len (e j)) := ⟨(h.pos _).ne'⟩
  have ha : twoHits ht b g s (e j) (len (e j)) (d j * D) u v < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun y =>
      twoHits ht b g s (e y) (len (e y)) (d y * D) u v)
      (fun _ _ => add_nonneg (hitSum_nonneg ..) (hitSum_nonneg ..)) (mem_univ j)) hh
  rw [length_power _ _ (hd j),length_power _ _ (hd j),
    h.short_preserved ht b g (hs j) rfl ha x (short_power _ _ (hd j) hx)]

omit [Fintype A] in
theorem Roots.keep_bins (h : c.Roots len) (e : J → I) (hs : ∀ j, s.base (e j) = e j)
    (d : J → ℕ) (hd : ∀ j, 0 < d j) {D : ℕ} {u v : Fin (N+1)}
    (hh : exposure ht b g s len e d D u v < 1)
    (hr : exposure ht b (change g b u v) s len e d D u v < 1) :
    shortBins ht len e d D (change g b u v) = shortBins ht len e d D g := by
  funext j k
  unfold shortBins cycleProfile
  apply sum_congr rfl
  intro x _
  apply if_congr _ rfl rfl
  have hk : k.val ≤ D := Nat.le_of_lt_succ k.isLt
  constructor
  · intro hx
    have he := h.keep_power ht b (change g b u v) e hs d hd hr j x (hx.le.trans hk)
    rw [show change (change g b u v) b u v = g from change_twice b u v g] at he
    exact he.trans hx
  · intro hx
    exact (h.keep_power ht b g e hs d hd hh j x (hx.le.trans hk)).trans hx

/-- Events may vary with the degree, and the bound is uniform in them. -/
theorem Roots.robust_short (h : c.Roots len) (e : J → I) (hs : ∀ j, s.base (e j) = e j)
    (d : J → ℕ) (hd : ∀ j, 0 < d j) (D : ℕ) (E : ℕ → (J → Fin (D+1) → ℕ) → Prop) :
    Robust (fun N g => E N (shortBins ht len e d D g)) := by
  intro a
  let B (N : ℕ) (f : Inputs target N) (u v : Fin (N+1)) := exposure ht a f s len e d D u v
  have hl : Tendsto (fun N => switchMean (B N)) atTop (𝓝 0) :=
    h.exposure_limit ht a e hs d D
  have hu := hl.add hl
  rw [add_zero] at hu
  apply squeeze_zero _ _ hu
  · intro N
    exact switch_nonneg fun _ _ _ => abs_nonneg _
  intro N
  conv_rhs => rhs; rw [← switch_reverse a (B N)]
  rw [← switch_add]
  refine switch_mono fun f u v => ?_
  have h₁ : 0 ≤ B N f u v := exposure_nonneg ..
  have h₂ : 0 ≤ B N (change f a u v) u v := exposure_nonneg ..
  by_cases hx : B N f u v + B N (change f a u v) u v < 1
  · have he := h.keep_bins ht a f e hs d hd (D := D) (u := u) (v := v)
      ((le_add_of_nonneg_right h₂).trans_lt hx) ((le_add_of_nonneg_left h₁).trans_lt hx)
    simp only [he,sub_self,abs_zero]
    exact add_nonneg h₁ h₂
  have hb (p q : Prop) : |ticket p - ticket q| ≤ 1 := by
    obtain ⟨hp,hp'⟩ := ticket_range p
    obtain ⟨hq,hq'⟩ := ticket_range q
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact (hb _ _).trans (le_of_not_gt hx)
end Circuits

end
end FerayNonpower.Joint
