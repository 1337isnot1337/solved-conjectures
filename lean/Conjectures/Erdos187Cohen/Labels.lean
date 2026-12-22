import Conjectures.Erdos187Cohen.KeyWords

/-!
# The label of one level
-/

namespace Erdos187Cohen

open Finset

/-- Values of a level label. -/
abbrev Lab := (ℕ → ℤ) × ℤ × (ℕ → ℤ)

namespace Lv

variable {V : Lv}

/-- The level label: fine arc indices, an extra index on the last circle and the refined
indices near the cuts. -/
noncomputable def lab (V : Lv) (n : ℤ) : Lab :=
  (fun r => if r ∈ Icc 1 V.D then V.z r n % (V.M * (2 * V.H) : ℕ) else 0,
    V.z V.D n % (V.L * (2 * V.H) : ℕ),
    fun r => if r ∈ Icc 1 V.D then fl V.H (V.s r n) else 0)

/-- The label relative to a base point. -/
noncomputable def rel (V : Lv) (a n : ℤ) : Lab :=
  (fun r => if r ∈ Icc 1 V.D then (V.z r n - V.z r a) % (V.M * (2 * V.H) : ℕ) else 0,
    (V.z V.D n - V.z V.D a) % (V.L * (2 * V.H) : ℕ),
    fun r => if r ∈ Icc 1 V.D then fl V.H (V.s r n) else 0)

/-- Recover a label from one label of the word and the relative labels. -/
noncomputable def dec (V : Lv) (x ρ₁ ρ : Lab) : Lab :=
  (fun r => if r ∈ Icc 1 V.D then (x.1 r - ρ₁.1 r + ρ.1 r) % (V.M * (2 * V.H) : ℕ) else 0,
    (x.2.1 - ρ₁.2.1 + ρ.2.1) % (V.L * (2 * V.H) : ℕ), ρ.2.2)

theorem emod_dec (x y a N : ℤ) : y % N = (x % N - (x - a) % N + (y - a) % N) % N := by
  have h1 : x % N - (x - a) % N + (y - a) % N ≡ x - (x - a) + (y - a) [ZMOD N] :=
    Int.ModEq.add (Int.ModEq.sub (Int.mod_modEq _ _) (Int.mod_modEq _ _)) (Int.mod_modEq _ _)
  have h2 : x - (x - a) + (y - a) = y := by ring
  rw [h2] at h1
  exact h1.symm

theorem lab_eq_dec (V : Lv) (a n n' : ℤ) :
    V.lab n' = V.dec (V.lab n) (V.rel a n) (V.rel a n') := by
  unfold lab rel dec
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext r
    by_cases hr : r ∈ Icc 1 V.D
    · simp only [hr, ite_true]; exact emod_dec _ _ _ _
    · simp only [hr, ite_false]
  · exact emod_dec _ _ _ _

theorem rel_eq_iff (V : Lv) (a n n' : ℤ) : V.rel a n = V.rel a n' ↔ V.lab n = V.lab n' := by
  constructor
  · intro h
    rw [lab_eq_dec V a n n', ← h, ← lab_eq_dec]
  · intro h
    unfold lab at h
    unfold rel
    obtain ⟨h1, h2, h3⟩ := Prod.ext_iff.1 h |>.imp id Prod.ext_iff.1
    refine Prod.ext ?_ (Prod.ext ?_ h3)
    · funext r
      have := congrFun h1 r
      by_cases hr : r ∈ Icc 1 V.D
      · simp only [hr, ite_true] at this ⊢; exact Int.ModEq.sub_right _ this
      · simp only [hr, ite_false]
    · exact Int.ModEq.sub_right _ h2

theorem lab_congr {n n' : ℤ} (h : n / (V.B : ℤ) = n' / (V.B : ℤ)) : V.lab n = V.lab n' := by
  have hz : ∀ r, V.z r n = V.z r n' := fun r => by rw [z_eq, z_eq, h]
  have hs : ∀ r, V.s r n = V.s r n' := fun r => by unfold s; rw [h]
  unfold lab
  simp only [hz, hs]

theorem key_congr {n n' : ℤ} (h : n / (V.B : ℤ) = n' / (V.B : ℤ)) : V.key n = V.key n' := by
  have hz : ∀ r, V.z r n = V.z r n' := fun r => by rw [z_eq, z_eq, h]
  have hy : ∀ r, V.y r n = V.y r n' := fun r => by unfold y wind; rw [h, hz]
  have hb : V.box n = V.box n' := by funext r; simp only [box, hz]
  unfold key nrm
  simp only [hb, hy]

theorem short_of_return (h : V.Ok) {a d : ℤ} {k t₀ g : ℕ} (hg : 0 < g) (hgk : t₀ + g < k)
    (hM : g ∣ V.M)
    (hret : V.lab (a + ((t₀ + g : ℕ) : ℤ) * d) = V.lab (a + (t₀ : ℤ) * d)) : V.Short a d k := by
  refine ⟨fun r hr => ?_, t₀, g, hg, hgk, fun r hr => ?_⟩
  · have := congrFun (congrArg Prod.fst hret) r
    simp only [lab, hr, ite_true] at this
    exact slow_of_return h a d hg hM this
  · have := congrFun (congrArg (fun x : Lab => x.2.2) hret) r
    simpa only [lab, hr, ite_true] using this

theorem slowTop_of_return (h : V.Ok) {a d : ℤ} {t₀ g : ℕ} (hg : 0 < g) (hL : g ∣ V.L)
    (hret : V.lab (a + ((t₀ + g : ℕ) : ℤ) * d) = V.lab (a + (t₀ : ℤ) * d)) :
    V.SlowR V.D d :=
  slow_of_return h a d hg hL (congrArg (fun x : Lab => x.2.1) hret)

theorem refined_all (h : V.Ok) {k κ ζ π : ℕ} (hk : k = 2 ^ κ)
    (hπ : V.H * (V.S * V.q ^ V.D) ≤ 2 ^ π) (hζ : 2 * V.H * π + 1 ≤ 2 ^ ζ) :
    Bd {w : ℕ → Fin k → ℤ | ∃ a d : ℤ, w = fun r (t : Fin k) =>
      if r ∈ Icc 1 V.D then fl V.H (V.s r (a + ((t : ℕ) : ℤ) * d)) else 0}
      (V.D * (9 * κ + 3 * ζ + 15)) := by
  classical
  have h1 := Bd.pi (Icc 1 V.D) (fun r => {v : Fin k → ℤ | ∃ a d : ℤ, ∀ t, v t =
      fl V.H (V.s r (a + ((t : ℕ) : ℤ) * d))})
    (fun _ => 9 * κ + 3 * ζ + 15) (fun _ => 0) (by
      intro r hr
      refine refined_words h hk r (le_trans ?_ hπ) hζ
      gcongr
      · exact h.q.le
      · exact (mem_Icc.1 hr).2)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at h1
  refine h1.mono ?_ le_rfl
  rintro w ⟨a, d, rfl⟩
  refine ⟨fun r hr => ⟨a, d, fun t => ?_⟩, fun r hr => ?_⟩
  · simp only [hr, ite_true]
  · funext t; simp only [hr, ite_false]; rfl

/-- Assemble a word of labels from its coordinates. -/
def asm {k : ℕ} (p : (ℕ → Fin k → ℤ) × ((Fin k → ℤ) × (ℕ → Fin k → ℤ))) (t : Fin k) : Lab :=
  (fun r => p.1 r t, p.2.1 t, fun r => p.2.2 r t)

/-- Words of relative labels on progressions with a return. -/
theorem rel_bd (h : V.Ok) {k κ ζ π : ℕ} (hk : k = 2 ^ κ)
    (hπ : V.H * (V.S * V.q ^ V.D) ≤ 2 ^ π) (hζ : 2 * V.H * π + 1 ≤ 2 ^ ζ) :
    Bd {w : Fin k → Lab | ∃ (a d : ℤ) (t₀ g : ℕ), 0 < g ∧ t₀ + g < k ∧
      V.lab (a + ((t₀ + g : ℕ) : ℤ) * d) = V.lab (a + (t₀ : ℤ) * d) ∧
      w = fun t : Fin k => V.rel a (a + ((t : ℕ) : ℤ) * d)}
      (V.D * (8 * κ + 9) + ((8 * κ + 9) + V.D * (9 * κ + 3 * ζ + 15))) := by
  classical
  have hB := h.B; have hS := h.S; have hq := h.q; have hH := h.H
  have h1 := Bd.pi (Icc 1 V.D) (fun r => {v : Fin k → ℤ | ∃ (a d : ℤ) (t₀ g : ℕ), 0 < g ∧
      t₀ + g < k ∧ (a + ((t₀ + g : ℕ) : ℤ) * d) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ) %
        ((V.M * (2 * V.H) : ℕ) : ℤ) = (a + (t₀ : ℤ) * d) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ) %
        ((V.M * (2 * V.H) : ℕ) : ℤ) ∧
      ∀ t, v t = ((a + ((t : ℕ) : ℤ) * d) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ) -
        a / ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ)) % ((V.M * (2 * V.H) : ℕ) : ℤ)})
    (fun _ => 8 * κ + 9) (fun _ => 0) (fun r _ => rel_words hk (by positivity))
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at h1
  have h2 := rel_words (k := k) (κ := κ) (m := V.B * (V.S * V.q ^ V.D))
    (N := V.L * (2 * V.H)) hk (by positivity)
  refine (h1.prod (h2.prod (refined_all h hk hπ hζ))).code asm ?_
  rintro w ⟨a, d, t₀, g, hg, hgk, hret, rfl⟩
  refine ⟨(fun r t => (V.rel a (a + ((t : ℕ) : ℤ) * d)).1 r,
    (fun t => (V.rel a (a + ((t : ℕ) : ℤ) * d)).2.1,
      fun r t => (V.rel a (a + ((t : ℕ) : ℤ) * d)).2.2 r)), ⟨⟨fun r hr => ?_, fun r hr => ?_⟩,
        ⟨a, d, t₀, g, hg, hgk, ?_, fun t => rfl⟩, a, d, rfl⟩, rfl⟩
  · refine ⟨a, d, t₀, g, hg, hgk, ?_, fun t => ?_⟩
    · have := congrFun (congrArg Prod.fst hret) r
      simp only [lab, hr, ite_true] at this
      exact this
    · simp only [rel, hr, ite_true]; rfl
  · funext t; simp only [rel, hr, ite_false]; rfl
  · exact congrArg (fun x : Lab => x.2.1) hret

/-- All words of labels. -/
theorem lab_bd (h : V.Ok) {k κ ζ π μ l : ℕ} (hk : k = 2 ^ κ)
    (hπ : V.H * (V.S * V.q ^ V.D) ≤ 2 ^ π) (hζ : 2 * V.H * π + 1 ≤ 2 ^ ζ)
    (hμ : V.M * (2 * V.H) ≤ 2 ^ μ) (hl : V.L * (2 * V.H) ≤ 2 ^ l) :
    Bd {w : Fin k → Lab | ∃ a d : ℤ, w = fun t : Fin k => V.lab (a + ((t : ℕ) : ℤ) * d)}
      (V.D * ((2 * κ + μ + 3) * 3) + ((2 * κ + l + 3) * 3 + V.D * (9 * κ + 3 * ζ + 15))) := by
  classical
  have hB := h.B; have hS := h.S; have hq := h.q; have hH := h.H; have hM := h.M; have hL := h.L
  have h1 := Bd.pi (Icc 1 V.D) (fun r => {v : Fin k → ℤ | ∃ a d : ℤ, ∀ t, v t =
      (a + ((t : ℕ) : ℤ) * d) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ) %
        ((V.M * (2 * V.H) : ℕ) : ℤ)})
    (fun _ => (2 * κ + μ + 3) * 3) (fun _ => 0)
    (fun r _ => quot_words hk (by positivity) (by positivity) hμ)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at h1
  have h2 := quot_words (k := k) (κ := κ) (m := V.B * (V.S * V.q ^ V.D))
    (N := V.L * (2 * V.H)) hk (by positivity) (by positivity) hl
  refine (h1.prod (h2.prod (refined_all h hk hπ hζ))).code asm ?_
  rintro w ⟨a, d, rfl⟩
  refine ⟨(fun r t => (V.lab (a + ((t : ℕ) : ℤ) * d)).1 r,
    (fun t => (V.lab (a + ((t : ℕ) : ℤ) * d)).2.1,
      fun r t => (V.lab (a + ((t : ℕ) : ℤ) * d)).2.2 r)), ⟨⟨fun r hr => ?_, fun r hr => ?_⟩,
        ⟨a, d, fun t => rfl⟩, a, d, rfl⟩, rfl⟩
  · refine ⟨a, d, fun t => ?_⟩
    simp only [lab, hr, ite_true]; rfl
  · funext t; simp only [lab, hr, ite_false]; rfl

end Lv

end Erdos187Cohen
