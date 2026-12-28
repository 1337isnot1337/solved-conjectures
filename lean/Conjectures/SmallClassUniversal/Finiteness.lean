import Conjectures.SmallClassUniversal.Basic

/-!
# Finitely many balls in graphs of bounded degree, and balls without roots

In a class of graphs of maximum degree at most `d` there are finitely many ball types of every
radius (`finite_ballType`).  Counting balls without their roots changes the count by a factor of at
most `(d+1)^r` (`ballCountLE_of_unrooted` and `UnrootedCountLE.of_rooted`).
-/

namespace SmallClassUniversal

open Set

variable {𝒢 : Set Gph}

/-- The ball of radius `r` in a graph of maximum degree at most `d` can be numbered. -/
theorem exists_numbering {V : Type} {G : SimpleGraph V} {d : ℕ} (hG : MaxDegLE G d) (v : V)
    (r : ℕ) : ∃ e : V → Fin ((d + 1) ^ r), InjOn e (ball G v r) := by
  have h1 := encard_ball_le hG v r
  have : Nonempty (Fin ((d + 1) ^ r)) := ⟨⟨0, pow_pos d.succ_pos r⟩⟩
  obtain ⟨e, -, he⟩ := (finite_of_encard_le_coe h1).exists_injOn_of_encard_le
    (t := (univ : Set (Fin ((d + 1) ^ r)))) (by simpa using h1)
  exact ⟨e, he⟩

/-- A class of graphs of bounded degree has finitely many ball types of every radius. -/
theorem finite_ballType {d : ℕ} (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph d) (r : ℕ) :
    Finite (BallType 𝒢 r) := by
  choose e he using fun p : Point 𝒢 => exists_numbering (hd _ p.1.2) p.2 r
  let c : Point 𝒢 → Fin ((d + 1) ^ r) × Set (Fin ((d + 1) ^ r)) ×
      Set (Fin ((d + 1) ^ r) × Fin ((d + 1) ^ r)) := fun p =>
    (e p p.2, e p '' ball p.1.1.graph p.2 r, {x | ∃ a ∈ ball p.1.1.graph p.2 r,
      ∃ b ∈ ball p.1.1.graph p.2 r, x = (e p a, e p b) ∧ p.1.1.graph.Adj a b})
  refine (ballCountLE_of_code (r := r) c fun p q hpq => ?_).1
  have h1 : e p p.2 = e q q.2 := congrArg Prod.fst hpq
  have h2 : e p '' ball p.1.1.graph p.2 r = e q '' ball q.1.1.graph q.2 r :=
    congrArg (fun x => x.2.1) hpq
  have h3 : ∀ x, _ ↔ _ := fun x => Set.ext_iff.1 (congrArg (fun x => x.2.2) hpq) x
  have h4 : ∀ a, ∃ b, a ∈ ball p.1.1.graph p.2 r → b ∈ ball q.1.1.graph q.2 r ∧ e q b = e p a := by
    intro a
    by_cases ha : a ∈ ball p.1.1.graph p.2 r
    · obtain ⟨b, hb, hab⟩ := h2 ▸ mem_image_of_mem (e p) ha
      exact ⟨b, fun _ => ⟨hb, hab⟩⟩
    · exact ⟨q.2, fun h => absurd h ha⟩
  choose φ hφ using h4
  refine rootedBallIso_iff.2 ⟨φ, ?_, fun a ha => (hφ a ha).1, ?_, ?_, ?_⟩
  · have := hφ p.2 (mem_ball_self _ _ _)
    exact he q this.1 (mem_ball_self _ _ _) (this.2.trans h1)
  · intro a ha b hb hab
    exact he p ha hb (by rw [← (hφ a ha).2, ← (hφ b hb).2, hab])
  · intro b hb
    obtain ⟨a, ha, hab⟩ := h2.symm ▸ mem_image_of_mem (e q) hb
    exact ⟨a, ha, he q (hφ a ha).1 hb ((hφ a ha).2.trans hab)⟩
  · intro a ha b hb
    have h5 := h3 (e p a, e p b)
    have h6 : (e p a, e p b) = (e q (φ a), e q (φ b)) := by rw [(hφ a ha).2, (hφ b hb).2]
    constructor
    · intro h
      obtain ⟨a', ha', b', hb', hab, h'⟩ := h5.2 ⟨φ a, (hφ a ha).1, φ b, (hφ b hb).1, h6, h⟩
      rwa [he p ha ha' (congrArg Prod.fst hab), he p hb hb' (congrArg Prod.snd hab)]
    · intro h
      obtain ⟨a', ha', b', hb', hab, h'⟩ := h5.1 ⟨a, ha, b, hb, rfl, h⟩
      rw [h6] at hab
      rwa [he q (hφ a ha).1 ha' (congrArg Prod.fst hab),
        he q (hφ b hb).1 hb' (congrArg Prod.snd hab)]

/-- Two vertices are equivalent if their balls of radius `r` are isomorphic as graphs without
roots. -/
def unrootedSetoid (𝒢 : Set Gph) (r : ℕ) : Setoid (Point 𝒢) where
  r p q := Nonempty (p.1.1.graph.induce (ball p.1.1.graph p.2 r) ≃g
    q.1.1.graph.induce (ball q.1.1.graph q.2 r))
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

/-- There are finitely many isomorphism types of balls of radius `r` without roots, and at most
`x`. -/
def UnrootedCountLE (𝒢 : Set Gph) (r : ℕ) (x : ℝ) : Prop :=
  Finite (Quotient (unrootedSetoid 𝒢 r)) ∧ (Nat.card (Quotient (unrootedSetoid 𝒢 r)) : ℝ) ≤ x

/-- There are at most as many balls without roots as rooted balls. -/
theorem UnrootedCountLE.of_rooted {r : ℕ} {x : ℝ} (h : BallCountLE 𝒢 r x) :
    UnrootedCountLE 𝒢 r x := by
  let f : BallType 𝒢 r → Quotient (unrootedSetoid 𝒢 r) :=
    Quotient.map' (s₁ := ballSetoid 𝒢 r) (s₂ := unrootedSetoid 𝒢 r) id fun _ _ ⟨φ, _⟩ => ⟨φ⟩
  have hf : Function.Surjective f := by
    intro y
    induction y using Quotient.inductionOn with
    | h p => exact ⟨Quotient.mk (ballSetoid 𝒢 r) p, rfl⟩
  have := h.1
  exact ⟨Finite.of_surjective f hf,
    le_trans (by exact_mod_cast Nat.card_le_card_of_surjective f hf) h.2⟩

/-- If the members have maximum degree at most `d`, there are at most `(d+1)^r` times as many rooted
balls of radius `r` as balls without roots. -/
theorem ballCountLE_of_unrooted {d : ℕ} (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph d) {r : ℕ} {x : ℝ}
    (h : UnrootedCountLE 𝒢 r x) : BallCountLE 𝒢 r ((d + 1) ^ r * x) := by
  have := h.1
  choose e he using fun p : Point 𝒢 => exists_numbering (hd _ p.1.2) p.2 r
  have hψ : ∀ p : Point 𝒢, Nonempty (p.1.1.graph.induce (ball p.1.1.graph p.2 r) ≃g
      (Quotient.out (Quotient.mk (unrootedSetoid 𝒢 r) p)).1.1.graph.induce
        (ball (Quotient.out (Quotient.mk (unrootedSetoid 𝒢 r) p)).1.1.graph
          (Quotient.out (Quotient.mk (unrootedSetoid 𝒢 r) p)).2 r)) := fun p =>
    (unrootedSetoid 𝒢 r).symm (Quotient.mk_out (s := unrootedSetoid 𝒢 r) p)
  let ψ := fun p => (hψ p).some
  have h1 := ballCountLE_of_code (r := r) (K := Fin ((d + 1) ^ r) × Quotient (unrootedSetoid 𝒢 r))
    (fun p => (e (Quotient.out (Quotient.mk (unrootedSetoid 𝒢 r) p)) (ψ p ⟨p.2, mem_ball_self _ _ _⟩), Quotient.mk (unrootedSetoid 𝒢 r) p)) (by
      intro p q hpq
      have h2 : Quotient.mk (unrootedSetoid 𝒢 r) p = Quotient.mk (unrootedSetoid 𝒢 r) q :=
        congrArg Prod.snd hpq
      have h3 := congrArg Prod.fst hpq
      simp only at h3
      revert h3
      generalize ψ p = α
      generalize ψ q = β
      revert α β
      rw [h2]
      intro α β h3
      have h4 : α ⟨p.2, mem_ball_self _ _ _⟩ = β ⟨q.2, mem_ball_self _ _ _⟩ :=
        Subtype.ext (he _ (α _).2 (β _).2 h3)
      refine ⟨α.trans β.symm, ?_⟩
      change β.symm (α _) = _
      rw [h4]
      exact β.symm_apply_apply _)
  refine h1.mono ?_
  rw [Nat.card_prod, Nat.card_fin]
  push_cast
  exact mul_le_mul_of_nonneg_left h.2 (pow_nonneg (add_nonneg (Nat.cast_nonneg d) zero_le_one) r)

end SmallClassUniversal
