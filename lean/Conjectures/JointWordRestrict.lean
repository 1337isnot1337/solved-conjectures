import Conjectures.JointWordOrdered
import Conjectures.NonpowerWordDrift

/-! Restricting a uniform list to a circuit. Use the same reindexing of all
phase coordinates for both endpoint rows. It agrees with the true source
map at every hit and supplies placeholders elsewhere. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical Fin.NatCast
noncomputable section

variable {I J V : Type*}

/-- Exchange the coordinates in the embedding with a fresh independent list. -/
def refresh (e : J ↪ I) (p : (I → V) × (J → V)) : (I → V) × (J → V) :=
  (Function.extend e p.2 p.1, p.1 ∘ e)

theorem refresh_twice (e : J ↪ I) : Function.Involutive (refresh (V := V) e) := by
  rintro ⟨x,y⟩
  apply Prod.ext
  · change Function.extend e (x ∘ e) (Function.extend e y x) = x
    funext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [e.injective.extend_apply]
      rfl
    · simp [Function.extend,h]
  · funext j
    exact e.injective.extend_apply y x j

theorem mean_restrict [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (e : J ↪ I) (f : (J → V) → ℝ) :
    uniformMean (fun x : I → V => f (x ∘ e)) = uniformMean f := by
  let E := Function.Involutive.toPerm _ (refresh_twice (V := V) e)
  have he := mean_equiv E (fun p => f p.2)
  rw [mean_product,mean_product] at he
  simpa only [E, Function.Involutive.coe_toPerm,refresh,mean_const] using he

namespace Circuits

variable {A : Type*} [Fintype I] {c : Circuits I A} {target : A → Bool}
    {len : I → ℕ} {s : c.Starts} {i : I} {n : ℕ} [NeZero n]

def phase (c : Circuits I A) (i : I) (k : Fin n) := (c.next ^ k.val) i

omit [Fintype I] [NeZero n] in
private theorem Roots.le_index (h : c.Roots len) (hn : len i = n)
    {j k : Fin n} (he : c.phase i j = c.phase i k) : j.val ≤ k.val := by
  by_contra! hk
  have hu : (c.next ^ (j.val - k.val)) i = i := by
    apply (c.next ^ k.val).injective
    rw [← Perm.mul_apply, ← pow_add,Nat.add_sub_of_le hk.le]
    exact he
  have hm := h.least i _ (Nat.sub_pos_of_lt hk) hu
  omega

omit [Fintype I] [NeZero n] in
theorem Roots.phase_injective (h : c.Roots len) (hn : len i = n) :
    Function.Injective (c.phase (n := n) i) := by
  intro j k he
  exact Fin.ext (le_antisymm (h.le_index hn he) (h.le_index hn he.symm))

omit [Fintype I] in
theorem Roots.phase_next (h : c.Roots len) (hn : len i = n) (k : Fin n) :
    c.phase i (finRotate n k) = c.next (c.phase i k) := by
  unfold phase
  rw [← Perm.mul_apply,← pow_succ']
  have hr : (finRotate n k).val = (k.val + 1) % n := by
    rw [finRotate_apply,← Nat.cast_one (R := Fin n),Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  rw [hr]
  by_cases hh : k.val + 1 = n
  · rw [hh,Nat.mod_self,← hn,h.closes]
    rfl
  · rw [Nat.mod_eq_of_lt (show k.val + 1 < n by omega)]

omit [Fintype I] in
/-- In a given circuit, the source labels at all actual hits can be
completed to a full list by permuting positions within this circuit. -/
theorem Roots.align (h : c.Roots len) (hn : len i = n) (b : {a // target a = true}) :
    ∃ e : Fin n ↪ I, ∀ k : Fin n,
      (c.hit b (c.phase i k) → e k = c.source b (c.phase i k)) ∧
      ∃ j : Fin n, e k = c.phase i j := by
  let S := {k : Fin n // c.hit b (c.phase i k)}
  let f : S → Fin n := fun k => if c.name (c.phase i k.val) = b.val
    then finRotate n k.val else k.val
  have hf (k : S) : c.phase i (f k) = c.source b (c.phase i k.val) := by
    unfold f source
    split
    · exact h.phase_next hn _
    · rfl
  have hinj : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    apply h.phase_injective hn
    exact c.source_injective b u.property v.property
      ((hf u).symm.trans ((congrArg (c.phase i) he).trans (hf v)))
  obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair (fun k : S => k.val) f Subtype.val_injective hinj
  refine ⟨⟨fun k => c.phase i (σ k), (h.phase_injective hn).comp σ.injective⟩,?_⟩
  intro k
  refine ⟨fun hk => ?_,σ k,rfl⟩
  exact (congrArg (c.phase i) (hσ ⟨k,hk⟩)).trans (hf ⟨k,hk⟩)

variable {C : Type*} (ht : ∀ a, target (c.flip a) = !target a)
    (b : {a // target a = true}) (g : {a // target a = true} → Perm V)
    (s : c.Starts) (colors : I → V → C)

/-- The actual endpoint labels padded at unused positions by an incoming
or a regular prefix read, according to the preceding letter. -/
def lifted (v : V) (j : I) : V :=
  let k := c.next.symm j
  if c.name k = b.val then
    (walk ht g (s.base k) (offset s k)).symm ((follow ht g (c.name k)).symm v)
  else (walk ht g (s.base j) (offset s j)).symm v

theorem lifted_color (v : V) (j : I) :
    shifted b ht g (row ht g s colors) v j = colors (s.base j) (lifted ht b g s v j) := by
  have he : s.base (c.next.symm j) = s.base j := by simpa using (s.fixed (c.next.symm j)).symm
  unfold shifted lifted row
  by_cases h : c.name (c.next.symm j) = b.val <;> simp [h,he]

theorem lifted_source (v : V) {j : I} (hj : c.hit b j) :
    lifted ht b g s v (c.source b j) = mark b ht g s v j := by
  have he := shifted_at_source b ht g s (fun _ => id) v hj
  rw [lifted_color] at he
  exact he
end Circuits

end
end FerayNonpower.Joint
