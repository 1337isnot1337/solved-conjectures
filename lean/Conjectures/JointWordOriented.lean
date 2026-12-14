import Conjectures.JointWordArrayLimit

/-! Convert individual signed circuit steps into simultaneous generator tests.
At a negative step the exceptional labels and the palette permutation both
have to be reversed. -/

namespace FerayNonpower.Joint

open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A V C : Type*}
  {c : Circuits I A} {target : A → Bool} (ht : ∀ a, target (c.flip a) = !target a)
  (g : {a // target a = true} → Equiv.Perm V)

/-- The name marks the direction leaving a position. A target name
traverses the corresponding permutation in reverse. -/
def follow (a : A) : Equiv.Perm V :=
  if h : target a = true then (g ⟨a,h⟩).symm
  else g ⟨c.flip a,by rw [ht]; simpa using h⟩

theorem follow_target (a : {a // target a = true}) :
    follow ht g a.val = (g a).symm := by
  simp [follow,a.property]

theorem follow_source (a : {a // target a = true}) :
    follow ht g (c.flip a.val) = g a := by
  have h : target (c.flip a.val) ≠ true := by simp [ht,a.property]
  unfold follow
  rw [dite_eq_right h]
  congr 1
  exact Subtype.ext (c.invol a.val)

theorem follow_flip (a : A) : follow ht g (c.flip a) = (follow ht g a).symm := by
  cases ha : target a with
  | true =>
    rw [follow_source ht g ⟨a,ha⟩,follow_target ht g ⟨a,ha⟩]
    rfl
  | false =>
    let b : {a // target a = true} := ⟨c.flip a,by rw [ht,ha]; rfl⟩
    have he := follow_source ht g b
    change follow ht g (c.flip (c.flip a)) = g b at he
    rw [c.invol] at he
    rw [he]
    exact follow_target ht g b

variable (c) (q : I → Equiv.Perm C)

/-- Forward traversal uses the palette map on the edge. Traversing the
preceding edge in reverse uses its inverse. -/
def twist (a : A) (i : I) : Equiv.Perm C :=
  if c.name i = a then q i else (q (c.next.symm i)).symm

variable {c} {ht g q} {x : V → I → C} {B : ℕ}

/-- An error budget for each forward circuit step, before grouping the
steps by generator. -/
def Follows (ht : ∀ a, target (c.flip a) = !target a)
    (g : {a // target a = true} → Equiv.Perm V) (q : I → Equiv.Perm C)
    (x : V → I → C) (B : ℕ) : Prop :=
  ∀ i, ∃ E : Finset V, E.card ≤ B ∧ ∀ v ∉ E,
    x (follow ht g (c.name i) v) (c.next i) = q i (x v i)

variable [Fintype I]

theorem Follows.oriented (h : Follows ht g q x B) (a : A) (i : I) :
    ∃ E : Finset V, E.card ≤ B ∧ ∀ v ∉ E, i ∈ c.port a →
      x (follow ht g a v) (c.move a i) = c.twist q a i (x v i) := by
  by_cases hi : i ∈ c.port a
  · rcases (c.mem_port a i).mp hi with rfl|rfl
    · obtain ⟨E,hE,he⟩ := h i
      refine ⟨E,hE,fun v hv _ => ?_⟩
      rw [c.move_mem hi,c.go_name]
      simpa [twist] using he v hv
    · let j := c.next.symm i
      let f := follow ht g (c.name j)
      obtain ⟨E,hE,he⟩ := h j
      refine ⟨E.map f.toEmbedding,by simpa using hE,?_⟩
      intro v hv _
      have hv' : f.symm v ∉ E := fun hv' =>
        hv (mem_map.mpr ⟨f.symm v,hv',f.apply_symm_apply v⟩)
      have hr := he (f.symm v) hv'
      change x (f (f.symm v)) (c.next (c.next.symm i)) = q j (x (f.symm v) j) at hr
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hr
      rw [c.move_mem hi,c.go_back,twist,ite_eq_right (show c.name i ≠ c.back i from c.reduced i)]
      unfold back
      rw [follow_flip]
      change x (f.symm v) j = (q j).symm (x v i)
      rw [hr, Equiv.symm_apply_apply]
  · exact ⟨∅,by simp,fun _ _ hi' => (hi hi').elim⟩

theorem Follows.test (h : Follows ht g q x B) (a : A) :
    c.EdgeTest (c.twist q) x (Fintype.card I * B) a (follow ht g a) := by
  choose E hE he using h.oriented a
  refine ⟨univ.biUnion E,?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum fun i _ => hE i).trans_eq ?_)
    rw [sum_const,card_univ,smul_eq_mul]
  · intro v hv i hi
    exact he i v (fun hvi => hv (mem_biUnion.mpr ⟨i,mem_univ i,hvi⟩)) hi

theorem Follows.admits (h : Follows ht g q x B) :
    c.Admits (c.twist q) target x (Fintype.card I * B) g := by
  constructor
  · intro b
    rw [← follow_source ht g b]
    exact h.test _
  · intro b
    rw [← follow_target ht g b]
    exact h.test _

variable [Fintype A] [Fintype C] {len : I → ℕ}

/-- Probability under one independent permutation for every generator. -/
def fails (V : Type*) [Fintype V] (ht : ∀ a, target (c.flip a) = !target a)
    (q : I → Equiv.Perm C) (B : ℕ) (ε : ℝ) : ℝ :=
  fraction (fun g : {a // target a = true} → Equiv.Perm V =>
    ∃ x, Follows ht g q x B ∧ ε ≤ distance (empirical x))

theorem fails_bounds (V : Type*) [Fintype V] (ht : ∀ a, target (c.flip a) = !target a)
    (q : I → Equiv.Perm C) (B : ℕ) (ε : ℝ) :
    0 ≤ fails V ht q B ε ∧ fails V ht q B ε ≤
      c.exceptional (c.twist q) target V (Fintype.card I * B) ε := by
  unfold fails exceptional
  refine ⟨fraction_nonneg _, fraction_mono ?_⟩
  rintro g ⟨x,hx,hfar⟩
  exact ⟨x,hx.admits,hfar⟩

/-- All color arrays along the signed circuits are covered simultaneously,
including arbitrary permitted errors at each individual step. -/
theorem Roots.follows_limit [Nonempty C] (h : c.Roots len)
    (ht : ∀ a, target (c.flip a) = !target a)
    (q : I → Equiv.Perm C) (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N => fails (Fin N) ht q B ε) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.array_limit (r := c.twist q) ht (Fintype.card I * B) he)
    (fun N => (fails_bounds (Fin N) ht q B ε).1) (fun N => (fails_bounds (Fin N) ht q B ε).2)

end Circuits

end
end FerayNonpower.Joint
