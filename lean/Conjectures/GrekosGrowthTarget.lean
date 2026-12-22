import Conjectures.GrekosGrowthModular

/-! For each residue, choose a row usable while the distinguished mark
is present and one usable even without it. No row fitting in k−1 slots
can be completed to residue zero after the omission. -/

namespace GrekosOrderGrowth
open Finset
open scoped Classical
noncomputable section

variable {P S T : Set ℕ} {h k m R b H N : ℕ}

namespace GapRows

private theorem longer_full (op : Ordinary P h m) {l : ℕ} (hl : h-1 ≤ l) (y : ℕ) :
    ∃ u : Fin l → ℕ, (∀ j, u j ∈ P) ∧ (∑ j, u j) ≡ y [MOD m] := by
  obtain ⟨v,hv,e⟩ := op.full y
  have u : Rep P (h-1) (∑ j, v j) := ⟨v,hv,rfl⟩
  obtain ⟨x,hx,t⟩ := u.longer op.zero hl
  exact ⟨x,hx,t.symm ▸ e⟩

private theorem first_row (hh : 3 ≤ h) (op : Ordinary P h m) (alt : (k=h ∧ b=0) ∨ Separated S h m b)
    (y : ℕ) : ∃ l, ∃ u : Fin l → ℕ, (∀ j, u j ∈ P) ∧
      ((l=h ∧ (∑ j, u j) ≡ y [MOD m]) ∨
       (l=h-1 ∧ (∑ j, u j)+b ≡ y [MOD m])) ∧
      (l ≤ k-1 → ¬ Complement S h m (∑ j, u j)) := by
  by_cases he : k=h ∨ ¬ Complement S h m y
  · obtain ⟨x,hx,t⟩ := longer_full op (Nat.sub_le h 1) y
    refine ⟨h,x,hx,.inl ⟨rfl,t⟩,?_⟩
    intro hl hc
    rcases he with e|e
    · omega
    obtain ⟨v,hv,hc⟩ := hc
    exact e ⟨v,hv,(t.symm.add_right _).trans hc⟩
  have hg : Separated S h m b := alt.resolve_left fun a => he (.inl a.1)
  have hy : Complement S h m y := Classical.byContradiction fun a => he (.inr a)
  obtain ⟨u,hu,t⟩ := op.full (y+b*m-b)
  have hm := Nat.le_mul_of_pos_right b op.pos
  have hz : (∑ j, u j)+b ≡ y [MOD m] := by
    apply (t.add_right b).trans
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  exact ⟨h-1,u,hu,.inr ⟨rfl,hz⟩,fun _ => no_double hg hy hz⟩

structure Correct (a : Scheme (Fin m ⊕ Fin m)) (P S : Set ℕ) (h k b : ℕ) : Prop where
  lengths : ∀ i, h-1 ≤ a.len i ∧ a.len i ≤ k
  allowed : ∀ i j, a.value i j ∈ P
  first : ∀ y : Fin m,
    (a.len (.inl y) = h ∧ (∑ j, a.value (.inl y) j) ≡ y.val [MOD m]) ∨
    (a.len (.inl y) = h-1 ∧ (∑ j, a.value (.inl y) j)+b ≡ y.val [MOD m])
  second : ∀ y : Fin m,
    a.len (.inr y) = k ∧ (∑ j, a.value (.inr y) j) ≡ y.val [MOD m]
  forbidden : ∀ i, a.len i ≤ k-1 → ¬ Complement S h m (∑ j, a.value i j)

theorem rows (hh : 3 ≤ h) (op : Ordinary P h m) (hk : h ≤ k)
    (alt : (k=h ∧ b=0) ∨ Separated S h m b) :
    ∃ a : Scheme (Fin m ⊕ Fin m), Correct a P S h k b := by
  choose l u hu shape exclude using fun y : Fin m => first_row hh op alt y.val
  choose w hw sum using fun y : Fin m => longer_full op (l:=k) (by omega) y.val
  let a : Scheme (Fin m ⊕ Fin m) :=
    ⟨Sum.elim l (fun _ => k),fun i => match i with
    | .inl y => u y
    | .inr y => w y⟩
  refine ⟨a,?_,?_,shape,fun y => ⟨rfl,sum y⟩,?_⟩
  · rintro (y|y)
    · change h-1 ≤ l y ∧ l y ≤ k
      rcases shape y with ⟨e,_⟩|⟨e,_⟩ <;> omega
    change h-1 ≤ k ∧ k ≤ k
    omega
  · rintro (y|y)
    · exact hu y
    exact hw y
  rintro (y|y)
  · exact exclude y
  have large : k-1 < a.len (.inr y) := by change k-1 < k; omega
  exact fun h => False.elim (large.not_ge h)

end GapRows
end
end GrekosOrderGrowth
