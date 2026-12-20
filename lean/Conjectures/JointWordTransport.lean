import Conjectures.JointWordCover

/-! Transport of independence through a signed occurrence list. A wrap may
change the color by a different palette permutation at each position. -/

namespace FerayNonpower.Joint

open Finset
open scoped Classical
noncomputable section

variable {I C : Type*} [Fintype I] [Fintype C]

/-- Colors are first permuted locally, then moved with their phase. -/
def carry (e : Equiv.Perm I) (r : I → Equiv.Perm C) : Equiv.Perm (I → C) where
  toFun x j := r (e.symm j) (x (e.symm j))
  invFun y i := (r i).symm (y (e i))
  left_inv x := by ext; simp
  right_inv y := by ext; simp

variable {p : (I → C) → ℝ} {d : Finset I} {e : Equiv.Perm I} {r : I → Equiv.Perm C}

/-- All restrictions of the paired lists have matching laws. -/
def Paired (p : (I → C) → ℝ) (d : Finset I) (e : Equiv.Perm I)
    (r : I → Equiv.Perm C) : Prop :=
  ∀ x s, s ⊆ d → cylinder p x s = cylinder p (carry e r x) (s.map e.toEmbedding)

omit [Fintype I] [Fintype C] in
private theorem carry_represents (a x : I → C) :
    Represents a x d ↔ Represents (carry e r a) (carry e r x) (d.map e.toEmbedding) := by
  unfold Represents
  conv_rhs => rw [← e.forall_congr_right]
  simp [carry]

theorem Paired.entropy (hm : Paired p d e r) (a : I → C) :
    projectedEntropy p d = projectedEntropy p (d.map e.toEmbedding) := by
  rw [projectedEntropy_eq p _ a, projectedEntropy_eq p _ (carry e r a)]
  congr 1
  apply Fintype.sum_equiv (carry e r)
  intro x
  refine if_congr (carry_represents a x) ?_ rfl
  rw [hm x d (Subset.refl _)]

/-- Pull a splitting of the neighbor colors back to the source list.
Coordinates outside the list join the false side. -/
theorem Paired.pull (hm : Paired p d e r) (hd : Factors p (fun i => decide (i ∈ d)))
    {w : I → Bool} (hw : Factors p w) :
    Factors p (fun i => decide (i ∈ d) && w (e i)) := by
  have local_split (x : I → C) (s : Finset I) (hs : s ⊆ d) :
      cylinder p x s = cylinder p x (s.filter fun i => w (e i) = true) *
        cylinder p x (s.filter fun i => w (e i) = false) := by
    rw [hm x s hs, hw (carry e r x), filter_map, filter_map,
      hm x _ ((filter_subset _ s).trans hs), hm x _ ((filter_subset _ s).trans hs)]
    rfl
  intro x s
  let v := fun i => decide (i ∈ d) && w (e i)
  let u := fun i => decide (i ∈ d)
  let b := s.filter (fun i => u i = true)
  have hs : b ⊆ d := by
    intro i hi
    simpa [u] using (mem_filter.mp hi).2
  have ht : b.filter (fun i => w (e i) = true) = s.filter (fun i => v i = true) := by
    ext i; simp [v,b,u,and_assoc]
  have hf : (s.filter (fun i => v i = false)).filter (fun i => u i = true) =
      b.filter (fun i => w (e i) = false) := by
    ext i
    by_cases hi : i ∈ d <;> simp [b,u,v,hi]
  have ho : (s.filter (fun i => v i = false)).filter (fun i => u i = false) =
      s.filter (fun i => u i = false) := by
    ext i
    by_cases hi : i ∈ d <;> simp [u,v,hi]
  change cylinder p x s = cylinder p x (s.filter fun i => v i = true) *
    cylinder p x (s.filter fun i => v i = false)
  rw [hd x s, hd x (s.filter fun i => v i = false), local_split x b hs, ht, hf, ho, mul_assoc]

/-- Two positions that no independent split of this row law distinguishes. -/
def Together (p : (I → C) → ℝ) (i j : I) : Prop :=
  ∀ w, Factors p w → w i = w j

variable {i j : I}

theorem Together.mem (ht : Together p i j) (hd : Factors p (fun k => decide (k ∈ d))) :
    i ∈ d ↔ j ∈ d := by
  simpa using ht _ hd

theorem Together.step (ht : Together p i j) (hd : Factors p (fun k => decide (k ∈ d)))
    (hi : i ∈ d) (hm : Paired p d e r) : Together p (e i) (e j) := by
  intro w hw
  simpa [hi, (ht.mem hd).mp hi] using ht _ (hm.pull hd hw)

private theorem factors_inter {d f : Finset I}
    (hd : Factors p (fun k => decide (k ∈ d))) (hf : Factors p (fun k => decide (k ∈ f))) :
    Factors p (fun k => decide (k ∈ d ∩ f)) := by
  have hi : Paired p d (Equiv.refl _) (fun _ => Equiv.refl _) := by
    intro x s _
    have hs : s.map (Equiv.refl I).toEmbedding = s := by ext; simp
    rw [hs]
    rfl
  have hu := hi.pull hd hf
  have he : (fun k => decide (k ∈ d) && decide ((Equiv.refl I) k ∈ f)) =
      fun k => decide (k ∈ d ∩ f) := by
    funext k
    by_cases h : k ∈ d <;> by_cases h' : k ∈ f <;> simp [h,h']
  rw [he] at hu
  exact hu

private theorem isolate (hp : totalMass p = 1)
    (hs : ∀ i j, Together p i j → i = j) (i : I) :
    Factors p (fun k => decide (k ∈ ({i} : Finset I))) := by
  have aux (s : Finset I) : ∃ d : Finset I, i ∈ d ∧
      Factors p (fun k => decide (k ∈ d)) ∧ ∀ j ∈ s, j ∈ d → i = j := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨univ,mem_univ i,?_,by simp⟩
      intro x t
      simp [cylinder_empty hp]
    | @insert j s _ ih =>
      obtain ⟨d,hi,hd,hu⟩ := ih
      by_cases he : i = j
      · exact ⟨d,hi,hd,by simpa [he] using hu⟩
      have hn : ¬Together p i j := fun h => he (hs i j h)
      unfold Together at hn
      push Not at hn
      obtain ⟨w,hw,hw'⟩ := hn
      let f := univ.filter fun k => w k = w i
      have hf : Factors p (fun k => decide (k ∈ f)) := by
        intro x t
        have hh := hw x t
        cases b : w i
        · rw [mul_comm] at hh
          simpa [f,b] using hh
        · simpa [f,b] using hh
      refine ⟨d ∩ f,mem_inter.mpr ⟨hi,by simp [f]⟩,factors_inter hd hf,?_⟩
      intro k hk hk'
      obtain ⟨hkd,hkf⟩ := mem_inter.mp hk'
      rcases mem_insert.mp hk with rfl|hk
      · exact (hw' (mem_filter.mp hkf).2.symm).elim
      · exact hu k hk hkd
  obtain ⟨d,hi,hd,hu⟩ := aux univ
  have he : d = {i} := by
    ext j
    rw [mem_singleton]
    exact ⟨fun h => (hu j (mem_univ j) h).symm,fun h => h.symm ▸ hi⟩
  rwa [← he]

/-- Once the refinements distinguish every pair, the row law is a product. -/
theorem product_of_separation (hp : totalMass p = 1)
    (hs : ∀ i j, Together p i j → i = j) (x : I → C) :
    p x = ∏ i, cylinder p x {i} := by
  suffices ∀ s : Finset I, cylinder p x s = ∏ i ∈ s, cylinder p x {i} by
    simpa [cylinder_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [cylinder_empty hp]
  | @insert i s hi ih =>
    have h₁ : (insert i s).filter (fun k => decide (k ∈ ({i} : Finset I)) = true) = {i} := by
      ext j; simp; grind
    have h₂ : (insert i s).filter (fun k => decide (k ∈ ({i} : Finset I)) = false) = s := by
      ext j; simp; grind
    rw [isolate hp hs i x (insert i s), h₁, h₂, ih, prod_insert hi]

end
end FerayNonpower.Joint
