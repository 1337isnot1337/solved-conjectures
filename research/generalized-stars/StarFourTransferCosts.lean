import StarFourSystemCount

/-!
# Multiplying support bounds on the last three positions

The known coordinates can be enumerated in any order. A bound q on
the remaining set multiplies the cardinality of the known projection.
-/

namespace Stars.FourTail
open Finset

variable {r n a b q : ℕ} {R : Finset (Fin r → Fin n)} {S : Finset (Fin r)}
  {x y z : Fin r}

def Charge (R : Finset (Fin r → Fin n)) (S : Finset (Fin r)) (q : ℕ) : Prop :=
  ∀ l : List (Fin r), l.toFinset = Sᶜ → R.card ≤ (words R l).card * q

theorem Charge.mono (h : Charge R S a) (ab : a ≤ b) : Charge R S b :=
  fun l hl => (h l hl).trans (Nat.mul_le_mul_left _ ab)

theorem Charge.count (h : Charge R S a) : R.card ≤ n^(r-S.card) * a := by
  have base := prefix_count R Sᶜ
  rw [card_compl, Fintype.card_fin] at base
  exact (h Sᶜ.toList (by simp)).trans (Nat.mul_le_mul_right _ base)

private theorem charge_nil : Charge R ∅ 1 := by
  intro l hl
  rw [mul_one]
  apply le_of_eq
  symm
  apply card_image_of_injective
  intro f g eq
  exact funext fun v => List.map_eq_map_iff.mp eq v
    (List.mem_toFinset.mp (by rw [hl]; simp))

theorem Charge.step (cost : peak R (insert x S)ᶜ x ≤ a)
    (rest : Charge R S b) (out : x ∉ S) : Charge R (insert x S) (a*b) := by
  intro l hl
  have eq : (l ++ [x]).toFinset = Sᶜ := by
    ext y
    by_cases hy : y = x
    · subst y
      simp [out]
    simp [hl,hy]
  rw [← Nat.mul_assoc]
  exact (rest _ eq).trans (Nat.mul_le_mul_right b
    (words_step R l x (show peak R l.toFinset x ≤ a by rw [hl]; exact cost)))

private theorem cheap (h : ¬ Rich R b S) : ∃ u ∈ S, peak R Sᶜ u ≤ b := by
  unfold Rich at h
  push Not at h
  exact h

theorem charge_one (miss : ¬ Rich R b {x}) : Charge R {x} b := by
  obtain ⟨y,hy,cost⟩ := cheap miss
  rw [mem_singleton] at hy
  subst y
  simpa using Charge.step (S := ∅) cost charge_nil (notMem_empty x)

theorem charge_pair (miss : ¬ Rich R a {x,y}) (xy : x ≠ y)
    (hx : Charge R {x} b) (hy : Charge R {y} b) : Charge R {x,y} (a*b) := by
  obtain ⟨t,ht,cost⟩ := cheap miss
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with h | h <;> subst t
  · exact Charge.step cost hy (by simp [xy])
  rw [pair_comm] at cost ⊢
  exact Charge.step cost hx (by simp [Ne.symm xy])

theorem charge_triple (miss : ¬ Rich R a {x,y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hxy : Charge R {x,y} b) (hxz : Charge R {x,z} b) (hyz : Charge R {y,z} b) :
    Charge R {x,y,z} (a*b) := by
  obtain ⟨t,ht,cost⟩ := cheap miss
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with h | h | h <;> subst t
  · exact Charge.step cost hyz (by simp [xy,xz])
  · rw [insert_comm] at cost ⊢
    exact Charge.step cost hxz (by simp [Ne.symm xy,yz])
  rw [pair_comm y z, insert_comm] at cost ⊢
  exact Charge.step cost hxy (by simp [Ne.symm xz,Ne.symm yz])

/-!
# Three costs on a transversal

The two distinguished points of the transversal belong to separate
rich triples. Each triple protects the point left to specify, so the
other point of a pair can be specified at the first degree.
-/

variable {A B : ℕ} {T : Finset (Fin r)}

/-- The test at the first split when a rich triple occupies the last positions. -/
def TripleCost (R : Finset (Fin r → Fin n)) (A B : ℕ) : Prop :=
  ∀ {T : Finset (Fin r)} {u : Fin r}, Rich R (A*B) T → T.card = 3 → u ∉ T →
    peak R (insert u T)ᶜ u ≤ A

private theorem single_cost (cost : TripleCost R A B)
    (ht : Rich R (A*B) T) (ct : T.card = 3) (out : y ∉ T) :
    Charge R {y} A := by
  apply charge_one
  intro h
  have sub : ({y} : Finset (Fin r)) ⊆ insert y T := by simp
  exact (h y (by simp)).not_ge ((peak_mono R (compl_le_compl sub) y).trans (cost ht ct out))

private theorem pair_cost (cost : TripleCost R A B)
    (ht : Rich R (A*B) T) (ct : T.card = 3) (inside : x ∈ T) (out : y ∉ T)
    (last : Charge R {x} q) : Charge R {x,y} (A*q) := by
  have ne : y ≠ x := fun eq => out (eq.symm ▸ inside)
  have sub : ({y,x} : Finset (Fin r)) ⊆ insert y T := by simp [inside]
  rw [pair_comm]
  exact Charge.step ((peak_mono R (compl_le_compl sub) y).trans (cost ht ct out))
    last (by simp [ne])

private theorem three_costs (miss : ¬ Rich R A {x,y,z}) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (pairs : NoPairs (Rich R B) x y z)
    (sx : ¬ Rich R q {x}) (sy : ¬ Rich R q {y}) (sz : ¬ Rich R q {z}) :
    Charge R {x,y,z} (A*(B*q)) :=
  charge_triple miss xy xz yz
    (charge_pair pairs.1 xy (charge_one sx) (charge_one sy))
    (charge_pair pairs.2.1 xz (charge_one sx) (charge_one sz))
    (charge_pair pairs.2.2 yz (charge_one sy) (charge_one sz))

/-- Whichever order of the two degrees applies, the three remaining
coordinates contribute at most AB times the smaller degree squared. -/
theorem Transversal.charge (tr : Transversal (Rich R (A*B)) (Rich R B) x y z)
    (cost : TripleCost R A B) (ns : ∀ u, ¬ Rich R (A*B) {u}) (pa : 0 < A) (pb : 0 < B) :
    Charge R {x,y,z} (A*B * min A B ^ 2) := by
  obtain ⟨X,cx,hx,xX,yX,zX⟩ := tr.tx
  obtain ⟨Y,cy,hy,yY,xY,zY⟩ := tr.ty
  rcases le_total A B with ab | ba
  · rw [min_eq_left ab, sq]
    have ax := single_cost cost hy cy xY
    have ay := single_cost cost hx cx yX
    exact charge_triple tr.miss tr.xy tr.xz tr.yz
      (pair_cost cost hx cx xX yX ax)
      (pair_cost cost hx cx xX zX ax)
      (pair_cost cost hy cy yY zY ay)
  rw [min_eq_right ba, sq]
  rcases tr.alt with ⟨pairs,sx,sy,sz⟩ | ⟨miss,pairs | ⟨pair,sx,sy⟩⟩
  · exact three_costs tr.miss tr.xy tr.xz tr.yz pairs sx sy sz
  · rw [show A*B*(B*B) = B*(B*(A*B)) by ac_rfl]
    exact three_costs miss tr.xy tr.xz tr.yz pairs (ns x) (ns y) (ns z)
  rw [show A*B*(B*B) = B*((A*B)*B) by ac_rfl]
  exact charge_triple miss tr.xy tr.xz tr.yz
    ((charge_pair pair tr.xy (charge_one sx) (charge_one sy)).mono
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pa)))
    ((pair_cost cost hx cx xX zX (charge_one sx)).mono
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pb)))
    ((pair_cost cost hy cy yY zY (charge_one sy)).mono
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pb)))

theorem Transversal.count (tr : Transversal (Rich R (A*B)) (Rich R B) x y z)
    (cost : TripleCost R A B) (ns : ∀ u, ¬ Rich R (A*B) {u}) (pa : 0 < A) (pb : 0 < B) :
    R.card ≤ n^(r-3) * (A*B) * min A B ^ 2 := by
  have eq : ({x,y,z} : Finset (Fin r)).card = 3 := by simp [tr.xy,tr.xz,tr.yz]
  have h := (tr.charge cost ns pa pb).count
  rw [eq, ← Nat.mul_assoc] at h
  exact h

end Stars.FourTail
