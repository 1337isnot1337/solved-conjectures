import Conjectures.TenCycleLine

/-! Three pairwise intersections on the affine lines cannot be distinct. -/

namespace DukeErdosRodlTenCycles.Sample

variable {k M r T : ℕ} {S : Finset (Vec k M)} {ht : r*M ≤ T}
  {L K J : Beam T S} {a b c : Ground k r T}

private theorem ordered_conflict
    (hs : ∀ x ∈ S, ∀ y ∈ S, energy x = energy y)
    (ne : K ≠ J) (haK : a ∈ linePts ht K) (hbK : b ∈ linePts ht K)
    (hbJ : b ∈ linePts ht J) (hcJ : c ∈ linePts ht J)
    (haL : a ∈ linePts ht L) (hcL : c ∈ linePts ht L)
    (ab : a.1.val < b.1.val) (bc : b.1.val < c.1.val) : False := by
  apply ne
  apply same_beam hbK hbJ
  refine same_slope (Nat.sub_pos_of_lt ab) (Nat.sub_pos_of_lt bc)
    (hs _ K.2.property _ L.2.property) (hs _ J.2.property _ L.2.property) ?_
  intro i
  have eq : b.1.val - a.1.val + (c.1.val - b.1.val) = c.1.val - a.1.val := by omega
  rw [eq]
  apply @Nat.add_left_cancel (a.2 i).val
  rw [← add_assoc, difference haK hbK ab i, difference hbJ hcJ bc i,
    difference haL hcL (ab.trans bc) i]

theorem no_triangle (hs : ∀ x ∈ S, ∀ y ∈ S, energy x = energy y)
    (lk : L ≠ K) (kj : K ≠ J) (lj : L ≠ J)
    (haL : a ∈ linePts ht L) (haK : a ∈ linePts ht K)
    (hbK : b ∈ linePts ht K) (hbJ : b ∈ linePts ht J)
    (hcL : c ∈ linePts ht L) (hcJ : c ∈ linePts ht J) :
    a = b ∨ b = c ∨ a = c := by
  by_contra hn
  have ab := time_ne haK hbK (fun h => hn (.inl h))
  have bc := time_ne hbJ hcJ (fun h => hn (.inr (.inl h)))
  have ac := time_ne haL hcL (fun h => hn (.inr (.inr h)))
  rcases lt_or_gt_of_ne ab with ab | ba
  · rcases lt_or_gt_of_ne bc with bc | cb
    · exact ordered_conflict hs kj haK hbK hbJ hcJ haL hcL ab bc
    rcases lt_or_gt_of_ne ac with ac | ca
    · exact ordered_conflict hs lj haL hcL hcJ hbJ haK hbK ac cb
    · exact ordered_conflict hs lk hcL haL haK hbK hcJ hbJ ca ab
  · rcases lt_or_gt_of_ne ac with ac | ca
    · exact ordered_conflict hs lk.symm hbK haK haL hcL hbJ hcJ ba ac
    rcases lt_or_gt_of_ne bc with bc | cb
    · exact ordered_conflict hs lj.symm hbJ hcJ hcL haL hbK haK bc ca
    · exact ordered_conflict hs kj.symm hcJ hbJ hbK haK hcL haL cb ba

end DukeErdosRodlTenCycles.Sample
