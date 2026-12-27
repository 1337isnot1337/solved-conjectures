import GPTopDefs

/-!
# A shortest terminal segment attaining a given capacity

Read the spanning path backwards. Just before the first prefix of
capacity t, the prefix J has capacity t−1. If t is missing, J must
contain an induced three-vertex path. Connectivity of J then gives
an edge out of each nonempty subset without such a path.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {r : V → ℕ} {t : ℕ}

private theorem first_crossing (ord : PathOrder U univ r) (o : Orients U D)
    (lo : 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ k < Fintype.card V, cap U (front r k) + 1 = t ∧ cap U (front r (k+1)) = t := by
  classical
  have all : front r (Fintype.card V) = univ :=
    eq_univ_of_forall fun x => mem_front.mpr (by simpa using ord.lt x (mem_univ _))
  have ex : ∃ n ≤ Fintype.card V, t ≤ cap U (front r n) :=
    ⟨_,le_rfl,by rw [all]; exact hi⟩
  obtain ⟨n,hn,high,least⟩ : ∃ n, n ≤ Fintype.card V ∧ t ≤ cap U (front r n) ∧
      ∀ k < n, ¬ (k ≤ Fintype.card V ∧ t ≤ cap U (front r k)) :=
    ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,fun _ => Nat.find_min ex⟩
  cases n with
  | zero =>
    have h := capacity_le_card U (front r 0)
    rw [card_front ord 0 hn] at h
    omega
  | succ k =>
    have low : cap U (front r k) < t :=
      lt_of_not_ge fun h => least k (by omega) ⟨by omega,h⟩
    have sub : front r k ⊆ front r (k+1) :=
      fun _ hx => mem_front.mpr (Nat.lt_succ_of_lt (mem_front.mp hx))
    have step := cap_growth U D o _ _ sub
    rw [card_sdiff_of_subset sub, card_front ord _ hn, card_front ord k (by omega)] at step
    exact ⟨k,hn,by omega,by omega⟩

open scoped Classical in
/-- Delete the first vertex e of the shortest suffix of capacity t.
The remaining suffix J is connected and noncomplete. The complementary
path starts at e and has an edge from e into J. -/
theorem ham_suffix (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U univ) (lo : 2 ≤ t) (hi : t ≤ cap U univ) (miss : Bip.Missing U t) :
    ∃ J B e r, Exterior U t J B ∧ PathOrder U B r ∧ e ∈ B ∧ r e = 0 ∧
      cap U (insert e J) = t ∧ (J.filter (U e)).Nonempty ∧
      ∀ N : Finset V, N ⊆ J → N.Nonempty → ¬ ContainsP3 U N →
        ∃ v ∈ J, v ∉ N ∧ ∃ i ∈ N, U v i := by
  obtain ⟨s,ord⟩ := path
  let r := reverseRank s
  have rev : PathOrder U univ r := reverse_order sym ord
  obtain ⟨D,o⟩ := simple_orientation U sym loopless
  obtain ⟨k,kn,capJ,capH⟩ := first_crossing rev o lo hi
  let J := front r k
  let B := univ \ J
  have pathJ : HasPath U J := ⟨r,front_order rev k kn.le⟩
  have pathB : PathOrder U B (fun x => r x - k) := by
    refine middle_order rev B k (Fintype.card V) kn.le le_rfl ?_
    intro x
    have lt : r x < Fintype.card V := by simpa using rev.lt x (mem_univ _)
    simp [B,J,mem_front,lt]
  obtain ⟨e,_,re⟩ := rev.onto k (by simpa)
  have he : e ∈ B := mem_sdiff.mpr ⟨mem_univ _,fun hj => (mem_front.mp hj).ne re⟩
  have target : insert e J = front r (k+1) := by
    ext x
    have same : x = e ↔ r x = r e := ⟨congrArg r, rev.inj x (mem_univ _) e (mem_univ _)⟩
    rw [mem_insert, same, mem_front, mem_front]
    omega
  have p3 : ContainsP3 U J := by
    refine (clique_or_path sym pathJ).resolve_left ?_
    intro cl
    have jsize : cap U (front r k) = k :=
      (clique_cap sym loopless cl).trans (card_front rev k kn.le)
    obtain ⟨S,E,sub,oe,tr,size⟩ := cap_attained U D o (front r (k+1))
    have count := card_front rev (k+1) kn
    have all := eq_of_subset_of_card_le sub (by omega)
    have suffix (x) : x ∈ front r (k+1) ↔
        Fintype.card V - (front r (k+1)).card ≤ s x := by
      have := ord.lt x (mem_univ _)
      rw [card_univ] at this
      rw [mem_front,count]
      unfold r reverseRank
      omega
    obtain ⟨F,of',eq⟩ := suffix_comparability_band U sym loopless ord _ suffix
      ⟨E,oe,all ▸ tr⟩ t lo (by omega)
    exact miss F of' eq
  refine ⟨J,B,e,_,⟨sym,loopless,miss,capJ,rfl,⟨_,pathB⟩,⟨e,he⟩,p3⟩,pathB,he,
    by simp [re],by rw [target,capH],?_,?_⟩
  · have cap := capacity_le_card U (front r k)
    rw [card_front rev k kn.le] at cap
    obtain ⟨x,hx,rx⟩ := rev.onto (k-1) (by rw [card_univ]; omega)
    exact ⟨x,mem_filter.mpr ⟨mem_front.mpr (by omega),
      (sym _ _).mp (rev.next x hx e (mem_univ _) (by omega))⟩⟩
  intro N sub ne gap
  have proper : N ≠ J := fun eq => gap (eq.symm ▸ p3)
  obtain ⟨i,hi,v,hv,out,iv⟩ := path_connected sym pathJ N sub ne proper
  exact ⟨v,hv,out,i,hi,(sym _ _).mp iv⟩

end GPInterval.Rank.Pair.Top
