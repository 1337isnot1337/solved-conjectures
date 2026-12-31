import GPApexLeafDefs
import GPApexCluster

/-! # Cutting a spanning path just before its terminal clique -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {t : ℕ} {z c : V} {A : Finset V} {r : V → ℕ}

/-- In any given order on A, cut off its last t−2 vertices and
distinguish the two vertices along the path at that cut. -/
theorem leaf_gap_path (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cover : A = univ \ {z}) (ord : PathOrder U A r) (zc : U z c)
    (lo : 3 ≤ t) (hi : t ≤ Fintype.card V) (miss : ApexGap U t z) :
    ∃ X P e x p, LeafCtx U t z X P r e x p ∧ P = before A r (A.card - (t-2)) := by
  let k := A.card - (t-2)
  let P := before A r k
  let X := A \ P
  have size : A.card + 1 = Fintype.card V := by
    rw [cover, sdiff_singleton_eq_erase, card_erase_add_one (mem_univ _), card_univ]
  have bound : 0 < k ∧ k < A.card := by unfold k; omega
  have part : P ⊆ A := filter_subset _ _
  have eq : X = before A (fun v => A.card - 1 - r v) (t-2) := by
    ext v
    simp only [X, P, before, mem_sdiff, mem_filter]
    by_cases a : v ∈ A
    · have := ord.lt v a
      simp only [a, true_and]
      unfold k
      omega
    simp [a]
  have ends (s) (path : PathOrder U A s) :
      Clique U (before A s (t-2)) ∧ ∀ v ∈ before A s (t-2), ¬ U z v := by
    rw [cover] at path ⊢
    exact miss.ends s path
  obtain ⟨cl, anti⟩ := ends _ (turn_segment sym ord)
  rw [← eq] at cl anti
  have out : z ∉ A := by simp [cover]
  obtain ⟨num, _, ini⟩ := path_parts ord bound.2.le
  have ps : P.card = k := by
    change X.card = A.card - k at num
    have h : X.card + P.card = A.card := card_sdiff_add_card_eq_card part
    omega
  have xs : X.card + 2 = t := by
    change X.card = A.card - k at num
    unfold k at num
    omega
  obtain ⟨e, ea, re⟩ := ord.onto (k-1) (by omega)
  obtain ⟨p, pa, rp⟩ := ord.onto 0 (by omega)
  obtain ⟨x, xa, rx⟩ := ord.onto k bound.2
  have hx : x ∈ X := mem_sdiff.mpr ⟨xa,fun h => (mem_filter.mp h).2.ne rx⟩
  have add : before A r (k+1) = insert x P := by
    ext u
    simp only [P, before, mem_filter, mem_insert]
    constructor
    · rintro ⟨ua, h⟩
      by_cases lt : r u < k
      · exact .inr ⟨ua,lt⟩
      exact .inl (ord.inj _ ua _ xa (by omega))
    rintro (rfl | ⟨ua,lt⟩)
    · exact ⟨xa,by omega⟩
    exact ⟨ua,by omega⟩
  have ext := (path_parts ord (show k+1 ≤ A.card by omega)).2.2
  rw [add] at ext
  have partition : P = univ \ insert z X := by
    ext v
    have av : v ∈ A ↔ v ≠ z := by simp [cover]
    simp only [X, mem_sdiff, mem_univ, true_and, mem_insert, av]
    have : v ∈ P → v ≠ z := fun hv => av.mp (part hv)
    tauto
  have hc : c ∈ P := by
    rw [partition]
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => by
      rcases mem_insert.mp h with eq | h
      · exact loopless z (eq ▸ zc)
      exact anti c h zc⟩
  refine ⟨X,P,e,x,p,⟨sym,loopless,miss,hi,lo,partition,fun h => out (sdiff_subset h),
    cl,anti,xs,ini,ext,mem_filter.mpr ⟨pa,by omega⟩,mem_filter.mpr ⟨ea,by omega⟩,
    hx,rp,by omega,by omega,ord.next _ ea _ xa (by omega),⟨c,hc,zc⟩,?_⟩,rfl⟩
  exact (ends _ ord).2 p (mem_filter.mpr ⟨pa,by omega⟩)

/-- An ordinary missing score gives the selected-sink exclusion and
the end condition by the path complement theorem. -/
theorem leaf_path (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cover : A = univ \ {z}) (ord : PathOrder U A r) (zc : U z c)
    (lo : 3 ≤ t) (hi : t ≤ cap U univ) (miss : Bip.Missing U t) :
    ∃ X P e x p, LeafCtx U t z X P r e x p ∧ P = before A r (A.card - (t-2)) := by
  apply leaf_gap_path sym loopless cover ord zc lo
  · simpa only [card_univ] using hi.trans (capacity_le_card U univ)
  exact ⟨fun _ order => apex_end sym loopless rfl order lo hi miss,
    fun D o _ _ _ _ _ => miss D o⟩

end GPInterval.Rank.Pair.Top
