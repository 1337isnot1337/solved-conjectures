import WildCyclePairs
import Mathlib.Data.Finset.Sort

/-!
# No suitable set of twelve for the example

Take the two endpoints of each of five edges. The finite check
finds a colour with exactly four internal endpoints. Adding two
vertices can increase the number of internal endpoints by at
most four.
-/

namespace WildExchange.Cycles.Obstruction
open Finset WildFour Cyclic Build

def inside (m : Point → Point) (S : Finset Point) := S.filter fun x => m x ∈ S
def group (P : Finset Index) := (P ×ˢ (univ : Finset Bool)).map endpoints.toEmbedding

theorem mem (x : Point) (P : Finset Index) : x ∈ group P ↔ (endpoints.symm x).1 ∈ P := by
  obtain ⟨p,rfl⟩ := endpoints.surjective x
  simp [group]

theorem size (P : Finset Index) : (group P).card = P.card * 2 := by
  simp [group]

private theorem members (L : List Index) :
    (ports L).toFinset = L.toFinset ×ˢ (univ : Finset Bool) := by
  ext ⟨i,b⟩
  cases b <;> simp [ports]

private theorem counts (L : List Index) (h : L.toFinset.card = 5)
    (n : L.length = 5) (c : Port) (t : test c L = true) :
    (inside (mate both c) (group L.toFinset)).card = 4 := by
  let f := fun p => L.contains (slot c p)
  have same : inside (mate both c) (group L.toFinset) =
      ((ports L).filter f).toFinset.map endpoints.toEmbedding := by
    ext x
    obtain ⟨p,rfl⟩ := endpoints.surjective x
    rw [inside,mem_filter,mem,mem]
    have e := members L
    simp only [Equiv.symm_apply_apply,List.toFinset_filter,e,mem_map,mem_filter,
      mem_product,mem_univ,and_true,f,slot,Equiv.coe_toEmbedding,EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right,List.contains_iff_mem,List.mem_toFinset]
  have len : (ports L).length = L.length * 2 := by
    clear t h n same f
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [ports,List.flatMap_cons,List.length_append,List.length_cons]
      rw [ports] at ih
      rw [ih]
      simp
      omega
  have nodup : (ports L).Nodup := by
    change (↑(ports L) : Multiset (Index × Bool)).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    rw [Multiset.coe_card, len, n]
    change (ports L).toFinset.card = _
    rw [members,card_product,h]
    simp
  rw [same,card_map,List.toFinset_card_of_nodup (nodup.filter f),
    ← List.countP_eq_length_filter]
  exact beq_iff_eq.mp t

theorem five_edges (P : Finset Index) (h : P.card = 5) :
    ∃ c : Port, (inside (mate both c) (group P)).card = 4 := by
  let u := P.orderEmbOfFin h
  obtain ⟨c,t⟩ := edges (u.strictMono (by decide : (0 : Fin 5) < 1))
    (u.strictMono (by decide : (1 : Fin 5) < 2))
    (u.strictMono (by decide : (2 : Fin 5) < 3))
    (u.strictMono (by decide : (3 : Fin 5) < 4))
  let L := [u 0,u 1,u 2,u 3,u 4]
  have q : L.toFinset = P := by
    have w : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
    simpa [w,L,u] using (P.image_orderEmbOfFin_univ h)
  obtain a := counts L (by rw [q,h]) rfl c t
  exact ⟨c,by rwa [q] at a⟩

private def full (S : Finset Point) :=
  univ.filter fun i : Index => ∀ b, endpoints (i,b) ∈ S

private theorem full_eq (S : Finset Point) : inside (mate both anchor) S = group (full S) := by
  ext x
  obtain ⟨⟨i,b⟩,rfl⟩ := endpoints.surjective x
  rw [inside,mem_filter,mem,Equiv.symm_apply_apply,paired,full,mem_filter]
  cases b <;> simp [Bool.forall_bool,and_comm]

private theorem growth (c : Port) (T S : Finset Point) :
    (inside (mate both c) S).card ≤ (inside (mate both c) T).card + 2*(S \ T).card := by
  let m := mate both c
  have inc : inside m S ⊆ inside m T ∪ ((S \ T) ∪ (S \ T).image m) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    by_cases xT : x ∈ T
    · by_cases yT : m x ∈ T
      · exact mem_union_left _ (mem_filter.mpr ⟨xT,yT⟩)
      have e : m (m x) = x := (palette both).invol c x
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨v,yT⟩,e⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨u,xT⟩))
  apply le_trans (card_le_card inc)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add_left
  rw [two_mul]
  exact le_trans (card_union_le _ _) (Nat.add_le_add_left card_image_le _)

theorem gap (S : Finset Point) (n : S.card = 12) (k : 10 ≤ (inside (mate both anchor) S).card) :
    ∃ c : Port, 2 < (inside (mate both c) S).card ∧ (inside (mate both c) S).card < 10 := by
  rw [full_eq, size] at k
  obtain ⟨P,hP,num⟩ := exists_subset_card_eq (s := full S) (n := 5) (by omega)
  let T := group P
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨p,rfl⟩ := endpoints.surjective x
    have e := (mem _ _).mp hx
    rw [Equiv.symm_apply_apply] at e
    exact (mem_filter.mp (hP e)).2 p.2
  obtain ⟨c,v⟩ := five_edges P num
  have low : inside (mate both c) T ⊆ inside (mate both c) S :=
    fun _ hx => mem_filter.mpr ⟨sub (mem_filter.mp hx).1, sub (mem_filter.mp hx).2⟩
  have l := card_le_card low
  have u := growth c T S
  rw [card_sdiff_of_subset sub,n,show T.card = 10 by rw [show T = group P from rfl,size,num]] at u
  change (inside (mate both c) T).card = 4 at v
  exact ⟨c,by omega,by omega⟩

end WildExchange.Cycles.Obstruction
