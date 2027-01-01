import WildRedrawFaces
import WildFiveCollision

/-!
# Two ordinary edges keeping a common colour

An edge in a redrawn matching has both an old and a new colour.
Count pairs of ordinary edges sharing the same ordered pair of
different colours by applying the existing matching count on each
class of endpoints.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V]
  (F G : Factorization V C) (z : V)

def together (d p : C) :=
  (G.ends (pool z) d).filter fun x => F.mate p x = G.mate d x

def commonPairs (d p : C) := G.pairs (together F G z d p) d

theorem ordinary_ends (d : C) : F.ends (pool z) d = (pool z).erase (F.mate d z) := by
  ext x
  have eq : F.mate d x = z ↔ x = F.mate d z := by
    exact ⟨fun h => (F.invol d x).symm.trans (congrArg _ h),fun h => by rw [h,F.invol]⟩
  simp [pool,ends,eq,and_comm]

theorem ordinary_pairs (nv : Fintype.card V = 34) (d : C) :
    (G.pairs (pool z) d).card = 120 := by
  have eq := G.pairs_count (pool z) d
  rw [ordinary_ends,card_erase_of_mem (show G.mate d z ∈ pool z by simp [pool,G.ne]),
    size z nv] at eq
  omega

private theorem same (d p : C) :
    G.ends (together F G z d p) d = together F G z d p := by
  refine filter_eq_self.mpr fun x hx => ?_
  obtain ⟨h,e⟩ := mem_filter.mp hx
  obtain ⟨x₀,x₁⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨x₁,by rwa [G.invol]⟩,?_⟩
  rw [G.invol,← e,F.invol]

private theorem capacity (d p : C) :
    (together F G z d p).card ≤ 2 * (commonPairs F G z d p).card + 2 := by
  let n := (together F G z d p).card
  have eq := G.pairs_count (together F G z d p) d
  rw [same F G z d p] at eq
  change 8 * (commonPairs F G z d p).card = n * (n-2) at eq
  change n ≤ _
  by_cases h : 4 ≤ n
  · have bound := Nat.mul_le_mul_right (n-2) h
    omega
  by_cases small : n ≤ 2
  · omega
  rw [show n = 3 by omega] at eq
  omega

variable [Fintype C] [DecidableEq C] (S : Finset C)

/-- On a four-set, keep the ordered pairs (new, old) of distinct
redrawn colours that use exactly the same two edges there. -/
def aligned (Q : Finset V) :=
  (S ×ˢ S).filter fun a => a.2 ≠ a.1 ∧ Q ∈ commonPairs F G z a.1 a.2

variable {F G z S}

private theorem aligned_data {Q : Finset V} {a : C × C} (ha : a ∈ aligned F G z S Q) :
    Q ∈ quads z ∧ a.1 ∈ S ∩ G.doubles Q ∧ a.2 ∈ S ∩ F.doubles Q ∧
      ∀ x ∈ Q, F.mate a.2 x = G.mate a.1 x := by
  obtain ⟨inS,_,ok⟩ := mem_filter.mp ha
  obtain ⟨hd,hp⟩ := mem_product.mp inS
  obtain ⟨q,closed⟩ := mem_filter.mp ok
  obtain ⟨sub,four⟩ := mem_powersetCard.mp q
  have same := fun x hx => (mem_filter.mp (sub (show x ∈ Q from hx))).2
  have eq : F.ends Q a.2 = Q := by
    refine filter_eq_self.mpr fun x hx => ?_
    rw [same x hx]
    exact (mem_filter.mp (show x ∈ G.ends Q a.1 by rwa [closed])).2
  exact ⟨mem_powersetCard.mpr ⟨fun _ hx => (mem_filter.mp (mem_filter.mp (sub hx)).1).1,four⟩,
    mem_inter.mpr ⟨hd,mem_filter.mpr ⟨mem_univ _,by rw [closed,four]⟩⟩,
    mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,by rw [eq,four]⟩⟩,same⟩

theorem aligned_bound {Q : Finset V} (hq : Q ∈ quads z) :
    (aligned F G z S Q).card ≤ (S ∩ G.doubles Q).card ∧
    (aligned F G z S Q).card ≤ (S ∩ F.doubles Q).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by rw [(mem_powersetCard.mp hq).2]; decide)
  constructor
  · refine card_le_card_of_injOn Prod.fst (fun _ ha => (aligned_data ha).2.1) ?_
    intro a ha b hb e
    exact Prod.ext e (F.colour_mate_inj x (((aligned_data ha).2.2.2 x hx).trans
      ((congrArg (fun d => G.mate d x) e).trans ((aligned_data hb).2.2.2 x hx).symm)))
  · refine card_le_card_of_injOn Prod.snd (fun _ ha => (aligned_data ha).2.2.1) ?_
    intro a ha b hb e
    exact Prod.ext (G.colour_mate_inj x (((aligned_data ha).2.2.2 x hx).symm.trans
      ((congrArg (fun d => F.mate d x) e).trans ((aligned_data hb).2.2.2 x hx)))) e

omit [Fintype C] in
theorem aligned_sum (F G : Factorization V C) (z : V) (S : Finset C) :
    (∑ Q ∈ quads z, (aligned F G z S Q).card) =
      ∑ d ∈ S, ∑ p ∈ S.erase d, (commonPairs F G z d p).card := by
  simp only [aligned,card_filter]
  rw [sum_comm,sum_product]
  refine sum_congr rfl fun d _ => ?_
  rw [← filter_ne']
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  have sub : commonPairs F G z d p ⊆ quads z := by
    intro Q hQ
    obtain ⟨h,_⟩ := mem_filter.mp hQ
    exact powersetCard_mono (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1) h
  by_cases ne : p ≠ d
  · rw [ite_eq_left ne,← card_filter]
    apply congrArg Finset.card
    ext Q
    exact ⟨fun h => (mem_filter.mp h).2.2,fun h => mem_filter.mpr ⟨sub h,ne,h⟩⟩
  simp [ne]

variable (h : FromSteiner F G z S)
include h

private theorem class_sum {d : C} (hd : d ∈ S) :
    (∑ p ∈ S.erase d, (together F G z d p).card) + (kept F G z d).card = 32 := by
  have diag : kept F G z d = together F G z d d := by
    rw [kept,together,ordinary_ends,h.names]
    exact filter_congr fun _ _ => eq_comm
  rw [diag,sum_erase_add _ (fun p => (together F G z d p).card) hd]
  let p := fun x => F.colour x (G.mate d x)
  have maps : Set.MapsTo p (G.ends (pool z) d : Set V) S := by
    intro x _
    by_contra no
    have eq := (F.edge (p x) _ _ (G.ne d x).symm).mp rfl
    rw [← h.keep _ no] at eq
    exact no ((G.colour_mate_inj x eq).symm ▸ hd)
  have row (a) (_ : a ∈ S) : together F G z d a = (G.ends (pool z) d).filter (p · = a) :=
    filter_congr fun x _ => (F.edge a _ _ (G.ne d x).symm).symm
  have eq : (∑ a ∈ S, (together F G z d a).card) = (G.ends (pool z) d).card := by
    rw [card_eq_sum_card_fiberwise maps]
    exact sum_congr rfl fun a ha => congrArg Finset.card (row a ha)
  rw [ordinary_ends,card_erase_of_mem (show G.mate d z ∈ pool z by simp [pool,G.ne]),
    size z h.size] at eq
  exact eq

theorem FromSteiner.aligned_total :
    16 * S.card ≤ (∑ Q ∈ quads z, (aligned F G z S Q).card) +
      S.card * (S.card - 1) + unchanged F G z S := by
  have row (d) (hd : d ∈ S) :
      32 ≤ 2 * (∑ p ∈ S.erase d, (commonPairs F G z d p).card) +
        (S.card - 1) * 2 + (kept F G z d).card := by
    have le := sum_le_sum (s := S.erase d) fun p _ => capacity F G z d p
    rw [sum_add_distrib,← mul_sum,sum_const_nat (fun _ _ => rfl),card_erase_of_mem hd] at le
    exact (class_sum h hd).symm.le.trans (Nat.add_le_add_right le _)
  have all := sum_le_sum row
  rw [sum_const_nat (fun _ _ => rfl),sum_add_distrib,sum_add_distrib,
    ← mul_sum,← aligned_sum,endpoints F G z S h.names,sum_const_nat (fun _ _ => rfl),
    ← Nat.mul_assoc S.card] at all
  omega

end WildFour.Factorization.Rooted.Design.Redraw
