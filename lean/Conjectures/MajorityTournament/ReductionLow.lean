module

public import Conjectures.MajorityTournament.Basic

/-!
# A reduction at a vertex of outdegree at most two

Use the vertex itself to stand for a contracted pair, deleting its partner.
All other arcs between remaining vertices are unchanged.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical
variable {α : Type*}

namespace Reduction

/-- Positive when the row has more nonmatches than matches on this set. -/
def bal (S : Finset α) (G : α → α → Prop) (c : α → Color) (u : α) (j : Color) : ℤ :=
  (deg S G u : ℤ) - 2 * hits S G c u j

def point (p : Prop) (i j : Color) : ℤ := if p then (if i = j then -1 else 1) else 0

theorem valid_iff (S : Finset α) (G : α → α → Prop) (c : α → Color) (u : α) :
    ValidAt S G c u ↔ 0 ≤ bal S G c u (c u) := by
  unfold ValidAt bal
  omega

theorem hits_le (S : Finset α) (G : α → α → Prop) (c : α → Color) (u : α) (j : Color) :
    hits S G c u j ≤ deg S G u := card_filter_le _ _

theorem hits_pair (S : Finset α) (G : α → α → Prop) (c : α → Color)
    (u : α) {i j : Color} (ne : i ≠ j) :
    hits S G c u i + hits S G c u j ≤ deg S G u := by
  let A := (wins S G u).filter fun v => c v = i
  let B := (wins S G u).filter fun v => c v = j
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun _ h₁ h₂ => ne ?_
    exact (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
  have hs : A ∪ B ⊆ wins S G u := union_subset (filter_subset _ _) (filter_subset _ _)
  change A.card + B.card ≤ (wins S G u).card
  rw [← card_union_of_disjoint hd]
  exact card_le_card hs

theorem deg_ins {S : Finset α} {v : α} (hv : v ∉ S) (G : α → α → Prop) (u : α) :
    deg (insert v S) G u = deg S G u + if G u v then 1 else 0 := by
  unfold deg wins
  rw [filter_insert]
  split
  · exact card_insert_of_notMem fun h => hv (mem_filter.mp h).1
  · simp

theorem bal_ins {S : Finset α} {v : α} (hv : v ∉ S) (G : α → α → Prop)
    (c : α → Color) (u : α) (j : Color) :
    bal (insert v S) G c u j = point (G u v) (c v) j + bal S G c u j := by
  unfold bal
  rw [deg_ins hv]
  have hn : v ∉ (wins S G u).filter (fun z => c z = j) :=
    fun h => hv (mem_filter.mp (mem_filter.mp h).1).1
  unfold hits wins at *
  rw [filter_insert (G u)]
  by_cases hg : G u v
  · simp only [hg, ite_true, filter_insert, point]
    split
    · rw [card_insert_of_notMem hn]
      omega
    · omega
  · simp [hg, point]

theorem bal_congr {S : Finset α} {G H : α → α → Prop} {c d : α → Color}
    {u : α} {j : Color} (hg : ∀ z ∈ S, G u z ↔ H u z)
    (hc : ∀ z ∈ S, G u z → c z = d z) :
    bal S G c u j = bal S H d u j := by
  have e₁ : wins S G u = wins S H u := filter_congr hg
  have e₂ : (wins S G u).filter (fun z => c z = j) =
      (wins S G u).filter (fun z => d z = j) := by
    refine filter_congr fun z hz => ?_
    rw [hc z (mem_filter.mp hz).1 (mem_filter.mp hz).2]
  unfold bal deg hits
  rw [e₂, e₁]

theorem two_other (i : Color) :
    ∃ j k : Color, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  revert i
  decide

theorem choose_other (S : Finset α) (G : α → α → Prop) (c : α → Color)
    (u : α) (i : Color) : ∃ j : Color, j ≠ i ∧ 0 ≤ bal S G c u j := by
  obtain ⟨j,k,hj,hk,hjk⟩ := two_other i
  by_cases ha : 0 ≤ bal S G c u j
  · exact ⟨j,hj,ha⟩
  refine ⟨k,hk,?_⟩
  have h := hits_pair S G c u hjk
  unfold bal at *
  omega

def proxy (G : α → α → Prop) (x y u v : α) : Prop :=
  if v = x then u ≠ x ∧ G u x ∧ ¬ G u y
  else if u = x then ¬ (G v x ∧ ¬ G v y)
  else G u v

theorem proxy_tournament {V : Finset α} {G : α → α → Prop} (ht : Tournament V G)
    (x y : α) : Tournament (V.erase y) (proxy G x y) := by
  constructor
  · intro u hu
    have h := ht.loopless u (mem_erase.mp hu).2
    by_cases hux : u = x <;> simp [proxy, hux, h]
  · intro u hu v hv huv
    have h := ht.pair u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv
    by_cases hux : u = x
    · subst u
      simp [proxy, huv.symm]
    by_cases hvx : v = x
    · subst v
      simp [proxy, hux]
    simp [proxy, hux, hvx, h]

/-- A successor dominating all the other successors, or any partner at a sink. -/
theorem low_partner {V : Finset α} {G : α → α → Prop} (ht : Tournament V G)
    {x : α} (hx : x ∈ V) (hd : deg V G x ≤ 2)
    (other : ∃ y ∈ V, y ≠ x) :
    ∃ y ∈ V, y ≠ x ∧ (deg V G x = 0 ∨ G x y) ∧
      ∀ v ∈ V, v ≠ x → v ≠ y → G v y → G v x := by
  let A := wins V G x
  have hchoice : ∃ y ∈ V, y ≠ x ∧ (deg V G x = 0 ∨ G x y) ∧
      ∀ v ∈ A, v ≠ y → G y v := by
    have hm : ∀ v ∈ A, v ∈ V ∧ G x v ∧ v ≠ x := by
      intro v hv
      obtain ⟨hv,hg⟩ := mem_filter.mp hv
      exact ⟨hv,hg,fun he => ht.loopless x hx (he ▸ hg)⟩
    change A.card ≤ 2 at hd
    have cases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    rcases cases with h|h|h
    · obtain ⟨y,hy,hyx⟩ := other
      refine ⟨y,hy,hyx,Or.inl h,?_⟩
      simp [card_eq_zero.mp h]
    · obtain ⟨y,e⟩ := card_eq_one.mp h
      obtain ⟨hy,hg,hyx⟩ := hm y (by simp [e])
      refine ⟨y,hy,hyx,Or.inr hg,?_⟩
      simp [e]
    · obtain ⟨u,v,huv,e⟩ := card_eq_two.mp h
      obtain ⟨hu,hgu,hux⟩ := hm u (by simp [e])
      obtain ⟨hv,hgv,hvx⟩ := hm v (by simp [e])
      by_cases hg : G u v
      · refine ⟨u,hu,hux,Or.inr hgu,?_⟩
        simp [e, hg]
      · have hk := (ht.pair v hv u hu huv.symm).mpr hg
        refine ⟨v,hv,hvx,Or.inr hgv,?_⟩
        simp [e, hk]
  obtain ⟨y,hy,hyx,hg,hrest⟩ := hchoice
  refine ⟨y,hy,hyx,hg,?_⟩
  intro v hv hvx hvy hvy'
  apply (ht.pair v hv x hx hvx).mpr
  intro hxv
  exact (ht.pair v hv y hy hvy).mp hvy' (hrest v (mem_filter.mpr ⟨hv,hxv⟩) hvy)

theorem proxy_outside {V : Finset α} {G : α → α → Prop} {x y v : α}
    (hx : x ∈ V) (hy : y ∈ V) (hyx : y ≠ x) (hvx : v ≠ x) (hvy : v ≠ y)
    (hlink : G v y → G v x) {c d : α → Color} (hc : ∀ z, z ≠ y → d z = c z)
    (hd : d y ≠ c x) (h : ValidAt (V.erase y) (proxy G x y) c v) :
    ValidAt V G d v := by
  let S := (V.erase y).erase x
  have h₁ : bal S G d v (c v) = bal S (proxy G x y) c v (c v) := by
    apply bal_congr
    · intro z hz
      simp [proxy, (mem_erase.mp hz).1, hvx]
    · intro z hz _
      exact hc z (mem_erase.mp (mem_erase.mp hz).2).1
  have hx' : x ∈ V.erase y := mem_erase.mpr ⟨hyx.symm,hx⟩
  have h₂ := (valid_iff _ _ _ _).mp h
  rw [← insert_erase hx', bal_ins (notMem_erase _ _)] at h₂
  rw [valid_iff, hc v hvy, ← insert_erase hy, bal_ins (notMem_erase _ _),
      ← insert_erase hx', bal_ins (notMem_erase _ _), h₁, hc x hyx.symm]
  by_cases gx : G v x <;> by_cases gy : G v y <;>
    by_cases a : c x = c v <;> by_cases b : d y = c v <;>
    simp [proxy, hvx, gx, gy, point, a, b] at h₂ ⊢ <;> first | omega | grind

end Reduction

open Reduction

/-- Inductive reduction at a vertex with at most two successors. -/
theorem reductionLow {α : Type*} (V : Finset α) (G : α → α → Prop)
    (ht : Tournament V G)
    (small : ∀ (W : Finset α) (H : α → α → Prop), W.card < V.card →
      Tournament W H → Colorable W H)
    {x : α} (hx : x ∈ V) (hd : deg V G x ≤ 2) : Colorable V G := by
  by_cases other : ∃ y ∈ V, y ≠ x
  · obtain ⟨y,hy,hyx,hchoice,hlink⟩ := low_partner ht hx hd other
    obtain ⟨c,hc⟩ := small _ _ (card_erase_lt_of_mem hy) (proxy_tournament ht x y)
    obtain ⟨j,hj,hgood⟩ := choose_other V G c y (c x)
    let d : α → Color := fun v => if v = y then j else c v
    have hold : ∀ v, v ≠ y → d v = c v := fun v hv => ite_eq_right hv
    have hnew : d y = j := ite_eq_left rfl
    refine ⟨d,?_⟩
    intro v hv
    by_cases ev : v = y
    · subst v
      rw [valid_iff, hnew]
      suffices h : bal V G d y j = bal V G c y j by simpa [h] using hgood
      refine bal_congr (fun _ _ => Iff.rfl) ?_
      intro z _ hg
      exact hold z (fun he => ht.loopless y hy (he ▸ hg))
    by_cases ex : v = x
    · subst v
      have h0 := hits_le (V.erase y) G d x (d x)
      have h1 : deg V G x = deg (V.erase y) G x + if G x y then 1 else 0 := by
        simpa only [insert_erase hy] using deg_ins (notMem_erase y V) G x
      have h2 : d y ≠ d x := by rw [hnew,hold x hyx.symm]; exact hj
      rw [valid_iff, ← insert_erase hy, bal_ins (notMem_erase _ _)]
      unfold bal
      rcases hchoice with he|he
      · by_cases hxy : G x y <;> simp [point,hxy,h2] at h1 ⊢ <;> omega
      · simp [point,he,h2] at h1 ⊢
        omega
    exact proxy_outside hx hy hyx ex ev (hlink v hv ex ev) hold (by rw [hnew]; exact hj)
      (hc v (mem_erase.mpr ⟨ev,hv⟩))
  · refine ⟨fun _ => 0,?_⟩
    intro v hv
    have only : ∀ z ∈ V, z = x := fun z hz => by
      by_contra ne
      exact other ⟨z,hz,ne⟩
    have h0 : wins V G v = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hz,hg⟩ := mem_filter.mp hz
      have eq := (only z hz).trans (only v hv).symm
      exact ht.loopless v hv (eq ▸ hg)
    simp [ValidAt, hits, deg, h0]

end MajorityTournament
