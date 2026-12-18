import Conjectures.HHPGapBasis
import Conjectures.HHPGapExtend

/-! # Distinct extra words, translation by retained markers, and eventual coverage -/

namespace HHPGap
open Finset Filter

variable {q t j : ℕ}

theorem choose_extra (e : List ℕ) (he : ∀ i ∈ e, i < 10) :
    ∃ w, Bundle w ∧ types w = e := by
  induction e with
  | nil => exact ⟨[],⟨by simp,by simp⟩,rfl⟩
  | cons i e ih =>
    obtain ⟨hi,h'⟩ := List.forall_mem_cons.mp he
    obtain ⟨w,hw,rfl⟩ := ih h'
    obtain ⟨x,hx,hv⟩ := Word.large hi (w.toFinset.sup Prod.snd)
    have hn : (i,x) ∉ w := fun h => hx.not_ge (le_sup (f := Prod.snd) (List.mem_toFinset.mpr h))
    exact ⟨(i,x)::w,⟨List.nodup_cons.mpr ⟨hn,hw.1⟩,List.forall_mem_cons.mpr
      ⟨⟨hi,hv⟩,hw.2⟩⟩,rfl⟩

theorem choose_free {p : List ℕ} (hp : Free p) (n : ℕ) :
    ∃ w, Bundle w ∧ types w = p ∧ values w = n := by
  rcases hp with ⟨hl,hnd,hlt,hc⟩
  have h4 : ∃ a b c d, p = [a,b,c,d] := by
    rcases p with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩⟩⟩ <;> simp at hl
    exact ⟨_,_,_,_,rfl⟩
  obtain ⟨a,b,c,d,rfl⟩ := h4
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true] at hlt
  obtain ⟨ha,hb,hc',hd⟩ := hlt
  obtain ⟨x,y,z,u,hx,hy,hz,hu,he⟩ := four_words ha hb hc' hd hc n
  refine ⟨[(a,x),(b,y),(c,z),(d,u)],⟨List.Nodup.of_map Prod.fst hnd,?_⟩,rfl,?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨⟨ha,hx⟩,⟨hb,hy⟩,⟨hc',hz⟩,⟨hd,hu⟩⟩
  · simpa [values,add_assoc] using he

theorem bundle_append {p e : List Letter} (hp : Bundle p) (he : Bundle e)
    (hd : ∀ i ∈ types e, i ∉ types p) : Bundle (p++e) := by
  refine ⟨hp.1.append he.1 ?_,List.forall_mem_append.mpr ⟨hp.2,he.2⟩⟩
  rw [List.disjoint_left]
  intro a ha ha'
  exact hd a.1 (List.mem_map_of_mem ha') (List.mem_map_of_mem ha)

theorem residue (hq : 24 ≤ q) (h : FullTable t j q) (r : ℕ) :
    ∀ᶠ x : ℕ in atTop, x % 900 = r % 900 →
      (4+t)+q*x ∈ sums (basis q) (q-j+(4+t)) := by
  let d := (r + 900 - total q % 900) % 900
  obtain ⟨p,e,w,hp,_,he,he',hw,hnd,hw',hmod⟩ := h d (Nat.mod_lt _ (by decide))
  let s := range q \ w.toFinset
  have hsub : w.toFinset ⊆ range q := fun i hi => mem_range.mpr (hw' i (List.mem_toFinset.mp hi))
  have hcard : s.card = q-j := by
    unfold s
    rw [card_sdiff_of_subset hsub,
      card_range,List.toFinset_card_of_nodup hnd,hw]
  have hsum : weight s + markers w = total q := by
    simpa only [weight, s, markers, total, List.sum_toFinset val hnd] using
      sum_sdiff (f := val) hsub
  obtain ⟨v,hv,hve⟩ := choose_extra e (fun i hi => (he' i hi).1)
  let a := weight s + labels (p++e) + 900*values v
  filter_upwards [eventually_ge_atTop a] with x hx hx'
  have hcon : a % 900 = x % 900 := by
    unfold a
    unfold d at hmod
    omega
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hx).mp hcon
  obtain ⟨u,hu,hup,hb'⟩ := choose_free hp b
  have hbun : Bundle (u++v) := by
    apply bundle_append hu hv
    rw [hve,hup]
    exact fun i hi => (he' i hi).2
  have ht : types (u++v) = p++e := by
    rw [types,List.map_append]
    exact congrArg₂ List.append hup hve
  have hl : (u++v).length = 4+t := by
    have hh := congrArg List.length ht
    simpa only [types,List.length_map,List.length_append,hp.1,he] using hh
  apply join_sum hq (s := s) sdiff_subset hbun (by rw [hl,hcard])
  rw [hl,ht, show values (u++v) = values u + values v by simp [values],hb']
  congr 2
  unfold a at hb hx
  omega

theorem fill_class (hq : 24 ≤ q) (h : FullTable t j q) :
    ∀ᶠ n : ℕ in atTop, n % q = (4+t) % q →
      n ∈ sums (basis q) (q-j+(4+t)) := by
  have h₁ : ∀ᶠ x : ℕ in atTop, ∀ r : Fin 900, x % 900 = r.val % 900 →
      (4+t)+q*x ∈ sums (basis q) (q-j+(4+t)) :=
    eventually_all.mpr fun r => residue hq h r.val
  obtain ⟨b,hb⟩ := eventually_atTop.1 h₁
  filter_upwards [eventually_ge_atTop ((4+t)+q*b)] with n hn hmod
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' (by omega : 4+t ≤ n)).mp hmod.symm
  have hxb : b ≤ x := le_of_mul_le_mul_left (by omega : q*b ≤ q*x) (by omega)
  rw [show n = (4+t)+q*x by omega]
  exact hb x hxb ⟨x%900,Nat.mod_lt _ (by decide)⟩ (Nat.mod_mod ..).symm

end HHPGap
