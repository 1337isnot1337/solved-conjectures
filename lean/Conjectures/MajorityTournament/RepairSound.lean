module

public import Conjectures.MajorityTournament.RepairReply

/-!
# Soundness of repair certificates

A question about a colour count has a definite answer in the original
tournament. Both answers have to succeed at the same bit of the table.
If a tight row exceeds its quota at one alternative, it has no wins of
the remaining colour. This can force a win for a newly displayed blocker.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Repair
open Finset
open scoped Classical

variable {α : Type*} {V : Finset α} {G : α → α → Prop} {c : α → Color}
  {f : ℕ → α} {z n : ℕ} {b : Board} {ts : List ℕ}
  {h : Option Query}

def Honest (V : Finset α) (G : α → α → Prop) (c : α → Color) (f : ℕ → α) :
    Option Query → Prop
  | none => True
  | some q => q.ok = true ↔ hits V G c (f q.i) q.c ≤ deg V G (f q.i) / 2

theorem Honest.answer (hh : Honest V G c f h) {x : Row} {j : Color}
    (he : assured h x j = true) :
    hits V G c (vertex f x) j ≤ deg V G (vertex f x) / 2 := by
  cases h with
  | none => simp [assured] at he
  | some q =>
    simp only [assured,Bool.and_eq_true,beq_iff_eq] at he
    rw [Honest] at hh
    obtain ⟨⟨ht,hi⟩,hj⟩ := he
    simpa only [vertex,hi,hj] using hh.mp ht

theorem Sound.exclusion (hb : Sound V G c f z b) (ht : Tournament V G)
    (hh : Honest V G c f h) {a : ℕ} {j : Color} {w : α}
    (hw : Blocker V G c f b a j w)
    {x : Row} (hx : x ∈ b.cells) (he : excluded h x j = true) :
    G w (vertex f x) := by
  cases h with
  | none => simp [excluded] at he
  | some q =>
    simp only [excluded,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at he
    obtain ⟨⟨⟨⟨⟨hno,hi⟩,htier⟩,hne⟩,hq⟩,hold⟩ := he
    rw [Honest] at hh
    have habs : ¬ hits V G c (vertex f x) q.c ≤ deg V G (vertex f x) / 2 := by
      intro ha
      have ht := hh.mpr (by simpa only [vertex,hi] using ha)
      simp [ht] at hno
    apply (ht.pair w hw.mem _ (hb.mem _ hx) (hw.ne hx)).mpr
    intro hg
    have hpos : 0 < hits V G c (vertex f x) j := card_pos.mpr
      ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨hw.mem,hg⟩,hw.old⟩⟩
    have hsum := three_hits V G c (vertex f x) hq hold hne
    have hsl := hb.tier x hx
    unfold slack at hsl
    rw [hb.old _ hx,htier] at hsl
    omega

theorem Sound.double_ok (hb : Sound V G c f z b) (ht : Tournament V G)
    (hh : Honest V G c f h) (hs : ∀ x ∈ b.cells, x.idx < n)
    (hf : ∀ w ∈ V, w ∉ shown b f → ¬ flagged V G c w)
    {d : Double} (hsu : (doubleMask b h n d).testBit z = true) :
    WithinFour V G c := by
  unfold doubleMask at hsu
  simp only [Nat.testBit_and,Bool.and_eq_true] at hsu
  obtain ⟨⟨hp,h1⟩,h2⟩ := hsu
  rcases hb.assignment_ok ht hp with ok|⟨j,w,he,hw⟩
  · exact ok
  cases Option.some.inj he
  have win (x) (hx : x ∈ b.cells) (hy : (enters d.plan d.dest x || excluded h x d.dest) = true) :
      G w (vertex f x) := by
    rw [Bool.or_eq_true] at hy
    exact hy.elim (hw.win x hx) (hb.exclusion ht hh hw hx)
  have lose (x) (hx : x ∈ b.cells) (hy : exits d.plan d.dest x = true) :
      G (vertex f x) w :=
    (ht.pair _ (hb.mem _ hx) w hw.mem (hw.ne hx).symm).mpr (hw.lose x hx hy)
  rcases hw.safe with hq|hq
  · exact hb.reply_ok ht hw (hf w hw.mem hw.out) hs hq win lose h1
  exact hb.reply_ok ht hw (hf w hw.mem hw.out) hs hq win lose h2

theorem idx_lt {x : Row} (hx : x ∈ rows ts) : x.idx < ts.length := by
  obtain ⟨⟨t,i⟩,hi,rfl⟩ := List.mem_map.mp hx
  simpa using (List.mem_zipIdx hi).2.1

def Guard (V : Finset α) (G : α → α → Prop) (c : α → Color) (f : ℕ → α)
    (ts : List ℕ) : Prop :=
  allowDouble ts = true → ∀ w ∈ V, w ∉ shown (initial ts none) f → ¬ flagged V G c w

theorem Sound.moves_ok (hb : Sound V G c f z (initial ts none)) (ht : Tournament V G)
    (hf : Guard V G c f ts) (hh : Honest V G c f h)
    {m : Moves} (hs : (movesMask ts h m).testBit z = true) :
    WithinFour V G c := by
  have hi : Sound V G c f z (initial ts h) :=
    ⟨hb.top,hb.nd,hb.mem,hb.old,hb.tier,hb.outside,hb.arc,
      fun _ _ _ he => hh.answer he, hb.near⟩
  unfold movesMask at hs
  rw [Nat.testBit_or,Bool.or_eq_true,bit_anyMask] at hs
  rcases hs with ⟨a,_,ha⟩|hs
  · exact hi.single_ok ht ha
  split at hs
  case isFalse => simp at hs
  rename_i hd
  obtain ⟨d,_,hcheck⟩ := bit_anyMask.mp hs
  exact hi.double_ok ht hh (fun _ hx => idx_lt hx) (hf hd) hcheck

theorem Sound.certificate (hb : Sound V G c f z (initial ts none)) (ht : Tournament V G)
    (hf : Guard V G c f ts)
    {cert : Certificate} (hc : check ts cert = true) : WithinFour V G c := by
  have hfull : (full (triangle ts.length)).testBit z = true := hb.top
  unfold check at hc
  rw [← eq_of_beq hc,Nat.testBit_or,Bool.or_eq_true,bit_anyMask] at hfull
  rcases hfull with h|⟨q,_,h⟩
  · exact hb.moves_ok ht hf (h := none) trivial h
  rw [branchMask,Nat.testBit_and,Bool.and_eq_true] at h
  by_cases hq : hits V G c (f q.idx) q.dest ≤ deg V G (f q.idx) / 2
  · exact hb.moves_ok ht hf (h := some ⟨q.idx,q.dest,true⟩) (by simp [Honest,hq]) h.1
  exact hb.moves_ok ht hf (h := some ⟨q.idx,q.dest,false⟩) (by simp [Honest,hq]) h.2

end MajorityTournament.Repair
