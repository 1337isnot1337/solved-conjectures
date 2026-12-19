module

public import Conjectures.MajorityTournament.RepairAssignment

/-!
# Moving to a reply board

Expose one blocker of the proposed double move. One of its two alternative
colours is safe. Since flags were displayed, the other exceeds the quota
by at most one. In replies we return to the initial colouring and permit
at most one entrant of each colour.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Repair
open Finset
open scoped Classical

variable {α : Type*} {V : Finset α} {G : α → α → Prop} {c : α → Color}
  {f : ℕ → α} {z : ℕ} {b : Board} {a n : ℕ} {j q : Color} {w : α}
  {hit miss : Row → Bool}

def appendVertex (f : ℕ → α) (n : ℕ) (w : α) (i : ℕ) := if i = n then w else f i

theorem Blocker.ne (hw : Blocker V G c f b a j w) {x : Row} (hx : x ∈ b.cells) :
    w ≠ vertex f x := fun h => hw.out (mem_shown.mpr ⟨x,hx,h.symm⟩)

theorem Blocker.safe (_hw : Blocker V G c f b a j w) :
    hits V G c w (other₁ j) ≤ deg V G w / 2 ∨
    hits V G c w (other₂ j) ≤ deg V G w / 2 := by
  have hn : ∀ k, other₁ k ≠ other₂ k := by decide
  have h := two_hits V G c w (hn j)
  omega

theorem Blocker.near (hw : Blocker V G c f b a j w) (hf : ¬ flagged V G c w)
    (k : Color) (hk : k ≠ j) :
    hits V G c w k ≤ deg V G w / 2 + 1 := by
  have hne : k ≠ c w := hw.old ▸ hk
  have h := two_hits V G c w hne
  have hh := hw.one
  have hneq : hits V G c w k ≠ deg V G w / 2 + 2 :=
    fun e => hf ⟨hh,k,hne,e⟩
  unfold slack at hh
  omega

theorem Sound.enlarge (hb : Sound V G c f z b)
    (hw : Blocker V G c f b a j w) (hf : ¬ flagged V G c w)
    (hsize : ∀ x ∈ b.cells, x.idx < n)
    (hq : hits V G c w q ≤ deg V G w / 2)
    (hh : ∀ x ∈ b.cells, hit x = true → G w (vertex f x))
    (hm : ∀ x ∈ b.cells, miss x = true → G (vertex f x) w) :
    Sound V G c (appendVertex f n w) z (extend b n j q hit miss) := by
  let t : Row := ⟨n,j,3⟩
  let f' := appendVertex f n w
  have hn (x) (hx : x ∈ b.cells) : x.idx ≠ n := (hsize x hx).ne
  have hnew : vertex f' t = w := by simp [vertex,f',t,appendVertex]
  have ho (x) (hx : x ∈ b.cells) : vertex f' x = vertex f x := by
    simp [vertex,f',appendVertex,hn x hx]
  have hmap : (extend b n j q hit miss).cells.map (vertex f') =
      w :: b.cells.map (vertex f) := by
    change (t :: b.cells).map (vertex f') = _
    rw [List.map_cons,hnew,List.map_congr_left ho]
  change Sound V G c f' z _
  refine ⟨hb.top,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hmap,List.nodup_cons]
    exact ⟨fun h => hw.out (List.mem_toFinset.mpr h),hb.nd⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [hnew]
      exact hw.mem
    rw [ho x hx]
    exact hb.mem x hx
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [hnew]
      exact hw.old
    rw [ho x hx]
    exact hb.old x hx
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [hnew,hw.one]
      rfl
    rw [ho x hx]
    exact hb.tier x hx
  · intro x hx hout
    apply hb.outside x hx
    unfold shown at *
    rw [hmap] at hout
    exact fun he => hout (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_toFinset.mp he)))
  · intro x hx y hy hne harc
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · exact (hne rfl).elim
    · rw [hnew,ho _ hy]
      apply hh y hy
      by_contra he
      simp [extend,he] at harc
    · rw [ho _ hx,hnew]
      apply hm x hx
      by_contra he
      simp [extend,hn x hx,he] at harc
    rw [ho _ hx,ho _ hy]
    exact hb.arc x hx y hy hne (by simpa [extend,hn x hx,hn y hy] using harc)
  · intro x hx k hs
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [hnew]
      have he : k = q := by simpa [extend] using hs
      rw [he]
      exact hq
    rw [ho x hx]
    exact hb.sure _ hx _ (by simpa [extend,hn x hx] using hs)
  intro x hx hnear k hk
  rcases List.mem_cons.mp hx with rfl|hx
  · rw [hnew]
    exact hw.near hf k hk
  rw [ho _ hx]
  exact hb.near _ hx (by simpa [extend,hn x hx] using hnear) k hk

theorem Sound.reply_ok (hb : Sound V G c f z b) (ht : Tournament V G)
    (hw : Blocker V G c f b a j w) (hf : ¬ flagged V G c w)
    (hsize : ∀ x ∈ b.cells, x.idx < n) (hq : hits V G c w q ≤ deg V G w / 2)
    (hh : ∀ x ∈ b.cells, hit x = true → G w (vertex f x))
    (hm : ∀ x ∈ b.cells, miss x = true → G (vertex f x) w)
    {r : Reply} (h : (replyMask b n j q hit miss r).testBit z = true) :
    WithinFour V G c := by
  induction r generalizing hit miss with
  | leaf u =>
    rw [replyMask] at h
    exact (hb.enlarge hw hf hsize hq hh hm).single_ok ht h
  | ask i yes no hy hn =>
    rw [replyMask,Nat.testBit_and,Bool.and_eq_true] at h
    by_cases hg : G w (f i)
    · refine hy ?_ hm h.1
      intro x hx he
      rw [Bool.or_eq_true] at he
      rcases he with hh'|he'
      · exact hh x hx hh'
      simpa [vertex,beq_iff_eq.mp he'] using hg
    refine hn hh ?_ h.2
    intro x hx he
    rw [Bool.or_eq_true] at he
    rcases he with hm'|he'
    · exact hm x hx hm'
    apply (ht.pair _ (hb.mem _ hx) w hw.mem (hw.ne hx).symm).mpr
    simpa [vertex,beq_iff_eq.mp he'] using hg

end MajorityTournament.Repair
