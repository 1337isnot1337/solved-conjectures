module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Match.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Experiment

/-! Adjacent stages use the same radix even when their top digits
start at different positions. The left diagonal estimate is retained
for the case when the two stages coincide. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Word
open Digit

def Matched (U V : Word) (q : ℕ) (ε P : ℝ) (z r : ℕ) : Prop :=
  ∃ (F G : Tile q) (hf : F.Periodic) (hg : G.Periodic),
    U = ⟨q,F,hf⟩ ∧ V = ⟨q,G,hg⟩ ∧ F.Controlled G ε P z r ∧ (F.table F).LocalBound Eq P

variable {U V W Y : Word} {q t z r z' r' w : ℕ} {ε P P' C : ℝ}

theorem Matched.add (h : U.Matched V q ε P z r) (h' : W.Matched Y t ε P' z' r')
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (U.join W).Matched (V.join Y) (q*t) ε (P*P') (z+z') (r*r') := by
  obtain ⟨F,G,hf,hg,rfl,rfl,hfg,hb⟩ := h
  obtain ⟨F',G',hf',hg',rfl,rfl,hfg',hb'⟩ := h'
  exact ⟨_,_,hf.join hf',hg.join hg',rfl,rfl,hfg.join hfg' he he',Tile.loops_join hb hb'⟩

theorem Matched.mono (h : U.Matched V q ε P z r) (hp : P ≤ P') :
    U.Matched V q ε P' z r := by
  obtain ⟨F,G,hf,hg,rfl,rfl,hfg,hb⟩ := h
  exact ⟨_,_,hf,hg,rfl,rfl,hfg.mono hp le_rfl,hb.mono hp⟩

private theorem rows_pos {α β : Type*} (D : Labeled α β) (hd : 0 < D.q) :
    0 < #D.rows := card_pos.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr hd)⟩

theorem common (h : U.tile.Good ε C) (he : 0 ≤ ε) (he' : ε ≤ 1) (hq : U.q = 2^w) :
    ∃ r : ℕ, 0 < r ∧ log r ≤ (1 + 2*ε*w)*log 2 ∧ U.Matched U (2^w) ε (2*C) 1 r := by
  let b := #(U.tile.table U.tile).rows
  have hb : 0 < b := rows_pos (U.tile.table U.tile) U.pos
  refine ⟨b*(b*2),by positivity,?_,?_⟩
  · have hb' := Nat.cast_pos (α := ℝ) |>.mpr hb
    have hl : log b ≤ ε * log (U.q:ℝ) := h.records
    rw [hq,log_power_two] at hl
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul hb'.ne' (by positivity),
      log_mul hb'.ne' (by norm_num)]
    linarith
  rw [← hq]
  exact ⟨_,_,U.periodic,U.periodic,rfl,rfl,h.common he le_rfl he',h.localBound he' _⟩

theorem left_free (h : U.tile.Good ε C) (hq : U.q = 2^w) :
    (free w).Matched U (2^w) ε (2*C) 0 (2^w) := by
  have he : free w = ⟨U.q,Tile.free _ U.pos,Tile.periodic_free _⟩ := by
    refine ext hq.symm ?_ ?_
    · intro x
      change x ∈ range (2^w) ↔ x ∈ range U.q
      rw [hq]
    intro x
    change x % (2^w) = x % U.q
    rw [hq]
  rw [he,← hq]
  exact ⟨_,_,Tile.periodic_free _,U.periodic,rfl,rfl,
    Tile.left_free U.tile h.scale_lo (h.scale_hi.trans (by linarith [h.cap])) ε,
    (Tile.loops_free _).mono (by linarith [h.cap])⟩

theorem right_free (h : U.tile.Good ε C) (he : ε ≤ 1) (hq : U.q = 2^w) :
    U.Matched (free w) (2^w) ε (2*C) 0 (2^w) := by
  have heq : free w = ⟨U.q,Tile.free _ U.pos,Tile.periodic_free _⟩ := by
    refine ext hq.symm ?_ ?_
    · intro x
      change x ∈ range (2^w) ↔ x ∈ range U.q
      rw [hq]
    intro x
    change x % (2^w) = x % U.q
    rw [hq]
  rw [heq,← hq]
  exact ⟨_,_,U.periodic,Tile.periodic_free _,rfl,rfl,
    Tile.right_free U.tile h.scale_lo (h.scale_hi.trans (by linarith [h.cap])) ε,h.localBound he _⟩

theorem both_free (hC : 1 ≤ C) (w : ℕ) (ε : ℝ) :
    (free w).Matched (free w) (2^w) ε (2*C) 0 (2^w) :=
  Matched.mono ⟨_,_,(free w).periodic,(free w).periodic,rfl,rfl,Tile.both_free _ ε,
    Tile.loops_free _⟩ (by linarith)

end Erdos66.Word
