import Conjectures.Asides.Xkcd2529Classes
import Conjectures.Asides.Xkcd2529Deficit

/-! # Concatenating bridges with a common displacement -/

namespace MarbleWalk.Perfect
open Finset Bridges
open scoped Classical
noncomputable section

def combine (X Y : Finset Path) := (X ×ˢ Y).image (fun p => join p.1 p.2)

def train (N : ℕ) (v : Point) : ℕ → Finset Path
  | 0 => {[origin]}
  | k+1 => combine (group N v) (train N v k)

variable {N k : ℕ} {v : Point} {a b w : Path} {l : Line}

theorem combine_card (X Y : Finset Path) {n : ℕ} (h : ∀ w ∈ Y, SAW n w) :
    (combine X Y).card = X.card * Y.card := by
  unfold combine
  rw [← card_product]
  apply card_image_of_injOn
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq e
  have he := join_injective (h _ (mem_product.mp hp).2) (h _ (mem_product.mp hq).2) e
  exact Prod.ext he.1 he.2

theorem train_walk (hw : w ∈ train N v k) : SAW (N*k) w ∧ Bridge w := by
  induction k generalizing w with
  | zero =>
    rw [train,mem_singleton] at hw
    subst w
    exact ⟨by simp [← mem_walks,walks],by simp [Bridge,Half,tip]⟩
  | succ k ih =>
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨h₃,h₄⟩ := ih hb
    rw [Nat.mul_succ,Nat.add_comm]
    exact bridge_join (mem_space.mp h₁) h₃ h₂ h₄

theorem train_card (N : ℕ) (v : Point) (k : ℕ) :
    (train N v k).card = (group N v).card^k := by
  induction k with
  | zero => simp [train]
  | succ k ih =>
    rw [train,combine_card _ _ (fun _ hw => (train_walk hw).1),ih,pow_succ']

theorem train_unique {u : Point} (h : w ∈ train N v (k+1)) (h' : w ∈ train N u (k+1)) :
    v = u := by
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp h
  obtain ⟨⟨c,d⟩,hf,e⟩ := mem_image.mp h'
  obtain ⟨ha,hb⟩ := mem_product.mp he
  obtain ⟨hc,hd⟩ := mem_product.mp hf
  have hca : c = a := (join_injective (train_walk hd).1 (train_walk hb).1 e).1
  subst c
  exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp hc).2

private theorem prepend (hN : 0 < N) (ha : SAW N a) (hb : SAW (N*k) b)
    (hw : SAW (N*(k+1)) (join a b)) (h : l.On origin)
    (g : ∀ p ∈ beads N k b, l.On p) : ∀ p ∈ beads N (k+1) (join a b), (l.offset (-tip a)).On p := by
  have h₁ : SAW (N*1) a := by simpa
  rw [Nat.add_comm k 1] at hw ⊢
  rw [beads_join hN h₁ hb hw]
  have ht (q : Point) (hq : l.On q) : (l.offset (-tip a)).On (tip a + q) := by
    have := Line.offset_on (q := tip a + q) hq
    rwa [show q - (tip a + q) = -tip a by rw [add_comm,sub_add_cancel_left]] at this
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · have he : p = tip a := by simpa [beads,marks,tip] using hp
    simpa [he,origin_zero] using ht origin h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact ht q (g q hq)

theorem train_on (hN : 0 < N) (h : l.On origin) (hv : l.On v) (hw : w ∈ train N v k) :
    ∀ p ∈ beads N k w, l.On p := by
  induction k generalizing w with
  | zero => simp [beads,marks]
  | succ k ih =>
    have hs := (train_walk hw).1
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp he
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have hh := prepend hN (mem_space.mp (mem_filter.mp ha).1) (train_walk hb).1 hs h (ih hb)
    rw [e] at hh
    have hz : l.c = 0 := by simpa [Line.On,origin,eq_comm] using h
    intro p hp
    have h' := hh p hp
    simp only [Line.On,Line.offset,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,hz] at h' hv ⊢
    linarith

theorem all_on (hN : 0 < N) (ha : a ∈ bridges N) (hb : b ∈ train N v k) :
    join a b ∈ (space (N*(k+1))).filter fun w => maximum N (k+1) w = k+1 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨h₃,h₄⟩ := train_walk hb
  have hw := (bridge_join (mem_space.mp h₁) h₃ h₂ h₄).1
  rw [Nat.add_comm,← Nat.mul_succ] at hw
  obtain ⟨l,hl⟩ := exists_line origin v
  have h := hl origin (by simp [aligned])
  have hv := hl v (by by_cases e : origin = v <;> simp [aligned,e,mul_comm])
  have h' := prepend hN (mem_space.mp h₁) h₃ hw h (train_on hN h hv hb)
  refine mem_filter.mpr ⟨mem_space.mpr hw,le_antisymm (maximum_le _ _ _) ?_⟩
  apply le_trans _ (Line.trace_le_score (l.offset (-tip a)) _)
  exact (beads_card hN hw).symm.le.trans (card_le_card fun p hp => Line.mem_trace.mpr ⟨hp,h' p hp⟩)

end
end MarbleWalk.Perfect
