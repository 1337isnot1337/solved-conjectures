import Conjectures.HHPGapBasis

/-! # Unbounded omissions at the smaller orders and at the exceptional order -/

namespace HHPGap
open Finset Filter

variable {q k i : ℕ}

theorem count_words (hq : 24 ≤ q) (hk : k ≤ 5) {a b t : ℕ} (ht : t < q+k)
    (he : k+q*a = t+q*b) : t = k ∧ a = b := by
  have hm := congrArg (· % q) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k < q)] at hm
  have he' : t = k := by
    have h := Nat.mod_add_div t q
    by_cases h0 : t/q = 0
    · rw [h0, mul_zero] at h
      omega
    · have hle := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h0)
      omega
  subst t
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_left_cancel he)⟩

theorem omit_one (hq : 24 ≤ q) (hk : k ≤ 5) {x : ℕ}
    (h : k+q*(total q+x) ∈ sums (basis q) (q+k-1)) :
    ∃ i w, Bundle w ∧ w.length = k ∧
      labels (types w) + 900 * values w = val i + x := by
  obtain ⟨s,w,hs,hw,hr,he⟩ := split_sum h
  obtain ⟨hlen,he'⟩ := count_words hq hk (by omega : w.length < q+k) he
  have hc : (range q \ s).card = 1 := by
    rw [card_sdiff_of_subset hs, card_range]
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  have hv := sum_sdiff (f := val) hs
  rw [hi,sum_singleton] at hv
  unfold total weight at he'
  exact ⟨i,w,hw,hlen,by omega⟩

theorem sorted_bundle {w : List Letter} (hw : Bundle w) :
    ∃ z, Bundle z ∧ z.Pairwise (fun p p' => p.1 ≤ p'.1) ∧
      z.length = w.length ∧ labels (types z) = labels (types w) ∧ values z = values w := by
  let f : Letter → Letter → Bool := fun p p' => decide (p.1 ≤ p'.1)
  have hp := List.mergeSort_perm w f
  refine ⟨_,⟨hp.nodup_iff.mpr hw.1,fun p h => hw.2 p (hp.mem_iff.mp h)⟩,
    ?_,hp.length_eq,((hp.map Prod.fst).map tag).sum_eq,(hp.map Prod.snd).sum_eq⟩
  have h₁ : ∀ a b c, f a b → f b c → f a c := by simp [f]; exact fun _ _ _ => le_trans
  have h₂ : ∀ a b, (f a b || f b a) = true := by simp [f,le_total]
  simpa only [f, decide_eq_true_eq] using List.pairwise_mergeSort h₁ h₂ w

theorem five_impossible {w : List Letter} (hw : Bundle w) (hlen : w.length = 5)
    (s : ℕ) (he : labels (types w) + 900 * values w = val i + 900 * (23^s-1)) :
    False := by
  obtain ⟨z,hz,hs,hl,h₁,h₂⟩ := sorted_bundle hw
  rw [← h₁,← h₂] at he
  rw [hlen] at hl
  have h5 : ∃ a b c d e, z = [a,b,c,d,e] := by
    rcases z with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,l⟩⟩⟩⟩⟩⟩ <;> simp_all only
      [List.length_cons,List.length_nil,Nat.succ.injEq, Nat.succ_ne_zero, Nat.zero_ne_add_one]
    exact ⟨_,_,_,_,_,rfl⟩
  obtain ⟨a,b,c,d,e,rfl⟩ := h5
  have hnd := hz.1
  have hv := hz.2
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true] at hv
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    List.Pairwise.nil,implies_true,and_true] at hs
  obtain ⟨ha,hb,hc,hd,he'⟩ := hv
  simp only [labels,types,values,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero] at he
  have hmod : (tag a.1 + tag b.1 + tag c.1 + tag d.1 + tag e.1) % 900 =
      val i % 900 := by omega
  have hf := five_labels hs.1.1 hs.2.1.1 hs.2.2.1.1 hs.2.2.2 he'.1 hmod
  have hp : 0 < 23^s := by positivity
  have hrep := repeated hf.2 s _ _ _ _ _ ha.2 hb.2 hc.2 hd.2 he'.2 (by omega)
  have hpair := ((Bool.and_eq_true ..).mp hf.2).1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_true,or_false] at hnd
  unfold paired at hpair hrep
  split_ifs at hpair hrep <;> simp only [beq_iff_eq] at hpair hrep <;> grind [Prod.ext]

theorem hole (hq : 24 ≤ q) (s : ℕ) :
    5 + q*(total q + 900*(23^s-1)) ∉ sums (basis q) (q+4) := by
  intro h
  obtain ⟨i,w,hw,hl,he⟩ := omit_one hq (le_refl 5) h
  exact five_impossible hw hl s he

def shift (k : ℕ) := if k = 3 then 51 else 0

theorem small_impossible {w : List Letter} (hw : Bundle w) (hk : 1 ≤ w.length)
    (hk' : w.length ≤ 3) (x : ℕ)
    (he : labels (types w) + 900 * values w = val i + (shift w.length + 900*x)) :
    False := by
  rcases w with _|⟨a,w⟩
  · simp at hk
  have h₁ := List.all_eq_true.mp small_cert a.1 (List.mem_range.mpr (hw.2 a (by simp)).1)
  obtain ⟨ha,h₁⟩ := (Bool.and_eq_true ..).mp h₁
  rcases w with _|⟨b,w⟩
  · simp [labels,types,shift] at he
    rw [beq_iff_eq, show tag a.1 % 900 = val i % 900 by omega] at ha
    exact (marker i).2.1 ha
  have h₂ := List.all_eq_true.mp h₁ b.1 (List.mem_range.mpr (hw.2 b (by simp)).1)
  obtain ⟨hb,h₂⟩ := (Bool.and_eq_true ..).mp h₂
  rcases w with _|⟨c,w⟩
  · simp [labels,types,shift] at he
    rw [beq_iff_eq, show (tag a.1+tag b.1) % 900 = val i % 900 by omega] at hb
    exact (marker i).2.1 hb
  have hnil : w = [] := by rw [← List.length_eq_zero_iff]; simp only [List.length_cons] at hk'; omega
  subst w
  have hc := List.all_eq_true.mp h₂ c.1 (List.mem_range.mpr (hw.2 c (by simp)).1)
  simp [labels,types,shift] at he
  rw [beq_iff_eq, show (tag a.1+tag b.1+tag c.1+849) % 900 = val i % 900 by omega] at hc
  exact (marker i).2.1 hc

theorem small_hole (hq : 24 ≤ q) (hk : 1 ≤ k) (hk' : k ≤ 3) (x : ℕ) :
    k + q*(total q + (shift k + 900*x)) ∉ sums (basis q) (q+k-1) := by
  intro h
  obtain ⟨i,w,hw,hl,he⟩ := omit_one hq (by omega : k ≤ 5) h
  subst k
  exact small_impossible hw hk hk' x he

theorem early_hole (hq : 24 ≤ q) {r : ℕ} (hr : r < q) (x : ℕ) :
    0 + q*(total q + x + 1) ∉ sums (basis q) r := by
  intro h
  obtain ⟨s,w,hs,_,hl,he⟩ := split_sum h
  obtain ⟨hw,ha⟩ := count_words hq (by decide : 0 ≤ 5) (by omega : w.length < q+0) he
  have hnil := List.length_eq_zero_iff.mp hw
  subst w
  have hle : weight s ≤ total q := sum_le_sum_of_subset hs
  simp [labels,types,values] at ha
  omega

end HHPGap
