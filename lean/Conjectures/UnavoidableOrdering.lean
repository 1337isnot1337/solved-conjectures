import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.UnavoidableGreedy

/-!
# The supermodular ordering lemma for unavoidable hypergraphs

When all singletons are small, the only positive-prefix interval needing
a special choice rule starts at 1 and ends at r−1. For that interval we
keep track of which positions had increment above one after the first
choice. At every later step an increment above two still takes priority.
-/

namespace UnavoidableGreedy
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} {V : Finset α} {W : Finset α → ℝ}
  {x y z : α} {s : Finset α} {i j : ℕ}

private theorem nn (hw : Weights V W) (hs : s ⊆ V) : 0 ≤ W s := by
  rw [← hw.empty]
  exact hw.mono (empty_subset _) hs

private theorem cap (hw : Weights V W) (hs : s ⊆ V) (hx : x ∈ V) :
    inc W s x ≤ (V.card:ℝ)-1 := by
  have h := hw.mono (insert_subset hx hs) Subset.rfl
  rw [hw.total] at h
  exact sub_le_self _ (nn hw hs) |>.trans h

private theorem pair_bound (hw : Weights V W) (hx : x ∈ V) (hs : s ⊆ V.erase x) :
    ∑ y ∈ s, inc W {x} y ≤ W (insert x s) := by
  induction s using Finset.induction_on with
  | empty => simpa using nn hw (singleton_subset_iff.mpr hx)
  | @insert y s hy ih =>
    obtain ⟨hyx,hsub⟩ := insert_subset_iff.mp hs
    obtain ⟨hne,hyV⟩ := mem_erase.mp hyx
    have hi := hw.super (singleton_subset_iff.mpr (mem_insert_self x s))
      (insert_subset hx (hsub.trans (erase_subset _ _)))
      (mem_sdiff.mpr ⟨hyV,by simp [hne,hy]⟩)
    rw [sum_insert hy,insert_comm x y,inc]
    unfold inc at hi
    linarith [ih hsub]

private theorem third (hr : 3 ≤ V.card) (x y : α) : ∃ z ∈ V, z ≠ x ∧ z ≠ y := by
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset α).card < V.card from card_le_two.trans_lt hr)
  exact ⟨z,hz,by simpa using hn⟩

private def TwoLow (V : Finset α) (W : Finset α → ℝ) (x : α) : Prop :=
  ∃ y ∈ V.erase x, ∃ z ∈ V.erase x, y ≠ z ∧ inc W {x} y ≤ 1 ∧ inc W {x} z ≤ 1

/-- If y is the only low choice after x, every other vertex also sees y
as a low choice. The other increments from x already cost at least r−2. -/
private theorem forced (hr : 3 ≤ V.card) (hw : Weights V W)
    (hx : x ∈ V) (h : ¬ TwoLow V W x) :
    ∃ y ∈ V.erase x, ∀ z ∈ V.erase y, inc W {z} y ≤ 1 := by
  have hp : (V.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  have hex : ∃ y ∈ V.erase x, inc W {x} y ≤ 1 := by
    by_contra! hn
    have hlt := sum_lt_sum_of_nonempty hp hn
    have hle := hlt.trans_le (pair_bound hw hx Subset.rfl)
    rw [insert_erase hx,hw.total,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hx,Nat.cast_sub (by omega),Nat.cast_one] at hle
    exact (lt_irrefl _ hle)
  obtain ⟨y,hy,hl⟩ := hex
  obtain ⟨hne,hyV⟩ := mem_erase.mp hy
  have hxy := mem_erase.mpr ⟨hne.symm,hx⟩
  have hlow : (V.card:ℝ)-2 ≤ W (V.erase y) := by
    have hs : (V.erase y).erase x ⊆ V.erase x :=
      erase_subset_erase x (erase_subset _ _)
    have ha : ∑ _z ∈ (V.erase y).erase x, (1:ℝ) ≤
        ∑ z ∈ (V.erase y).erase x, inc W {x} z := by
      apply sum_le_sum
      intro z hz
      exact le_of_not_ge fun hle => h
        ⟨y,hy,z,hs hz,(mem_erase.mp (mem_erase.mp hz).2).1.symm,hl,hle⟩
    have hb := ha.trans (pair_bound hw hx hs)
    rw [insert_erase hxy,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hxy,
      card_erase_of_mem hyV,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hb
    linarith
  refine ⟨y,hy,fun z hz => ?_⟩
  apply (hw.super (singleton_subset_iff.mpr hz) (erase_subset _ _)
    (mem_sdiff.mpr ⟨hyV,notMem_erase _ _⟩)).trans
  rw [inc,insert_erase hyV,hw.total]
  linarith

private theorem first (hr : 3 ≤ V.card) (hw : Weights V W) :
    ∃ x ∈ V, TwoLow V W x := by
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨y,hyx,hy'⟩ := forced hr hw hx (h x hx)
  have hy := (mem_erase.mp hyx).2
  obtain ⟨z,hzy,hz'⟩ := forced hr hw hy (h y hy)
  obtain ⟨hne,hz⟩ := mem_erase.mp hzy
  obtain ⟨t,ht,hty,htz⟩ := third hr y z
  exact h t ht ⟨y,mem_erase.mpr ⟨hty.symm,hy⟩,z,mem_erase.mpr ⟨htz.symm,hz⟩,
    hne.symm,hy' _ (mem_erase.mpr ⟨hty,ht⟩),hz' _ (mem_erase.mpr ⟨htz,ht⟩)⟩

private theorem missing (hw : Weights V W) (hx : x ∈ V) (hy : y ∈ V)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : W (V.erase z) < 1) :
    inc W {x} y ≤ 1 := by
  have hs := insert_subset (mem_erase.mpr ⟨hyz,hy⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hxz,hx⟩))
  exact (sub_le_self _ (nn hw (singleton_subset_iff.mpr hx))).trans
    ((hw.mono hs (erase_subset _ _)).trans hz.le)

private theorem low_of_all (hr : 3 ≤ V.card) (hx : x ∈ V)
    (h : ∀ y ∈ V.erase x, inc W {x} y ≤ 1) : TwoLow V W x := by
  obtain ⟨y,hy,z,hz,hn⟩ := one_lt_card.mp
    (show 1 < (V.erase x).card by rw [card_erase_of_mem hx]; omega)
  exact ⟨y,hy,z,hz,hn,h y hy,h z hz⟩

private def Start (V : Finset α) (W : Finset α → ℝ) (x : α) : Prop :=
  TwoLow V W x ∧ ∀ y ∈ V.erase x, W (V.erase y) < 1 → W (insert y {x}) ≤ (V.card:ℝ)-2

/-- With one exceptional position e, either take e first, or omit a
position y of increment above one over e from the first pair. -/
private theorem start (hr : 3 ≤ V.card) (hw : Weights V W)
    (hu : ∀ e ∈ V, W (V.erase e) < 1 → ∀ t ∈ V, W (V.erase t) < 1 → t = e) :
    ∃ x ∈ V, Start V W x := by
  by_cases hex : ∃ e ∈ V, W (V.erase e) < 1
  · obtain ⟨e,he,he'⟩ := hex
    by_cases h : ∀ y ∈ V.erase e, inc W {e} y ≤ 1
    · refine ⟨e,he,low_of_all hr he h,fun t ht ht' => ?_⟩
      obtain ⟨hne,ht⟩ := mem_erase.mp ht
      exact (hne (hu e he he' t ht ht')).elim
    push Not at h
    obtain ⟨y,hy,hy'⟩ := h
    obtain ⟨hne,hyV⟩ := mem_erase.mp hy
    obtain ⟨x,hx,hxe,hxy⟩ := third hr e y
    have hs := singleton_subset_iff.mpr hx
    have hpair : W (insert e {x}) ≤ (V.card:ℝ)-2 := by
      have ht := insert_subset he hs
      have h₁ := hw.super (singleton_subset_iff.mpr (mem_insert_self e {x}))
        ht (mem_sdiff.mpr ⟨hyV,by simp [hne,hxy.symm]⟩)
      have h₂ := hw.mono (insert_subset hyV ht) Subset.rfl
      rw [hw.total] at h₂
      have h₃ := hy'.trans_le h₁
      rw [inc] at h₃
      linarith
    refine ⟨x,hx,?_,fun t ht ht' => ?_⟩
    · by_cases h3 : V.card = 3
      · apply low_of_all hr hx
        intro t ht
        by_cases hte : t = e
        · subst t
          rw [inc]
          rw [h3] at hpair
          push_cast at hpair
          linarith [nn hw hs]
        exact missing hw hx (mem_erase.mp ht).2 hxe hte he'
      obtain ⟨t,ht,u,hu',htu⟩ := one_lt_card.mp
        (show 1 < ((V.erase x).erase e).card by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxe.symm,he⟩),card_erase_of_mem hx]
          omega)
      obtain ⟨hte,ht⟩ := mem_erase.mp ht
      obtain ⟨hue,hu'⟩ := mem_erase.mp hu'
      exact ⟨t,ht,u,hu',htu,missing hw hx (mem_erase.mp ht).2 hxe hte he',
        missing hw hx (mem_erase.mp hu').2 hxe hue he'⟩
    · rw [hu e he he' t (mem_erase.mp ht).2 ht']
      exact hpair
  obtain ⟨x,hx,h⟩ := first hr hw
  exact ⟨x,hx,h,fun t ht ht' => (hex ⟨t,(mem_erase.mp ht).2,ht'⟩).elim⟩

private def score (V : Finset α) (W : Finset α → ℝ) (x : α) (s : Finset α) (y : α) :=
  if 2 < inc W s y then inc W s y else if 1 < inc W {x} y then 2 else
    if W (V.erase y) < 1 then 1 else 0

private structure Rule (W : Finset α → ℝ) (P : Order V) : Prop where
  two : ∃ y ∈ V \ P.S 1, ∃ z ∈ V \ P.S 1, y ≠ z ∧
    inc W (P.S 1) y ≤ 1 ∧ inc W (P.S 1) z ≤ 1
  safe : ∀ i, 0 < i → i < V.card → inc W (P.S i) (P.x (i+1)) ≤ (V.card:ℝ)-2
  high : ∀ i, 0 < i → i < V.card → ∀ y ∈ V \ P.S i,
    2 < inc W (P.S i) y → inc W (P.S i) y ≤ inc W (P.S i) (P.x (i+1))
  prefer : ∀ i, 0 < i → i < V.card → ∀ y ∈ V \ P.S i, 1 < inc W (P.S 1) y →
    1 < inc W (P.S i) (P.x (i+1)) ∧
    (inc W (P.S 1) (P.x (i+1)) ≤ 1 → 2 < inc W (P.S i) (P.x (i+1)))

private theorem choose_order (hr : 3 ≤ V.card) (hw : Weights V W)
    (hu : ∀ e ∈ V, W (V.erase e) < 1 → ∀ t ∈ V, W (V.erase t) < 1 → t = e)
    (hx : x ∈ V) (h : Start V W x) : ∃ P : Order V, Rule W P := by
  let f (s : Finset α) (y : α) : ℝ :=
    if s = ∅ then (if y = x then 1 else 0) else score V W x s y
  obtain ⟨P,hg⟩ := greedy V ⟨x,hx⟩ f
  have hf : P.S 1 = {x} := by
    have hb := hg 0 (by omega) x (by simp [P.zero,hx])
    have he : P.x 1 = x := by
      by_contra hn
      simp [f,P.zero,hn] at hb
      linarith
    rw [(P.step 0 (by omega)).2,he,P.zero]
    rfl
  have best (k : ℕ) (hk : 0 < k) (hk' : k < V.card) (y : α) (hy : y ∈ V \ P.S k) :
      score V W x (P.S k) y ≤ score V W x (P.S k) (P.x (k+1)) := by
    have hn : P.S k ≠ ∅ := card_pos.mp (by rw [(P.sizes hk'.le).2]; exact hk) |>.ne_empty
    simpa only [f,ite_eq_right hn] using hg k hk' y hy
  have second (y : α) (hy : y ∈ V.erase x) (he : W (V.erase y) < 1) :
      P.x 2 = y := by
    by_contra hn
    have hy' : y ∈ V \ P.S 1 := by simpa [hf,and_comm] using hy
    have hb := best 1 (by decide) (by omega) y hy'
    have ht := (mem_sdiff.mp (P.step 1 (by omega)).1).1
    have hv : W (V.erase (P.x 2)) < 1 := by
      by_contra! h'
      have hm := missing hw hx ht (mem_erase.mp hy).1.symm hn he
      rw [hf] at hb
      unfold score at hb
      split_ifs at hb <;> linarith
    exact hn (hu y (mem_erase.mp hy).2 he _ ht hv)
  refine ⟨P,?_,?_,?_,?_⟩
  · simpa [hf,TwoLow,and_comm] using h.1
  · intro k hk hk'
    let y := P.x (k+1)
    obtain ⟨hy,hn⟩ := mem_sdiff.mp (P.step k hk').1
    have hs := (P.sizes hk'.le).1
    by_cases he : W (V.erase y) < 1
    · have hy' : y ∈ V.erase x := by
        refine mem_erase.mpr ⟨?_,hy⟩
        have hm := P.available (show 1 < k+1 by omega) hk'
        simpa [hf] using (mem_sdiff.mp hm).2
      have heq := second y hy' he
      have hk1 : k = 1 := by
        by_contra hne
        apply hn
        have hmem : y ∈ P.S 2 := by
          rw [(P.step 1 (by omega)).2]
          exact mem_insert.mpr (Or.inl heq.symm)
        exact P.mono (show 2 ≤ k by omega) hmem
      change inc W (P.S k) y ≤ _
      rw [hk1,hf,inc]
      exact (sub_le_self _ (nn hw (singleton_subset_iff.mpr hx))).trans (h.2 y hy' he)
    · have ht : P.S k ⊆ V.erase y := fun t h' =>
        mem_erase.mpr ⟨fun heq => hn (show y ∈ P.S k from heq ▸ h'),hs h'⟩
      apply (hw.super ht (erase_subset _ _) (mem_sdiff.mpr ⟨hy,notMem_erase _ _⟩)).trans
      rw [inc,insert_erase hy,hw.total]
      change ¬ W (V.erase (P.x (k+1))) < 1 at he
      linarith
  · intro k hk hk' y hy hl
    have hb := best k hk hk' y hy
    unfold score at hb
    rw [ite_eq_left hl] at hb
    split_ifs at hb <;> linarith
  · intro k hk hk' y hy hl
    have hb := best k hk hk' y hy
    rw [hf] at hl ⊢
    have ha := hw.super (P.mono (show 1 ≤ k from hk)) (P.sizes hk'.le).1 (P.step k hk').1
    rw [hf] at ha
    unfold score at hb
    rw [ite_eq_left hl] at hb
    split_ifs at hb <;> constructor <;> first | linarith | intro hn; linarith

private theorem interval_sum (hw : Weights V W) {P : Order V}
    (hij : i < j) (hj : j ≤ V.card) {f : ℕ → ℝ}
    (hf : ∀ k ∈ Ico i j, f k < inc W (P.S k) (P.x (k+1))) :
    ∑ k ∈ Ico i j, f k < (V.card:ℝ)-1 := by
  have h : ∑ k ∈ Ico i j, f k <
      ∑ k ∈ Ico i j, (W (P.S (k+1)) - W (P.S k)) := by
    refine sum_lt_sum_of_nonempty ⟨i,mem_Ico.mpr ⟨le_rfl,hij⟩⟩ fun k hk => ?_
    rw [(P.step _ ((mem_Ico.mp hk).2.trans_le hj)).2]
    exact hf _ hk
  rw [sum_Ico_sub (fun k => W (P.S k)) hij.le] at h
  have hv := hw.mono (P.sizes hj).1 Subset.rfl
  rw [hw.total] at hv
  linarith [nn hw (P.sizes (hij.le.trans hj)).1]

private theorem appears {P : Order V} (hi : 1 ≤ j) (hj : j ≤ V.card)
    (hx : x ∈ P.S j) (hn : x ∉ P.S 1) :
    ∃ k ∈ Ico 1 j, P.x (k+1) = x := by
  induction j,hi using Nat.le_induction with
  | base => contradiction
  | succ j hi ih =>
    rw [(P.step _ hj).2] at hx
    rcases mem_insert.mp hx with h|h
    · exact ⟨j,mem_Ico.mpr ⟨hi,lt_add_one _⟩,h.symm⟩
    obtain ⟨k,hk,hke⟩ := ih (by omega) h
    exact ⟨k,mem_Ico.mpr ⟨(mem_Ico.mp hk).1,lt_trans (mem_Ico.mp hk).2 (lt_add_one _)⟩,hke⟩

private theorem last_two (hw : Weights V W) {P : Order V} (hp : Rule W P)
    (hij : 1 < j) (hj : j ≤ V.card) (hl : V.card ≤ j+1) :
    inc W (P.S 1) (P.x j) ≤ 1 := by
  by_contra! h
  obtain ⟨y,hy,z,hz,hyz,h₁,h₂⟩ := hp.two
  have he : ∃ k ∈ Ico 1 j, inc W (P.S 1) (P.x (k+1)) ≤ 1 := by
    by_cases hys : y ∈ P.S j
    · obtain ⟨k,hk,he⟩ := appears hij.le hj hys (mem_sdiff.mp hy).2
      exact ⟨k,hk,by rw [he]; exact h₁⟩
    have hzs : z ∈ P.S j := by
      by_contra hn
      have hc : 1 < (V \ P.S j).card := one_lt_card.mpr
        ⟨y,mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,hys⟩,z,
          mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hn⟩,hyz⟩
      rw [card_sdiff_of_subset (P.sizes hj).1,(P.sizes hj).2] at hc
      omega
    obtain ⟨k,hk,he⟩ := appears hij.le hj hzs (mem_sdiff.mp hz).2
    exact ⟨k,hk,by rw [he]; exact h₂⟩
  obtain ⟨l,hl',hle⟩ := he
  have ht := interval_sum hw (P := P) hij hj
    (f := fun k => 1 + (if k = l then 1 else 0)) (by
      intro k hk
      obtain ⟨hi',hk'⟩ := mem_Ico.mp hk
      have hh := hp.prefer k hi' (hk'.trans_le hj) _ (P.available hk' hj) h
      by_cases he : k = l
      · subst k
        rw [ite_eq_left rfl]
        linarith [hh.2 hle]
      rw [ite_eq_right he,add_zero]
      exact hh.1)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
    Nat.cast_sub hij.le,Nat.cast_one,sum_ite_eq',ite_eq_left hl'] at ht
  have h' : (V.card:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hl
  linarith

private def limit (r i j : ℕ) : ℝ := if j = r then (i:ℝ) else (r:ℝ)-1+i-j

private theorem limit_one {r : ℕ} (hi : 0 < i) (hj : j ≤ r) : 1 ≤ limit r i j := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  unfold limit
  split
  · exact hi'
  have h : (j:ℝ)+1 ≤ r := by exact_mod_cast (show j+1 ≤ r by omega)
  linarith

private theorem product {r : ℕ} (hi : 0 < i) (hij : i+1 < j) (hj : j ≤ r)
    (h : ¬ (i = 1 ∧ r ≤ j+1)) :
    2 ≤ limit r i j ∧ (r:ℝ)-1 ≤ ((j:ℝ)-i) * limit r i j := by
  have hd : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
  unfold limit
  split
  · subst j
    have hi' : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    refine ⟨hi',?_⟩
    linarith [mul_nonneg (show 0 ≤ (i:ℝ)-1 by linarith)
      (show 0 ≤ (r:ℝ)-i-1 by linarith)]
  have ht : (j:ℝ)+3 ≤ (r:ℝ)+i := by exact_mod_cast (show j+3 ≤ r+i by omega)
  refine ⟨by linarith,?_⟩
  linarith [mul_nonneg (show 0 ≤ (j:ℝ)-i-2 by linarith)
    (show 0 ≤ (r:ℝ)-2+i-j by linarith)]

private theorem satisfy (hw : Weights V W) {P : Order V} (hp : Rule W P)
    (hi : 0 < i) (hij : i < j) (hj : j ≤ V.card) :
    inc W (P.S i) (P.x j) ≤ limit V.card i j := by
  by_cases h : i = 1 ∧ V.card ≤ j+1
  · obtain ⟨rfl,hl⟩ := h
    exact (last_two hw hp hij hj hl).trans (limit_one hi hj)
  by_cases he : j = i+1
  · subst j
    apply (hp.safe i hi hj).trans
    unfold limit
    split
    · have hv : (V.card:ℝ) = (i:ℝ)+1 := by exact_mod_cast (show V.card = i+1 by omega)
      linarith
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  obtain ⟨ht,hm⟩ := product hi (by omega) hj h
  by_contra! hn
  have hsum := interval_sum hw (P := P) hij hj (f := fun _ => limit V.card i j) (by
    intro k hk
    obtain ⟨hi',hk'⟩ := mem_Ico.mp hk
    have hv := hk'.trans_le hj
    have ha := P.available hk' hj
    have hb := hn.trans_le (hw.super (P.mono hi') (P.sizes hv.le).1 ha)
    exact hb.trans_le (hp.high k (hi.trans_le hi') hv _ ha (ht.trans_lt hb)))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hij.le] at hsum
  exact (not_lt_of_ge hm) hsum

private theorem exceptional (hw : Weights V W) (hx : x ∈ V)
    (hx' : W (V.erase x) < 1) (hy' : W (V.erase y) < 1) (hne : x ≠ y) :
    ∃ P : Order V, ∀ i j : ℕ, 0 < i → i < j → j ≤ V.card →
      inc W (P.S i) (P.x j) ≤ limit V.card i j := by
  let f (_s : Finset α) (t : α) : ℝ := if t = x ∨ t = y then 0 else 1
  obtain ⟨P,hg⟩ := greedy V ⟨x,hx⟩ f
  have skipBoth (k : ℕ) (hk : k+2 ≤ V.card) : x ∉ P.S k ∧ y ∉ P.S k := by
    induction k with
    | zero => simp [P.zero]
    | succ k ih =>
      obtain ⟨hnx,hny⟩ := ih (by omega)
      have hc := (P.sizes (show k ≤ V.card by omega)).2
      have hcard := card_insert_le x (insert y (P.S k))
      have hcard' := card_insert_le y (P.S k)
      obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card
        (show (insert x (insert y (P.S k))).card < V.card by omega)
      simp only [mem_insert,not_or] at ht'
      have hgt := hg k (by omega) t (mem_sdiff.mpr ⟨ht,ht'.2.2⟩)
      have hne' : ¬ (P.x (k+1) = x ∨ P.x (k+1) = y) := by
        intro h
        unfold f at hgt
        rw [ite_eq_left h,ite_eq_right (not_or.mpr ⟨ht'.1,ht'.2.1⟩)] at hgt
        linarith
      obtain ⟨hn₁,hn₂⟩ := not_or.mp hne'
      rw [(P.step k (by omega)).2]
      simp [Ne.symm hn₁,Ne.symm hn₂,hnx,hny]
  refine ⟨P,fun i j hi hij hj => ?_⟩
  have ht := (mem_sdiff.mp (P.available hij hj)).1
  have hs := (P.sizes (hij.le.trans hj)).1
  by_cases h : i+2 ≤ V.card
  · have low (z : α) (hz : z ∉ P.S i) (hz' : W (V.erase z) < 1) (hne' : P.x j ≠ z) :
        inc W (P.S i) (P.x j) ≤ 1 := by
      have hu : insert (P.x j) (P.S i) ⊆ V.erase z :=
        insert_subset (mem_erase.mpr ⟨hne',ht⟩) fun t ht' =>
          mem_erase.mpr ⟨fun e => hz (e ▸ ht'),hs ht'⟩
      exact (sub_le_self _ (nn hw hs)).trans ((hw.mono hu (erase_subset _ _)).trans hz'.le)
    apply le_trans _ (limit_one hi hj)
    rcases (skipBoth i h) with ⟨hnx,hny⟩
    by_cases he : P.x j = x
    · exact low y hny hy' (he.trans_ne hne)
    exact low x hnx hx' he
  apply (cap hw hs ht).trans
  rw [limit,ite_eq_left (show j = V.card by omega)]
  have hv : (V.card:ℝ) = (i:ℝ)+1 := by exact_mod_cast (show V.card = i+1 by omega)
  linarith

/-- The two bounds (2) for nonempty prefixes, independent of the
singleton weights. -/
theorem positive_prefixes (hr : 2 ≤ V.card) (hw : Weights V W) :
    ∃ P : Order V, ∀ i j : ℕ, 0 < i → i < j → j ≤ V.card →
      inc W (P.S i) (P.x j) ≤ (if j = V.card then (i:ℝ) else (V.card:ℝ)-1+i-j) := by
  by_cases h : 3 ≤ V.card
  · by_cases hu : ∀ e ∈ V, W (V.erase e) < 1 → ∀ t ∈ V, W (V.erase t) < 1 → t = e
    · obtain ⟨x,hx,hs⟩ := start h hw hu
      obtain ⟨P,hp⟩ := choose_order h hw hu hx hs
      exact ⟨P,fun _ _ hi hij hj => satisfy hw hp hi hij hj⟩
    push Not at hu
    obtain ⟨x,hx,hx',y,_,hy',hne⟩ := hu
    exact exceptional hw hx hx' hy' hne.symm
  obtain ⟨P,_⟩ := greedy V (card_pos.mp (by omega)) (inc W)
  refine ⟨P,fun i j hi hij hj => ?_⟩
  apply (cap hw (P.sizes (hij.le.trans hj)).1 (mem_sdiff.mp (P.available hij hj)).1).trans
  rw [ite_eq_left (show j = V.card by omega),show V.card = 2 by omega,show i = 1 by omega]
  push_cast
  linarith

/-- The full weighted ordering lemma, equation (1). -/
theorem ordering (hr : 2 ≤ V.card) (hw : Weights V W) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ P : Order V, ∀ i j : ℕ, i < j → j ≤ V.card →
      inc W (P.S i) (P.x j) + ∑ p ∈ Ioc i j, weight V.card σ p ≤ (V.card:ℝ)-1+σ := by
  by_cases hbig : ∃ y ∈ V, 1-σ ≤ W {y}
  · exact large_singleton hr hw hσ hbig
  push Not at hbig
  obtain ⟨P,hp⟩ := positive_prefixes hr hw
  refine ⟨P,fun i j hij hj => ?_⟩
  rw [sum_weight σ hij hj]
  by_cases hi : i = 0
  · subst i
    have h := hbig _ (mem_sdiff.mp (P.available hij hj)).1
    rw [inc,P.zero,hw.empty,insert_empty_eq,Nat.cast_zero,ite_eq_left rfl]
    have hm := min_le_right (1/(V.card:ℝ)) σ
    by_cases he : j = V.card
    · subst j
      rw [ite_eq_left rfl]
      linarith
    rw [ite_eq_right he]
    have ht : (j:ℝ)+1 ≤ V.card := by exact_mod_cast (show j+1 ≤ V.card by omega)
    linarith
  have hb := hp i j (by omega) hij hj
  rw [ite_eq_right hi]
  by_cases he : j = V.card
  · subst j
    rw [ite_eq_left rfl] at hb ⊢
    linarith
  rw [ite_eq_right he] at hb ⊢
  linarith

end
end UnavoidableGreedy
