import Definitions.Def_Prove2MeErdosHammerConvexDensities

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

open Finset

noncomputable section
open scoped Classical

namespace H838


/-- The finset of convex `k`-subsets. -/
def convSet {n : ℕ} (k : ℕ) (p : Fin n → Plane) : Finset (Finset (Fin n)) :=
  univ.filter fun S => S.card = k ∧ ConvexVertices p S

lemma ncard_eq {n : ℕ} (k : ℕ) (p : Fin n → Plane) :
    Set.ncard {S : Finset (Fin n) | S.card = k ∧ ConvexVertices p S} = (convSet k p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext S
  simp [convSet]

lemma card_convSet_le {n : ℕ} (k : ℕ) (p : Fin n → Plane) : (convSet k p).card ≤ n.choose k := by
  calc (convSet k p).card ≤ (powersetCard k (univ : Finset (Fin n))).card := by
        apply card_le_card
        intro S hS
        simp only [convSet, mem_filter, mem_univ, true_and] at hS
        simp [mem_powersetCard, hS.1]
    _ = n.choose k := by simp

def parab (n : ℕ) : Fin n → Plane := fun i => ((i : ℝ), (i : ℝ) ^ 2)

lemma parab_gp (n : ℕ) : GeneralPosition (parab n) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have := congrArg Prod.fst h
    simp only [parab, Nat.cast_inj] at this
    exact Fin.ext this
  · intro a b c hab hac hbc
    have e : cross (parab n a) (parab n b) (parab n c)
        = ((b : ℝ) - a) * ((c : ℝ) - a) * ((c : ℝ) - b) := by
      simp only [cross, parab]; ring
    rw [e]
    have h1 : ((b : ℝ) - a) ≠ 0 := by
      intro h; apply hab; apply Fin.ext; exact_mod_cast (sub_eq_zero.mp h).symm
    have h2 : ((c : ℝ) - a) ≠ 0 := by
      intro h; apply hac; apply Fin.ext; exact_mod_cast (sub_eq_zero.mp h).symm
    have h3 : ((c : ℝ) - b) ≠ 0 := by
      intro h; apply hbc; apply Fin.ext; exact_mod_cast (sub_eq_zero.mp h).symm
    exact mul_ne_zero (mul_ne_zero h1 h2) h3

lemma val_nonneg {n : ℕ} (k : ℕ) (p : Fin n → Plane) :
    0 ≤ (Set.ncard {S : Finset (Fin n) | S.card = k ∧ ConvexVertices p S} : ℝ) / (n.choose k : ℝ) := by
  positivity

lemma val_le_one {n : ℕ} (k : ℕ) (p : Fin n → Plane) :
    (Set.ncard {S : Finset (Fin n) | S.card = k ∧ ConvexVertices p S} : ℝ) / (n.choose k : ℝ) ≤ 1 := by
  rw [ncard_eq]
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_convSet_le k p

lemma set_nonempty (k n : ℕ) : {v | ∃ p : Fin n → Plane, GeneralPosition p ∧
    v = (Set.ncard {S : Finset (Fin n) | S.card = k ∧ ConvexVertices p S} : ℝ) / (n.choose k : ℝ)}.Nonempty :=
  ⟨_, parab n, parab_gp n, rfl⟩

lemma set_bdd (k n : ℕ) : BddBelow {v | ∃ p : Fin n → Plane, GeneralPosition p ∧
    v = (Set.ncard {S : Finset (Fin n) | S.card = k ∧ ConvexVertices p S} : ℝ) / (n.choose k : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro v ⟨p, -, rfl⟩
  exact val_nonneg k p

theorem extremal_nonneg (k n : ℕ) : 0 ≤ extremal k n := by
  apply le_csInf (set_nonempty k n)
  rintro v ⟨p, -, rfl⟩
  exact val_nonneg k p

theorem extremal_le_of_config (k n : ℕ) (p : Fin n → Plane) (hp : GeneralPosition p) :
    extremal k n ≤ (Set.ncard {S : Finset (Fin n) | S.card=k ∧ ConvexVertices p S} : ℝ)/(n.choose k : ℝ) :=
  csInf_le (set_bdd k n) ⟨p, hp, rfl⟩

theorem extremal_le_one (k n : ℕ) : extremal k n ≤ 1 :=
  (extremal_le_of_config k n (parab n) (parab_gp n)).trans (val_le_one k _)

lemma extremal_eq_zero_of_lt {k n : ℕ} (h : n < k) : extremal k n = 0 := by
  apply le_antisymm _ (extremal_nonneg k n)
  have := extremal_le_of_config k n (parab n) (parab_gp n)
  rwa [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero] at this

lemma convex_comp {n m : ℕ} (p : Fin m → Plane) (f : Fin n ↪ Fin m) (S : Finset (Fin n)) :
    ConvexVertices (p ∘ f) S ↔ ConvexVertices p (S.map f) := by
  have key : ∀ a, p '' {b | b ∈ S.map f ∧ b ≠ f a} = (p ∘ f) '' {b | b ∈ S ∧ b ≠ a} := by
    intro a
    rw [Set.image_comp]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, mem_map, Set.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hne⟩
      exact ⟨y, ⟨hy, fun h => hne (h ▸ rfl)⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun h => hne (f.injective h)⟩
  constructor
  · intro h a' ha'
    obtain ⟨a, ha, rfl⟩ := mem_map.mp ha'
    rw [key]
    exact h a ha
  · intro h a ha
    have := h (f a) (mem_map_of_mem f ha)
    rwa [key] at this

lemma card_convSet_succAbove {n : ℕ} (k : ℕ) (p : Fin (n+1) → Plane) (i : Fin (n+1)) :
    (convSet k (p ∘ i.succAbove)).card = ((convSet k p).filter fun S => i ∉ S).card := by
  apply card_bij (fun S _ => S.map (Fin.succAboveEmb i))
  · intro S hS
    simp only [convSet, mem_filter, mem_univ, true_and] at hS ⊢
    refine ⟨⟨by simp [hS.1], ?_⟩, ?_⟩
    · have := (convex_comp p (Fin.succAboveEmb i) S).mp (by simpa using hS.2)
      exact this
    · simp [Fin.succAboveEmb]
  · intro S _ T _ h
    exact map_injective _ h
  · intro T hT
    simp only [convSet, mem_filter, mem_univ, true_and] at hT
    obtain ⟨⟨hc, hcv⟩, hi⟩ := hT
    have hmap : (univ.filter fun x => i.succAbove x ∈ T).map (Fin.succAboveEmb i) = T := by
      ext y
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.coe_succAboveEmb]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        have hne : y ≠ i := fun h => hi (h ▸ hy)
        obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨x, hy, rfl⟩
    refine ⟨univ.filter fun x => i.succAbove x ∈ T, ?_, hmap⟩
    simp only [convSet, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [← card_map (Fin.succAboveEmb i), hmap, hc]
    · have := (convex_comp p (Fin.succAboveEmb i) (univ.filter fun x => i.succAbove x ∈ T)).mpr
        (by rw [hmap]; exact hcv)
      simpa using this

lemma sumConv {n : ℕ} (k : ℕ) (p : Fin (n+1) → Plane) :
    ∑ i : Fin (n+1), (convSet k (p ∘ i.succAbove)).card = (n + 1 - k) * (convSet k p).card := by
  simp_rw [card_convSet_succAbove, card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum, mul_one]
  apply sum_congr rfl
  intro S hS
  simp only [convSet, mem_filter, mem_univ, true_and] at hS
  rw [← sum_filter, ← card_eq_sum_ones]
  have : (univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
  rw [this, card_compl, hS.1, Fintype.card_fin]

lemma extremal_succ {k n : ℕ} (hk : k ≤ n) : extremal k n ≤ extremal k (n+1) := by
  apply le_csInf (set_nonempty k (n+1))
  rintro v ⟨p, hp, rfl⟩
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hC1 : (0 : ℝ) < (n+1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hi : ∀ i : Fin (n+1), (n.choose k : ℝ) * extremal k n ≤ (convSet k (p ∘ i.succAbove)).card := by
    intro i
    have hgp : GeneralPosition (p ∘ i.succAbove) := by
      refine ⟨hp.1.comp (Fin.succAbove_right_injective), ?_⟩
      intro a b c hab hac hbc
      exact hp.2 _ _ _ (fun h => hab (Fin.succAbove_right_injective h))
        (fun h => hac (Fin.succAbove_right_injective h))
        (fun h => hbc (Fin.succAbove_right_injective h))
    have := extremal_le_of_config k n _ hgp
    rw [ncard_eq, le_div_iff₀ hC] at this
    linarith
  have hsum : ((n+1 : ℕ) : ℝ) * ((n.choose k : ℝ) * extremal k n)
      ≤ ((n + 1 - k : ℕ) : ℝ) * (convSet k p).card := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (n+1)))) => hi i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h2 := sumConv k p
    have h3 : (∑ i : Fin (n+1), ((convSet k (p ∘ i.succAbove)).card : ℝ))
        = ((n + 1 - k : ℕ) : ℝ) * (convSet k p).card := by
      exact_mod_cast h2
    linarith
  have hid : (n+1) * n.choose k = (n + 1 - k) * (n+1).choose k := by
    have h2 := Nat.choose_mul_succ_eq n k
    rw [mul_comm, h2, mul_comm]
  have hid' : ((n+1 : ℕ) : ℝ) * (n.choose k : ℝ) = ((n + 1 - k : ℕ) : ℝ) * ((n+1).choose k : ℝ) := by
    exact_mod_cast hid
  have hpos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    exact_mod_cast this
  rw [ncard_eq, le_div_iff₀ hC1]
  rw [← mul_assoc, hid', mul_assoc] at hsum
  have := le_of_mul_le_mul_left hsum hpos
  linarith

theorem extremal_mono (k : ℕ) : Monotone (extremal k) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hk : k ≤ n
  · exact extremal_succ hk
  · rw [extremal_eq_zero_of_lt (by omega)]
    exact extremal_nonneg k _

theorem limitingDensity_le (k : ℕ) (B : ℝ) (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ extremal k n ≤ B) :
    limitingDensity k ≤ B := by
  refine csSup_le ⟨extremal k k, k, le_rfl, rfl⟩ ?_
  rintro v ⟨n, -, rfl⟩
  obtain ⟨m, hm, hB⟩ := h n
  exact (extremal_mono k hm).trans hB

lemma bdd_range (k : ℕ) : BddAbove (Set.range (extremal k)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact extremal_le_one k n⟩

lemma limitingDensity_eq (k : ℕ) : limitingDensity k = ⨆ n, extremal k n := by
  apply le_antisymm
  · refine csSup_le ⟨extremal k k, k, le_rfl, rfl⟩ ?_
    rintro v ⟨n, -, rfl⟩
    exact le_ciSup (bdd_range k) n
  · apply ciSup_le
    intro n
    have hb : BddAbove {v | ∃ n : ℕ, k ≤ n ∧ v = extremal k n} :=
      ⟨1, by rintro _ ⟨m, -, rfl⟩; exact extremal_le_one k m⟩
    exact (extremal_mono k (le_max_left n k)).trans
      (le_csSup hb ⟨max n k, le_max_right n k, rfl⟩)

theorem extremal_tendsto (k : ℕ) :
    Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k)) := by
  rw [limitingDensity_eq]
  exact tendsto_atTop_ciSup (extremal_mono k) (bdd_range k)

/-- x-sorted cup: every index-ordered triple turns left (middle strictly below chord). -/
def GCup {N : ℕ} (p : Fin N → Plane) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → 0 < cross (p i) (p j) (p l)

/-- x-sorted cap: every index-ordered triple turns right. -/
def GCap {N : ℕ} (p : Fin N → Plane) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → cross (p i) (p j) (p l) < 0

def cupCount {N : ℕ} (p : Fin N → Plane) (k : ℕ) : ℕ :=
  (univ.filter fun S : Finset (Fin N) => S.card = k ∧ GCup p S).card

def capCount {N : ℕ} (p : Fin N → Plane) (k : ℕ) : ℕ :=
  (univ.filter fun S : Finset (Fin N) => S.card = k ∧ GCap p S).card


lemma sandwich (I J L A B : Plane) (T : Set Plane) (hI : I ∈ T) (hL : L ∈ T)
    (hA : A ∈ T) (hB : B ∈ T) (h1 : I.1 < J.1) (h2 : J.1 < L.1) (h3 : A.1 < J.1)
    (h4 : J.1 < B.1) (h : 0 ≤ cross I J L * cross A B J) : J ∈ convexHull ℝ T := by
  set t := (J.1 - I.1) / (L.1 - I.1) with ht
  set s := (J.1 - A.1) / (B.1 - A.1) with hs
  have hIL : 0 < L.1 - I.1 := by linarith
  have hAB : 0 < B.1 - A.1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hIL.le
  have ht1 : t ≤ 1 := (div_le_one hIL).mpr (by linarith)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hAB.le
  have hs1 : s ≤ 1 := (div_le_one hAB).mpr (by linarith)
  set q1 := (1 - t) * I.2 + t * L.2 with hq1
  set q2 := (1 - s) * A.2 + s * B.2 with hq2
  have hQ1 : ((J.1, q1) : Plane) ∈ convexHull ℝ T := by
    apply segment_subset_convexHull hI hL
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [ht]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hq1]
  have hQ2 : ((J.1, q2) : Plane) ∈ convexHull ℝ T := by
    apply segment_subset_convexHull hA hB
    refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hs]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hq2]
  have hc1 : cross I J L = (L.1 - I.1) * (q1 - J.2) := by
    simp only [cross, hq1, ht]; field_simp; ring
  have hc2 : cross A B J = (B.1 - A.1) * (J.2 - q2) := by
    simp only [cross, hq2, hs]; field_simp; ring
  have hprod : 0 ≤ (q1 - J.2) * (J.2 - q2) := by
    rw [hc1, hc2] at h
    have : (L.1 - I.1) * (q1 - J.2) * ((B.1 - A.1) * (J.2 - q2))
        = ((L.1 - I.1) * (B.1 - A.1)) * ((q1 - J.2) * (J.2 - q2)) := by ring
    rw [this] at h
    exact (mul_nonneg_iff_of_pos_left (mul_pos hIL hAB)).mp h
  have hmem : J.2 ∈ segment ℝ q1 q2 := by
    rw [segment_eq_uIcc, Set.mem_uIcc]
    by_cases e1 : J.2 = q1
    · rcases le_total q1 q2 with h' | h'
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    by_cases e2 : J.2 = q2
    · rcases le_total q1 q2 with h' | h'
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    rcases lt_or_gt_of_ne e1 with a1 | a1 <;> rcases lt_or_gt_of_ne e2 with a2 | a2
    · exfalso
      have : (q1 - J.2) * (J.2 - q2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · right; constructor <;> linarith
    · left; constructor <;> linarith
    · exfalso
      have : (q1 - J.2) * (J.2 - q2) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
  obtain ⟨u, v, hu, hv, huv, he⟩ := hmem
  apply (convex_convexHull ℝ T).segment_subset hQ1 hQ2
  refine ⟨u, v, hu, hv, huv, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [← add_mul, huv, one_mul]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    simpa [smul_eq_mul] using he

theorem convex_split {N : ℕ} (p : Fin N → Plane) (hx : StrictMono fun i => (p i).1)
    (hgp : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c → cross (p a) (p b) (p c) ≠ 0)
    (S : Finset (Fin N)) (hS : ConvexVertices p S) :
    ∃ L U : Finset (Fin N), Disjoint L U ∧ L ∪ U = S ∧ GCup p L ∧ GCap p U := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨∅, ∅, disjoint_empty_left _, by simp [hE], ?_, ?_⟩
    · intro i hi; simp at hi
    · intro i hi; simp at hi
  set a := S.min' hne with ha
  set b := S.max' hne with hb
  have haS : a ∈ S := S.min'_mem hne
  have hbS : b ∈ S := S.max'_mem hne
  have key : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l →
      0 ≤ cross (p i) (p j) (p l) * cross (p a) (p b) (p j) → False := by
    intro i hi j hj l hl hij hjl h
    have hai : a ≤ i := S.min'_le i hi
    have hlb : l ≤ b := S.le_max' l hl
    apply hS j hj
    have mem : ∀ c ∈ S, c ≠ j → p c ∈ p '' {b | b ∈ S ∧ b ≠ j} :=
      fun c hc hcj => ⟨c, ⟨hc, hcj⟩, rfl⟩
    exact sandwich (p i) (p j) (p l) (p a) (p b) _
      (mem i hi (ne_of_lt hij)) (mem l hl (ne_of_gt hjl))
      (mem a haS (ne_of_lt (lt_of_le_of_lt hai hij)))
      (mem b hbS (ne_of_gt (lt_of_lt_of_le hjl hlb)))
      (hx hij) (hx hjl) (lt_of_le_of_lt (hx.monotone hai) (hx hij))
      (lt_of_lt_of_le (hx hjl) (hx.monotone hlb)) h
  refine ⟨S.filter (fun i => cross (p a) (p b) (p i) ≤ 0),
    S.filter (fun i => ¬ cross (p a) (p b) (p i) ≤ 0),
    disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _, ?_, ?_⟩
  · intro i hi j hj l hl hij hjl
    rw [mem_filter] at hi hj hl
    by_contra hc
    have hne' := hgp i j l (ne_of_lt hij) (ne_of_lt (hij.trans hjl)) (ne_of_lt hjl)
    have hneg : cross (p i) (p j) (p l) < 0 := lt_of_le_of_ne (not_lt.mp hc) hne'
    exact key i hi.1 j hj.1 l hl.1 hij hjl (mul_nonneg_of_nonpos_of_nonpos hneg.le hj.2)
  · intro i hi j hj l hl hij hjl
    rw [mem_filter] at hi hj hl
    by_contra hc
    have hne' := hgp i j l (ne_of_lt hij) (ne_of_lt (hij.trans hjl)) (ne_of_lt hjl)
    have hpos : 0 < cross (p i) (p j) (p l) := lt_of_le_of_ne (not_lt.mp hc) hne'.symm
    exact key i hi.1 j hj.1 l hl.1 hij hjl
      (mul_nonneg hpos.le (le_of_lt (not_le.mp hj.2)))

theorem convex_count_le {N : ℕ} (p : Fin N → Plane) (hx : StrictMono fun i => (p i).1)
    (hgp : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c → cross (p a) (p b) (p c) ≠ 0) (k : ℕ) :
    Set.ncard {S : Finset (Fin N) | S.card = k ∧ ConvexVertices p S} ≤
      ∑ j ∈ Finset.range (k+1), cupCount p j * capCount p (k - j) := by
  let Acup : ℕ → Finset (Finset (Fin N)) := fun j =>
    univ.filter fun S : Finset (Fin N) => S.card = j ∧ GCup p S
  let Bcap : ℕ → Finset (Finset (Fin N)) := fun j =>
    univ.filter fun S : Finset (Fin N) => S.card = j ∧ GCap p S
  let P := (range (k+1)).biUnion fun j => Acup j ×ˢ Bcap (k - j)
  have hsub : {S : Finset (Fin N) | S.card = k ∧ ConvexVertices p S} ⊆
      ↑(P.image fun q => q.1 ∪ q.2) := by
    rintro S ⟨hk, hS⟩
    obtain ⟨L, U, hd, hu, hL, hU⟩ := convex_split p hx hgp S hS
    have hcard : L.card + U.card = k := by
      rw [← card_union_of_disjoint hd, hu, hk]
    simp only [coe_image, Set.mem_image, mem_coe]
    refine ⟨(L, U), ?_, hu⟩
    simp only [P, mem_biUnion, mem_range, mem_product, Acup, Bcap, mem_filter, mem_univ,
      true_and]
    exact ⟨L.card, by omega, ⟨rfl, hL⟩, ⟨by omega, hU⟩⟩
  calc Set.ncard {S : Finset (Fin N) | S.card = k ∧ ConvexVertices p S}
      ≤ Set.ncard (↑(P.image fun q => q.1 ∪ q.2) : Set (Finset (Fin N))) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (P.image fun q => q.1 ∪ q.2).card := Set.ncard_coe_finset _
    _ ≤ P.card := card_image_le
    _ ≤ ∑ j ∈ range (k+1), (Acup j ×ˢ Bcap (k - j)).card := card_biUnion_le
    _ = ∑ j ∈ Finset.range (k+1), cupCount p j * capCount p (k - j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [card_product]; rfl

theorem asym (ε : ℝ) (hε : 0 < ε) : ∃ r : ℕ, 1 ≤ r ∧ ∀ G : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ Q : ℕ, k ^ 2 ≤ 4 * r * (Q + 2) →
      ((k + 1 : ℝ) * (k : ℝ) ^ k * (G : ℝ) ^ k) / ((Nat.choose (2 * r) r : ℝ) ^ Q) ≤
        (2 : ℝ) ^ (-((1/2 - ε) * (k : ℝ)^2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ε * Real.log 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; exact mul_pos hε hlog2
  have hev : ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.log x ≤ δ * x := by
    intro δ hδ
    have h := Real.isLittleO_log_id_atTop.bound hδ
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h
    refine ⟨max X 1, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have := hX x (le_trans (le_max_left _ _) hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by linarith)] at this
    exact this
  obtain ⟨X₁, hX₁⟩ := hev (c / 2) (by positivity)
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = ⌈X₁⌉₊ + 1 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by omega
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrX : X₁ ≤ (r : ℝ) := by
    have h1 := Nat.le_ceil X₁
    have h2 : (⌈X₁⌉₊ : ℝ) + 1 = r := by rw [hr_def]; push_cast; ring
    linarith
  have hlogr : Real.log (2 * r + 1) ≤ 2 * c * r := by
    have := hX₁ (2 * r + 1) (by linarith)
    have := mul_le_mul_of_nonneg_left hr1' hc.le
    linarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = (Nat.choose (2 * r) r : ℝ) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM_def]; exact_mod_cast Nat.choose_pos (by omega)
  have hMpos : 0 < M := by linarith
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log M := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL_def]; exact Real.log_nonneg hM1
  have hML : 2 * r * Real.log 2 ≤ Real.log (2 * r + 1) + L := by
    have h4 : ((4 : ℕ) : ℝ) ^ r ≤ (2 * r + 1) * M := by
      rw [hM_def]; exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom r
    have h4' := Real.log_le_log (by positivity) h4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, ← hL_def,
      show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h4'
    push_cast at h4'
    linarith
  have hLlow : 2 * r * Real.log 2 - 2 * c * r ≤ L := by linarith
  refine ⟨r, hr1, fun G => ?_⟩
  obtain ⟨X₂, hX₂⟩ := hev (c / 8) (by positivity)
  set LG := Real.log G with hLG
  refine ⟨⌈max (max X₂ (8 / c)) (max (8 * LG / c) (16 * L / c))⌉₊ + 1, fun k hk Q hQ => ?_⟩
  have hkR : max (max X₂ (8 / c)) (max (8 * LG / c) (16 * L / c)) ≤ (k : ℝ) := by
    have h1 := Nat.le_ceil (max (max X₂ (8 / c)) (max (8 * LG / c) (16 * L / c)))
    have h2 : (⌈max (max X₂ (8 / c)) (max (8 * LG / c) (16 * L / c))⌉₊ : ℝ) + 1 ≤ k := by
      exact_mod_cast hk
    linarith
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkX₂ : X₂ ≤ (k : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkR
  have hk8 : 8 / c ≤ (k : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkR
  have hkG : 8 * LG / c ≤ (k : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkR
  have hkL : 16 * L / c ≤ (k : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hkR
  have hRpos : (0 : ℝ) < (2 : ℝ) ^ (-((1/2 - ε) * (k : ℝ)^2)) := Real.rpow_pos_of_pos two_pos _
  have hkpos : (0 : ℝ) < k := by linarith
  rcases Nat.eq_zero_or_pos G with hG | hG
  · subst hG
    rw [Nat.cast_zero, zero_pow (show k ≠ 0 by omega), mul_zero, zero_div]
    exact hRpos.le
  -- the estimates
  have e1 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)
    linarith
  have e1' : (k : ℝ) ≤ c / 8 * (k : ℝ) ^ 2 := by
    have : 1 ≤ c / 8 * k := by
      rw [div_le_iff₀ hc] at hk8; linarith
    have := mul_le_mul_of_nonneg_left this hkpos.le
    linarith
  have e2 : (k : ℝ) * Real.log k ≤ c / 8 * (k : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hX₂ k hkX₂) hkpos.le
    linarith
  have e3 : (k : ℝ) * LG ≤ c / 8 * (k : ℝ) ^ 2 := by
    have : LG ≤ c / 8 * k := by
      rw [div_le_iff₀ hc] at hkG; linarith
    have := mul_le_mul_of_nonneg_left this hkpos.le
    linarith
  have e4 : 2 * L ≤ c / 8 * (k : ℝ) ^ 2 := by
    have : 2 * L ≤ c / 8 * k := by
      rw [div_le_iff₀ hc] at hkL; linarith
    have := mul_le_mul_of_nonneg_left hk1' (show 0 ≤ c / 8 * k by positivity)
    linarith
  have hQR : (k : ℝ) ^ 2 ≤ 4 * r * (Q + 2) := by exact_mod_cast hQ
  have hQL : (k : ℝ) ^ 2 * (Real.log 2 / 2 - c / 2) - 2 * L ≤ Q * L := by
    have a1 : ((k : ℝ) ^ 2 - 8 * r) * L ≤ 4 * r * Q * L := by
      apply mul_le_mul_of_nonneg_right _ hL0; linarith
    have a2 : (k : ℝ) ^ 2 * (2 * r * Real.log 2 - 2 * c * r) ≤ (k : ℝ) ^ 2 * L :=
      mul_le_mul_of_nonneg_left hLlow (by positivity)
    have a3 : 4 * r * ((k : ℝ) ^ 2 * (Real.log 2 / 2 - c / 2) - 2 * L) ≤ 4 * r * (Q * L) := by
      linarith
    exact le_of_mul_le_mul_left a3 (by positivity)
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  rw [← hM_def, ← Real.log_le_log_iff (by positivity) hRpos,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_rpow two_pos, ← hL_def, ← hLG]
  have hfin : -((1 / 2 - ε) * (k : ℝ) ^ 2) * Real.log 2 =
      c * (k : ℝ) ^ 2 - (k : ℝ) ^ 2 * Real.log 2 / 2 := by rw [hc_def]; ring
  rw [hfin]
  linarith

theorem pow_le_choose_mul (N k : ℕ) (hk : k ≤ N) : N ^ k ≤ N.choose k * k ^ k := by
  have hfact : k.factorial = ∏ j ∈ Finset.range k, (k - j) := by
    rw [Nat.factorial_eq_prod_range_add_one, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    omega
  have hNk : N ^ k = ∏ _j ∈ Finset.range k, N := by simp
  have hkk : k ^ k = ∏ _j ∈ Finset.range k, k := by simp
  have key : N ^ k * k.factorial ≤ N.descFactorial k * k ^ k := by
    rw [hfact, Nat.descFactorial_eq_prod_range, hNk, hkk, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    obtain ⟨a, rfl⟩ : ∃ a, k = j + a := ⟨k - j, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, N = j + a + b := ⟨N - (j + a), by omega⟩
    rw [show j + a - j = a by omega, show j + a + b - j = a + b by omega]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose] at key
  have hpos := Nat.factorial_pos k
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc k.factorial * N ^ k = N ^ k * k.factorial := by ring
    _ ≤ k.factorial * N.choose k * k ^ k := key
    _ = k.factorial * (N.choose k * k ^ k) := by ring

/-! ## Binary trees realized with steep joins -/

inductive Tr
  | leaf : Tr
  | node : Tr → Tr → Tr

instance : Inhabited Tr := ⟨Tr.leaf⟩

namespace Tr

def size : Tr → ℕ
  | leaf => 1
  | node l r => l.size + r.size

def subst : Tr → Tr → Tr
  | leaf, σ => σ
  | node l r, σ => node (l.subst σ) (r.subst σ)

def iter (T : Tr) : ℕ → Tr
  | 0 => leaf
  | t + 1 => T.subst (T.iter t)

lemma size_pos : ∀ τ : Tr, 0 < τ.size
  | leaf => by simp [size]
  | node l r => by simp only [size]; have := size_pos l; omega

lemma size_subst (σ : Tr) : ∀ T : Tr, (T.subst σ).size = T.size * σ.size
  | leaf => by simp [subst, size]
  | node l r => by simp only [subst, size, size_subst σ l, size_subst σ r]; ring

lemma size_iter (T : Tr) : ∀ t, (T.iter t).size = T.size ^ t
  | 0 => by simp [iter, size]
  | t + 1 => by simp only [iter, size_subst, size_iter T t]; ring

end Tr

open Tr

def lmap (q : Plane) : Plane := (q.1 / 3, q.2 / 100)
def rmap (q : Plane) : Plane := (2 / 3 + q.1 / 3, 1 / 4 + q.2 / 100)

def pt : (τ : Tr) → Fin τ.size → Plane
  | leaf => fun _ => (0, 0)
  | node l r => Fin.append (lmap ∘ pt l) (rmap ∘ pt r)

lemma pt_left (l r : Tr) (i : Fin l.size) :
    pt (node l r) (Fin.castAdd r.size i) = lmap (pt l i) := by
  simp [pt, Fin.append_left]

lemma pt_right (l r : Tr) (j : Fin r.size) :
    pt (node l r) (Fin.natAdd l.size j) = rmap (pt r j) := by
  simp [pt, Fin.append_right]

structure Good {N : ℕ} (p : Fin N → Plane) : Prop where
  bx : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 < 1
  bY : ∀ i, 0 ≤ (p i).2 ∧ (p i).2 < 1
  mono : ∀ i j, i < j → (p i).1 < (p j).1
  slope : ∀ i j, i < j → (p j).2 - (p i).2 < (p j).1 - (p i).1
  gp : ∀ i j l, i < j → j < l → cross (p i) (p j) (p l) ≠ 0

lemma cross_lmap (a b c : Plane) : cross (lmap a) (lmap b) (lmap c) = cross a b c / 300 := by
  simp only [cross, lmap]; ring

lemma cross_rmap (a b c : Plane) : cross (rmap a) (rmap b) (rmap c) = cross a b c / 300 := by
  simp only [cross, rmap]; ring

lemma castAdd_lt_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i < Fin.natAdd m j := by
  rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; have := i.isLt; omega

lemma not_natAdd_lt_castAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    ¬ Fin.natAdd m j < Fin.castAdd n i := by
  rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; have := i.isLt; omega

lemma castAdd_lt_iff {m n : ℕ} (i j : Fin m) :
    Fin.castAdd n i < Fin.castAdd n j ↔ i < j := by
  simp only [Fin.lt_def, Fin.val_castAdd]

lemma natAdd_lt_iff {m n : ℕ} (i j : Fin n) :
    Fin.natAdd m i < Fin.natAdd m j ↔ i < j := by
  simp only [Fin.lt_def, Fin.val_natAdd]; omega

/-- Two left points and one right point turn left. -/
lemma turn_LLR {l r : Tr} (hl : Good (pt l)) (hr : Good (pt r)) {i j : Fin l.size}
    (hij : i < j) (c : Fin r.size) :
    0 < cross (lmap (pt l i)) (lmap (pt l j)) (rmap (pt r c)) := by
  have h1 := hl.mono i j hij
  have h2 := hl.slope i j hij
  have hi := hl.bx i; have hj := hl.bx j; have hc := hr.bx c
  have yi := hl.bY i; have yj := hl.bY j; have yc := hr.bY c
  simp only [cross, lmap, rmap]
  set ax := (pt l i).1; set ay := (pt l i).2
  set bx := (pt l j).1; set b_y := (pt l j).2
  set cx := (pt r c).1; set cy := (pt r c).2
  have hpos : 0 < bx / 3 - ax / 3 := by linarith
  have hd : 0 < 2 / 3 + cx / 3 - ax / 3 := by linarith
  have hs : b_y / 100 - ay / 100 < (3 / 100) * (bx / 3 - ax / 3) := by linarith
  have hcy : 6 / 25 < 1 / 4 + cy / 100 - ay / 100 := by linarith
  have hcx : 2 / 3 + cx / 3 - ax / 3 < 1 := by linarith
  have m1 := mul_lt_mul_of_pos_right hs hd
  have m2 := mul_lt_mul_of_pos_left hcy hpos
  have m3 := mul_lt_mul_of_pos_left hcx hpos
  rw [mul_assoc] at m1
  linarith

/-- One left point and two right points turn right. -/
lemma turn_LRR {l r : Tr} (hl : Good (pt l)) (hr : Good (pt r)) (a : Fin l.size)
    {i j : Fin r.size} (hij : i < j) :
    cross (lmap (pt l a)) (rmap (pt r i)) (rmap (pt r j)) < 0 := by
  have h1 := hr.mono i j hij
  have h2 := hr.slope i j hij
  have ha := hl.bx a; have hi := hr.bx i; have hj := hr.bx j
  have ya := hl.bY a; have yi := hr.bY i; have yj := hr.bY j
  simp only [cross, lmap, rmap]
  set ax := (pt l a).1; set ay := (pt l a).2
  set bx := (pt r i).1; set b_y := (pt r i).2
  set cx := (pt r j).1; set cy := (pt r j).2
  have e : (2 / 3 + bx / 3 - ax / 3) * (1 / 4 + cy / 100 - ay / 100) -
      (1 / 4 + b_y / 100 - ay / 100) * (2 / 3 + cx / 3 - ax / 3) =
      (2 / 3 + bx / 3 - ax / 3) * (cy / 100 - b_y / 100) -
      (1 / 4 + b_y / 100 - ay / 100) * (cx / 3 - bx / 3) := by ring
  rw [e]
  have hd : 0 < cx / 3 - bx / 3 := by linarith
  have hp : 0 < 2 / 3 + bx / 3 - ax / 3 := by linarith
  have hp1 : 2 / 3 + bx / 3 - ax / 3 < 1 := by linarith
  have hs : cy / 100 - b_y / 100 < (3 / 100) * (cx / 3 - bx / 3) := by linarith
  have hb : 6 / 25 < 1 / 4 + b_y / 100 - ay / 100 := by linarith
  have m1 := mul_lt_mul_of_pos_left hs hp
  have m2 := mul_lt_mul_of_pos_right hb hd
  have m3 := mul_lt_mul_of_pos_right hp1 hd
  rw [mul_left_comm] at m1
  linarith

lemma leaf_lt (i j : Fin leaf.size) : ¬ i < j := by
  rw [Fin.lt_def]; have h1 := i.isLt; have h2 := j.isLt; simp only [size] at h1 h2; omega

lemma good_leaf : Good (pt leaf) where
  bx := by intro i; simp [pt]
  bY := by intro i; simp [pt]
  mono := by intro i j h; exact absurd h (leaf_lt i j)
  slope := by intro i j h; exact absurd h (leaf_lt i j)
  gp := by intro i j l h; exact absurd h (leaf_lt i j)

lemma node_cases {l r : Tr} {P : Fin (node l r).size → Prop}
    (hL : ∀ i, P (Fin.castAdd r.size i)) (hR : ∀ j, P (Fin.natAdd l.size j)) : ∀ x, P x :=
  fun x => Fin.addCases (motive := fun x => P x) hL hR x

lemma good_node {l r : Tr} (hl : Good (pt l)) (hr : Good (pt r)) : Good (pt (node l r)) where
  bx := by
    refine node_cases (fun i => ?_) (fun j => ?_)
    · rw [pt_left]; have := hl.bx i; simp only [lmap]; constructor <;> linarith
    · rw [pt_right]; have := hr.bx j; simp only [rmap]; constructor <;> linarith
  bY := by
    refine node_cases (fun i => ?_) (fun j => ?_)
    · rw [pt_left]; have := hl.bY i; simp only [lmap]; constructor <;> linarith
    · rw [pt_right]; have := hr.bY j; simp only [rmap]; constructor <;> linarith
  mono := by
    refine node_cases (fun i => ?_) (fun j => ?_) <;>
      refine node_cases (fun i' => ?_) (fun j' => ?_) <;> intro h
    · rw [pt_left, pt_left]; have := hl.mono i i' ((castAdd_lt_iff _ _).1 h)
      simp only [lmap]; linarith
    · rw [pt_left, pt_right]; have := hl.bx i; have := hr.bx j'; simp only [lmap, rmap]; linarith
    · exact absurd h (not_natAdd_lt_castAdd _ _)
    · rw [pt_right, pt_right]; have := hr.mono j j' ((natAdd_lt_iff _ _).1 h)
      simp only [rmap]; linarith
  slope := by
    refine node_cases (fun i => ?_) (fun j => ?_) <;>
      refine node_cases (fun i' => ?_) (fun j' => ?_) <;> intro h
    · rw [pt_left, pt_left]
      have h1 := hl.mono i i' ((castAdd_lt_iff _ _).1 h)
      have h2 := hl.slope i i' ((castAdd_lt_iff _ _).1 h)
      simp only [lmap]; linarith
    · rw [pt_left, pt_right]; have := hl.bx i; have := hr.bx j'
      have := hl.bY i; have := hr.bY j'; simp only [lmap, rmap]; linarith
    · exact absurd h (not_natAdd_lt_castAdd _ _)
    · rw [pt_right, pt_right]
      have h1 := hr.mono j j' ((natAdd_lt_iff _ _).1 h)
      have h2 := hr.slope j j' ((natAdd_lt_iff _ _).1 h)
      simp only [rmap]; linarith
  gp := by
    refine node_cases (fun a => ?_) (fun a => ?_) <;>
      refine node_cases (fun b => ?_) (fun b => ?_) <;>
      refine node_cases (fun c => ?_) (fun c => ?_) <;> intro h1 h2
    · rw [pt_left, pt_left, pt_left, cross_lmap]
      have := hl.gp a b c ((castAdd_lt_iff _ _).1 h1) ((castAdd_lt_iff _ _).1 h2)
      intro h; apply this; linarith
    · rw [pt_left, pt_left, pt_right]
      exact (turn_LLR hl hr ((castAdd_lt_iff _ _).1 h1) c).ne'
    · exact absurd h2 (not_natAdd_lt_castAdd _ _)
    · rw [pt_left, pt_right, pt_right]
      exact (turn_LRR hl hr a ((natAdd_lt_iff _ _).1 h2)).ne
    · exact absurd h1 (not_natAdd_lt_castAdd _ _)
    · exact absurd h1 (not_natAdd_lt_castAdd _ _)
    · exact absurd h2 (not_natAdd_lt_castAdd _ _)
    · rw [pt_right, pt_right, pt_right, cross_rmap]
      have := hr.gp a b c ((natAdd_lt_iff _ _).1 h1) ((natAdd_lt_iff _ _).1 h2)
      intro h; apply this; linarith

lemma good_pt : ∀ τ : Tr, Good (pt τ)
  | leaf => good_leaf
  | node l r => good_node (good_pt l) (good_pt r)


def eL (l r : Tr) : Fin l.size ↪ Fin (node l r).size :=
  ⟨Fin.castAdd r.size, Fin.castAdd_injective _ _⟩
def eR (l r : Tr) : Fin r.size ↪ Fin (node l r).size :=
  ⟨Fin.natAdd l.size, Fin.natAdd_injective _ _⟩

def partL {l r : Tr} (S : Finset (Fin (node l r).size)) : Finset (Fin l.size) :=
  univ.filter fun i => Fin.castAdd r.size i ∈ S
def partR {l r : Tr} (S : Finset (Fin (node l r).size)) : Finset (Fin r.size) :=
  univ.filter fun j => Fin.natAdd l.size j ∈ S

lemma split_eq {l r : Tr} (S : Finset (Fin (node l r).size)) :
    S = (partL S).map (eL l r) ∪ (partR S).map (eR l r) := by
  ext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · constructor
    · intro h
      exact mem_union_left _ (mem_map.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    · intro h
      rcases mem_union.1 h with hL | hR
      · obtain ⟨a, ha, he⟩ := mem_map.1 hL
        have hia : a = i := Fin.castAdd_injective _ _ he
        rw [← hia]
        exact (mem_filter.1 ha).2
      · obtain ⟨b, -, he⟩ := mem_map.1 hR
        exact absurd he.symm (castAdd_lt_natAdd i b).ne
  · constructor
    · intro h
      exact mem_union_right _ (mem_map.2 ⟨j, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    · intro h
      rcases mem_union.1 h with hL | hR
      · obtain ⟨a, -, he⟩ := mem_map.1 hL
        exact absurd he (castAdd_lt_natAdd a j).ne
      · obtain ⟨b, hb, he⟩ := mem_map.1 hR
        have hjb : b = j := Fin.natAdd_injective _ _ he
        rw [← hjb]
        exact (mem_filter.1 hb).2

lemma split_card {l r : Tr} (S : Finset (Fin (node l r).size)) :
    S.card = (partL S).card + (partR S).card := by
  conv_lhs => rw [split_eq S]
  rw [card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a, -, rfl⟩ := mem_map.1 hx
  obtain ⟨b, -, hb⟩ := mem_map.1 hy
  exact (castAdd_lt_natAdd a b).ne hb.symm

lemma gcup_partL {l r : Tr} {S : Finset (Fin (node l r).size)} (h : GCup (pt (node l r)) S) :
    GCup (pt l) (partL S) := by
  intro a ha b hb c hc h1 h2
  simp only [partL, mem_filter, mem_univ, true_and] at ha hb hc
  have := h _ ha _ hb _ hc ((castAdd_lt_iff _ _).2 h1) ((castAdd_lt_iff _ _).2 h2)
  rw [pt_left, pt_left, pt_left, cross_lmap] at this; linarith

lemma gcup_partR {l r : Tr} {S : Finset (Fin (node l r).size)} (h : GCup (pt (node l r)) S) :
    GCup (pt r) (partR S) := by
  intro a ha b hb c hc h1 h2
  simp only [partR, mem_filter, mem_univ, true_and] at ha hb hc
  have := h _ ha _ hb _ hc ((natAdd_lt_iff _ _).2 h1) ((natAdd_lt_iff _ _).2 h2)
  rw [pt_right, pt_right, pt_right, cross_rmap] at this; linarith

lemma gcap_partL {l r : Tr} {S : Finset (Fin (node l r).size)} (h : GCap (pt (node l r)) S) :
    GCap (pt l) (partL S) := by
  intro a ha b hb c hc h1 h2
  simp only [partL, mem_filter, mem_univ, true_and] at ha hb hc
  have := h _ ha _ hb _ hc ((castAdd_lt_iff _ _).2 h1) ((castAdd_lt_iff _ _).2 h2)
  rw [pt_left, pt_left, pt_left, cross_lmap] at this; linarith

lemma gcap_partR {l r : Tr} {S : Finset (Fin (node l r).size)} (h : GCap (pt (node l r)) S) :
    GCap (pt r) (partR S) := by
  intro a ha b hb c hc h1 h2
  simp only [partR, mem_filter, mem_univ, true_and] at ha hb hc
  have := h _ ha _ hb _ hc ((natAdd_lt_iff _ _).2 h1) ((natAdd_lt_iff _ _).2 h2)
  rw [pt_right, pt_right, pt_right, cross_rmap] at this; linarith

lemma two_lt {n : ℕ} {T : Finset (Fin n)} (h : 1 < T.card) : ∃ a ∈ T, ∃ b ∈ T, a < b := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact ⟨a, ha, b, hb, h'⟩
  · exact ⟨b, hb, a, ha, h'⟩

lemma cup_node {l r : Tr} (k : ℕ) :
    cupCount (pt (node l r)) (k + 2) ≤
      cupCount (pt l) (k + 2) + cupCount (pt r) (k + 2) + cupCount (pt l) (k + 1) * r.size := by
  have hl := good_pt l; have hr := good_pt r
  set A := univ.filter fun S : Finset (Fin l.size) => S.card = k + 2 ∧ GCup (pt l) S
  set B := univ.filter fun S : Finset (Fin r.size) => S.card = k + 2 ∧ GCup (pt r) S
  set C := univ.filter fun S : Finset (Fin l.size) => S.card = k + 1 ∧ GCup (pt l) S
  have hsub : (univ.filter fun S : Finset (Fin (node l r).size) =>
      S.card = k + 2 ∧ GCup (pt (node l r)) S) ⊆
      A.image (fun T => T.map (eL l r)) ∪ B.image (fun T => T.map (eR l r)) ∪
      (C ×ˢ (univ : Finset (Fin r.size))).image
        (fun x => insert (Fin.natAdd l.size x.2) (x.1.map (eL l r))) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨hc, hg⟩ := hS
    have hcard := split_card S
    have hgl := gcup_partL hg
    have hgr := gcup_partR hg
    by_cases hR : partR S = ∅
    · refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨partL S, ?_, ?_⟩))
      · simp only [A, mem_filter, mem_univ, true_and]; rw [hR] at hcard; simp at hcard
        exact ⟨by omega, hgl⟩
      · conv_rhs => rw [split_eq S, hR]
        simp
    by_cases hL : partL S = ∅
    · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨partR S, ?_, ?_⟩))
      · simp only [B, mem_filter, mem_univ, true_and]; rw [hL] at hcard; simp at hcard
        exact ⟨by omega, hgr⟩
      · conv_rhs => rw [split_eq S, hL]
        simp
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hL
    have h1 : (partR S).card = 1 := by
      have hpos := card_pos.2 (nonempty_iff_ne_empty.2 hR)
      by_contra hne
      obtain ⟨b, hb, c, hc', hbc⟩ := two_lt (show 1 < (partR S).card by omega)
      simp only [partL, partR, mem_filter, mem_univ, true_and] at ha hb hc'
      have := hg _ ha _ hb _ hc' (castAdd_lt_natAdd _ _) ((natAdd_lt_iff _ _).2 hbc)
      rw [pt_left, pt_right, pt_right] at this
      exact absurd this (not_lt.2 (turn_LRR hl hr a hbc).le)
    obtain ⟨j, hj⟩ := card_eq_one.1 h1
    refine mem_union_right _ (mem_image.2 ⟨(partL S, j), ?_, ?_⟩)
    · simp only [C, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact ⟨by omega, hgl⟩
    · dsimp only
      conv_rhs => rw [split_eq S, hj]
      rw [map_singleton, union_comm, singleton_union]
      rfl
  calc cupCount (pt (node l r)) (k + 2) ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := add_le_add (card_union_le _ _) le_rfl
    _ ≤ A.card + B.card + C.card * r.size := by
        refine add_le_add (add_le_add card_image_le card_image_le) ?_
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_fin]

lemma cap_node {l r : Tr} (k : ℕ) :
    capCount (pt (node l r)) (k + 2) ≤
      capCount (pt l) (k + 2) + capCount (pt r) (k + 2) + l.size * capCount (pt r) (k + 1) := by
  have hl := good_pt l; have hr := good_pt r
  set A := univ.filter fun S : Finset (Fin l.size) => S.card = k + 2 ∧ GCap (pt l) S
  set B := univ.filter fun S : Finset (Fin r.size) => S.card = k + 2 ∧ GCap (pt r) S
  set C := univ.filter fun S : Finset (Fin r.size) => S.card = k + 1 ∧ GCap (pt r) S
  have hsub : (univ.filter fun S : Finset (Fin (node l r).size) =>
      S.card = k + 2 ∧ GCap (pt (node l r)) S) ⊆
      A.image (fun T => T.map (eL l r)) ∪ B.image (fun T => T.map (eR l r)) ∪
      ((univ : Finset (Fin l.size)) ×ˢ C).image
        (fun x => insert (Fin.castAdd r.size x.1) (x.2.map (eR l r))) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨hc, hg⟩ := hS
    have hcard := split_card S
    have hgl := gcap_partL hg
    have hgr := gcap_partR hg
    by_cases hR : partR S = ∅
    · refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨partL S, ?_, ?_⟩))
      · simp only [A, mem_filter, mem_univ, true_and]; rw [hR] at hcard; simp at hcard
        exact ⟨by omega, hgl⟩
      · conv_rhs => rw [split_eq S, hR]
        simp
    by_cases hL : partL S = ∅
    · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨partR S, ?_, ?_⟩))
      · simp only [B, mem_filter, mem_univ, true_and]; rw [hL] at hcard; simp at hcard
        exact ⟨by omega, hgr⟩
      · conv_rhs => rw [split_eq S, hL]
        simp
    obtain ⟨c, hc'⟩ := nonempty_iff_ne_empty.2 hR
    have h1 : (partL S).card = 1 := by
      have hpos := card_pos.2 (nonempty_iff_ne_empty.2 hL)
      by_contra hne
      obtain ⟨a, ha, b, hb, hab⟩ := two_lt (show 1 < (partL S).card by omega)
      simp only [partL, partR, mem_filter, mem_univ, true_and] at ha hb hc'
      have := hg _ ha _ hb _ hc' ((castAdd_lt_iff _ _).2 hab) (castAdd_lt_natAdd _ _)
      rw [pt_left, pt_left, pt_right] at this
      exact absurd this (not_lt.2 (turn_LLR hl hr hab c).le)
    obtain ⟨i, hi⟩ := card_eq_one.1 h1
    refine mem_union_right _ (mem_image.2 ⟨(i, partR S), ?_, ?_⟩)
    · simp only [C, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨by omega, hgr⟩
    · dsimp only
      conv_rhs => rw [split_eq S, hi]
      rw [map_singleton, singleton_union]
      rfl
  calc capCount (pt (node l r)) (k + 2) ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := add_le_add (card_union_le _ _) le_rfl
    _ ≤ A.card + B.card + l.size * C.card := by
        refine add_le_add (add_le_add card_image_le card_image_le) ?_
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_fin]


/-! ## Balanced Erdős–Szekeres trees and uniform polynomial-divisor chain bound -/

lemma cupCount_zero {N : ℕ} (p : Fin N → Plane) : cupCount p 0 ≤ 1 := by
  calc cupCount p 0 ≤ (powersetCard 0 (univ : Finset (Fin N))).card := by
        refine card_le_card fun S hS => ?_
        exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hS).2.1⟩
    _ = 1 := by simp

lemma capCount_zero {N : ℕ} (p : Fin N → Plane) : capCount p 0 ≤ 1 := by
  calc capCount p 0 ≤ (powersetCard 0 (univ : Finset (Fin N))).card := by
        refine card_le_card fun S hS => ?_
        exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hS).2.1⟩
    _ = 1 := by simp

lemma cupCount_one {N : ℕ} (p : Fin N → Plane) : cupCount p 1 = N := by
  have heq : (univ.filter fun S : Finset (Fin N) => S.card = 1 ∧ GCup p S) =
      powersetCard 1 (univ : Finset (Fin N)) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨x, rfl⟩ := card_eq_one.1 h
    intro a ha b hb _ _ hab _
    rw [mem_singleton.1 ha, mem_singleton.1 hb] at hab
    exact absurd hab (lt_irrefl _)
  simp [cupCount, heq]

lemma capCount_one {N : ℕ} (p : Fin N → Plane) : capCount p 1 = N := by
  have heq : (univ.filter fun S : Finset (Fin N) => S.card = 1 ∧ GCap p S) =
      powersetCard 1 (univ : Finset (Fin N)) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨x, rfl⟩ := card_eq_one.1 h
    intro a ha b hb _ _ hab _
    rw [mem_singleton.1 ha, mem_singleton.1 hb] at hab
    exact absurd hab (lt_irrefl _)
  simp [capCount, heq]

lemma cupCount_leaf_of_two_le {m : ℕ} (hm : 2 ≤ m) : cupCount (pt leaf) m = 0 := by
  rw [← Nat.le_zero]
  calc cupCount (pt leaf) m ≤ (powersetCard m (univ : Finset (Fin leaf.size))).card := by
        refine card_le_card fun S hS => ?_
        exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hS).2.1⟩
    _ = (leaf.size).choose m := by simp
    _ = 0 := Nat.choose_eq_zero_of_lt (by simp [size]; omega)

lemma capCount_leaf_of_two_le {m : ℕ} (hm : 2 ≤ m) : capCount (pt leaf) m = 0 := by
  rw [← Nat.le_zero]
  calc capCount (pt leaf) m ≤ (powersetCard m (univ : Finset (Fin leaf.size))).card := by
        refine card_le_card fun S hS => ?_
        exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hS).2.1⟩
    _ = (leaf.size).choose m := by simp
    _ = 0 := Nat.choose_eq_zero_of_lt (by simp [size]; omega)

def ES : ℕ → ℕ → Tr
  | 0, _ => leaf
  | _ + 1, 0 => leaf
  | a + 1, b + 1 => node (ES a (b + 1)) (ES (a + 1) b)

lemma es_size : ∀ a b : ℕ, (ES a b).size = (a + b).choose a
  | 0, b => by simp [ES, size]
  | a + 1, 0 => by simp [ES, size]
  | a + 1, b + 1 => by
      simp only [ES, size, es_size a (b + 1), es_size (a + 1) b]
      have h1 : a + (b + 1) = a + b + 1 := by omega
      have h2 : a + 1 + b = a + b + 1 := by omega
      have h3 : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
      rw [h1, h2, h3, ← Nat.choose_succ_succ]

lemma es_zero_left (b : ℕ) : ES 0 b = leaf := by cases b <;> simp [ES]
lemma es_zero_right (a : ℕ) : ES a 0 = leaf := by cases a <;> simp [ES]

lemma es_size_symm (a b : ℕ) : (ES a b).size = (ES b a).size := by
  rw [es_size, es_size]
  have h := Nat.choose_symm (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h, add_comm]

def esCoeff : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, 0, 0 => 1
  | _ + 1, 0, _ + 1 => 0
  | a + 1, b + 1, 0 => esCoeff a (b + 1) 0 + esCoeff (a + 1) b 0
  | a + 1, b + 1, s + 1 =>
      esCoeff a (b + 1) (s + 1) + esCoeff (a + 1) b (s + 1) +
        esCoeff a (b + 1) s * (ES (a + 1) b).size

lemma esCoeff_zero : ∀ a b : ℕ, esCoeff a b 0 = (ES a b).size
  | 0, _ => by simp [esCoeff, es_zero_left, size]
  | _ + 1, 0 => by simp [esCoeff, ES, size]
  | a + 1, b + 1 => by simp only [esCoeff, ES, size, esCoeff_zero a (b + 1), esCoeff_zero (a + 1) b]

lemma esCoeff_eq_zero : ∀ a b s : ℕ, a < s → esCoeff a b s = 0
  | 0, _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _, _ + 1, _ => by simp [esCoeff]
  | _ + 1, 0, 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ + 1, _ => by simp [esCoeff]
  | _ + 1, _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, s + 1, h => by
      simp only [esCoeff, esCoeff_eq_zero a (b + 1) (s + 1) (by omega),
        esCoeff_eq_zero (a + 1) b (s + 1) h, esCoeff_eq_zero a (b + 1) s (by omega)]
      simp

lemma cup_es : ∀ a b : ℕ, ∀ σ : Tr, ∀ m : ℕ, 1 ≤ m →
    cupCount (pt ((ES a b).subst σ)) m ≤
      ∑ s ∈ range m, esCoeff a b s * σ.size ^ s * cupCount (pt σ) (m - s)
  | 0, b, σ, m, hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [es_zero_left, Finset.sum_range_succ']
      simp [subst, esCoeff]
  | a + 1, 0, σ, m, hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [es_zero_right, Finset.sum_range_succ']
      simp [subst, esCoeff]
  | a + 1, b + 1, σ, m, hm => by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [Finset.sum_range_one]
        simp [cupCount_one, size_subst, esCoeff_zero]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have heq : (ES (a + 1) (b + 1)).subst σ =
            node ((ES a (b + 1)).subst σ) ((ES (a + 1) b).subst σ) := by simp [ES, subst]
        rw [heq]
        have hnode := cup_node (l := (ES a (b + 1)).subst σ) (r := (ES (a + 1) b).subst σ) k
        have ihL := cup_es a (b + 1) σ (k + 2) (by omega)
        have ihR := cup_es (a + 1) b σ (k + 2) (by omega)
        have ihL1 := cup_es a (b + 1) σ (k + 1) (by omega)
        have hsz : ((ES (a + 1) b).subst σ).size = (ES (a + 1) b).size * σ.size := size_subst _ _
        have hmul : cupCount (pt ((ES a (b + 1)).subst σ)) (k + 1) *
            ((ES (a + 1) b).subst σ).size ≤
            (∑ s ∈ range (k + 1), esCoeff a (b + 1) s * σ.size ^ s * cupCount (pt σ) (k + 1 - s)) *
              ((ES (a + 1) b).size * σ.size) :=
          (Nat.mul_le_mul_right _ ihL1).trans_eq (by rw [hsz])
        refine hnode.trans ((Nat.add_le_add (Nat.add_le_add ihL ihR) hmul).trans ?_)
        conv_lhs => arg 1; arg 1; rw [show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ']
        conv_lhs => arg 1; arg 2; rw [show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ']
        conv_lhs => arg 2; rw [Finset.sum_mul]
        conv_rhs => rw [show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ']
        have hsum : (∑ s ∈ range (k + 1), esCoeff a (b + 1) (s + 1) * σ.size ^ (s + 1) *
              cupCount (pt σ) (k + 1 + 1 - (s + 1))) +
            (∑ s ∈ range (k + 1), esCoeff (a + 1) b (s + 1) * σ.size ^ (s + 1) *
              cupCount (pt σ) (k + 1 + 1 - (s + 1))) +
            (∑ s ∈ range (k + 1), esCoeff a (b + 1) s * σ.size ^ s *
              cupCount (pt σ) (k + 1 - s) * ((ES (a + 1) b).size * σ.size)) =
            ∑ s ∈ range (k + 1), esCoeff (a + 1) (b + 1) (s + 1) * σ.size ^ (s + 1) *
              cupCount (pt σ) (k + 1 + 1 - (s + 1)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [esCoeff, pow_succ, Nat.succ_sub_succ_eq_sub]
          ring
        have h0 : esCoeff a (b + 1) 0 * σ.size ^ 0 * cupCount (pt σ) (k + 1 + 1 - 0) +
            esCoeff (a + 1) b 0 * σ.size ^ 0 * cupCount (pt σ) (k + 1 + 1 - 0) =
            esCoeff (a + 1) (b + 1) 0 * σ.size ^ 0 * cupCount (pt σ) (k + 1 + 1 - 0) := by
          simp only [esCoeff]; ring
        linarith only [hsum, h0]

lemma cap_es : ∀ a b : ℕ, ∀ σ : Tr, ∀ m : ℕ, 1 ≤ m →
    capCount (pt ((ES a b).subst σ)) m ≤
      ∑ s ∈ range m, esCoeff b a s * σ.size ^ s * capCount (pt σ) (m - s)
  | 0, b, σ, m, hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [es_zero_left, Finset.sum_range_succ']
      cases b <;> simp [subst, esCoeff]
  | a + 1, 0, σ, m, hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [es_zero_right, Finset.sum_range_succ']
      simp [subst, esCoeff]
  | a + 1, b + 1, σ, m, hm => by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [Finset.sum_range_one]
        simp [capCount_one, size_subst, esCoeff_zero, es_size_symm]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have heq : (ES (a + 1) (b + 1)).subst σ =
            node ((ES a (b + 1)).subst σ) ((ES (a + 1) b).subst σ) := by simp [ES, subst]
        rw [heq]
        have hnode := cap_node (l := (ES a (b + 1)).subst σ) (r := (ES (a + 1) b).subst σ) k
        have ihL := cap_es a (b + 1) σ (k + 2) (by omega)
        have ihR := cap_es (a + 1) b σ (k + 2) (by omega)
        have ihR1 := cap_es (a + 1) b σ (k + 1) (by omega)
        have hsz : ((ES a (b + 1)).subst σ).size = (ES (b + 1) a).size * σ.size := by
          rw [size_subst, es_size_symm a (b + 1)]
        have hmul : ((ES a (b + 1)).subst σ).size *
            capCount (pt ((ES (a + 1) b).subst σ)) (k + 1) ≤
            ((ES (b + 1) a).size * σ.size) *
              (∑ s ∈ range (k + 1), esCoeff b (a + 1) s * σ.size ^ s *
                capCount (pt σ) (k + 1 - s)) :=
          (Nat.mul_le_mul_left _ ihR1).trans_eq (by rw [hsz])
        refine hnode.trans ((Nat.add_le_add (Nat.add_le_add ihL ihR) hmul).trans ?_)
        conv_lhs => arg 1; arg 1; rw [show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ']
        conv_lhs => arg 1; arg 2; rw [show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ']
        conv_lhs => arg 2; rw [Finset.mul_sum]
        conv_rhs => rw [show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ']
        have hsum : (∑ s ∈ range (k + 1), esCoeff (b + 1) a (s + 1) * σ.size ^ (s + 1) *
              capCount (pt σ) (k + 1 + 1 - (s + 1))) +
            (∑ s ∈ range (k + 1), esCoeff b (a + 1) (s + 1) * σ.size ^ (s + 1) *
              capCount (pt σ) (k + 1 + 1 - (s + 1))) +
            (∑ s ∈ range (k + 1), ((ES (b + 1) a).size * σ.size) *
              (esCoeff b (a + 1) s * σ.size ^ s * capCount (pt σ) (k + 1 - s))) =
            ∑ s ∈ range (k + 1), esCoeff (b + 1) (a + 1) (s + 1) * σ.size ^ (s + 1) *
              capCount (pt σ) (k + 1 + 1 - (s + 1)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [esCoeff, pow_succ, Nat.succ_sub_succ_eq_sub]
          ring
        have h0 : esCoeff (b + 1) a 0 * σ.size ^ 0 * capCount (pt σ) (k + 1 + 1 - 0) +
            esCoeff b (a + 1) 0 * σ.size ^ 0 * capCount (pt σ) (k + 1 + 1 - 0) =
            esCoeff (b + 1) (a + 1) 0 * σ.size ^ 0 * capCount (pt σ) (k + 1 + 1 - 0) := by
          simp only [esCoeff]; ring
        linarith only [hsum, h0]

def qExp (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => (m + 2) + qExp r (m + 2 - max r 1)

lemma qExp_eq_of_two_le {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) :
    qExp r m = m + qExp r (m - r) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp [qExp, max_eq_left hr]

lemma qExp_mono {r : ℕ} (hr : 1 ≤ r) : Monotone (qExp r) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m 2 with hm | hm
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [qExp]
    · rw [qExp_eq_of_two_le (m := m) hr hm, qExp_eq_of_two_le (m := m + 1) hr (by omega)]
      by_cases hmr : m < r
      · have h1 : m - r = 0 := by omega
        rw [h1, show qExp r 0 = 0 by simp [qExp]]; omega
      · have h1 : m + 1 - r = (m - r) + 1 := by omega
        rw [h1]
        have := ih (m - r) (by omega)
        omega

lemma qExp_quad {r : ℕ} (hr : 1 ≤ r) : ∀ m : ℕ, m ^ 2 ≤ 2 * r * (qExp r m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m 2 with hm | hm
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simp [qExp]
      · simp [qExp]; omega
    · rw [qExp_eq_of_two_le hr hm]
      by_cases hmr : m < r
      · have h1 : m - r = 0 := by omega
        rw [h1, show qExp r 0 = 0 by simp [qExp]]
        calc m ^ 2 = m * m := sq m
          _ ≤ r * m := Nat.mul_le_mul_right m hmr.le
          _ ≤ (2 * r) * (m + 0 + 1) := Nat.mul_le_mul (by omega) (by omega)
      · obtain ⟨d, rfl⟩ : ∃ d, m = d + r := ⟨m - r, by omega⟩
        rw [Nat.add_sub_cancel]
        have hd := ih d (by omega)
        have hid : (d + r) ^ 2 + r ^ 2 = 2 * r * (d + r) + d ^ 2 := by ring
        have hmul : 2 * r * (d + r + qExp r d + 1) =
            2 * r * (d + r) + 2 * r * (qExp r d + 1) := by ring
        omega

def esB (r : ℕ) : ℕ := ∑ s ∈ range (r + 1), esCoeff r r s
def esG (r : ℕ) : ℕ := 2 * esB r

lemma esM_ge_two {r : ℕ} (hr : 1 ≤ r) : 2 ≤ (ES r r).size := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [ES, size]
  have h1 := size_pos (ES k (k + 1))
  have h2 := size_pos (ES (k + 1) k)
  omega

lemma esG_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ esG r := by
  have h0 : 0 ∈ range (r + 1) := mem_range.2 (by omega)
  have hle : esCoeff r r 0 ≤ esB r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  rw [esCoeff_zero] at hle
  have := esM_ge_two hr
  unfold esG
  omega

lemma sum_esCoeff_shift_le (r l : ℕ) :
    ∑ s ∈ range l, esCoeff r r (s + 1) ≤ esB r := by
  calc ∑ s ∈ range l, esCoeff r r (s + 1)
      = ∑ s ∈ (range l).filter (fun s => s < r), esCoeff r r (s + 1) := by
          symm
          refine Finset.sum_filter_of_ne fun s _ hne => ?_
          by_contra hlt
          exact hne (esCoeff_eq_zero r r (s + 1) (by omega))
    _ = ∑ u ∈ ((range l).filter (fun s => s < r)).image (fun s => s + 1), esCoeff r r u := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
    _ ≤ ∑ u ∈ range (r + 1), esCoeff r r u := by
          refine Finset.sum_le_sum_of_subset fun u hu => ?_
          obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
          have hsr := (mem_filter.1 hs).2
          exact mem_range.2 (by omega)

lemma iter_chain_bound {r : ℕ} (hr : 1 ≤ r) (F : Tr → ℕ → ℕ)
    (h0 : ∀ τ, F τ 0 ≤ 1)
    (h1 : ∀ τ, F τ 1 = τ.size)
    (hleaf : ∀ m, 2 ≤ m → F leaf m = 0)
    (hstep : ∀ σ m, 1 ≤ m → F ((ES r r).subst σ) m ≤
      ∑ s ∈ range m, esCoeff r r s * σ.size ^ s * F σ (m - s)) :
    ∀ t m : ℕ, (ES r r).size ^ (qExp r m) * F ((ES r r).iter t) m ≤
      (esG r) ^ m * (((ES r r).size ^ t) ^ m) := by
  set M := (ES r r).size with hM_def
  have hM2 : 2 ≤ M := esM_ge_two hr
  have hG1 : 1 ≤ esG r := esG_pos hr
  intro t
  induction t with
  | zero =>
    intro m
    rcases lt_or_ge m 2 with hm | hm
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simp only [qExp, pow_zero, one_mul, iter]
        exact h0 leaf
      · simp only [qExp, pow_zero, pow_one, iter, h1, size, mul_one]
        exact hG1
    · simp only [iter, hleaf m hm, mul_zero, zero_le]
  | succ t ih =>
    intro m
    rcases lt_or_ge m 2 with hm | hm
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simp only [qExp, pow_zero, one_mul]
        exact h0 _
      · simp only [qExp, pow_zero, one_mul, pow_one, h1, size_iter]
        exact Nat.le_mul_of_pos_left _ hG1
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
      have hst := hstep ((ES r r).iter t) (l + 2) (by omega)
      rw [size_iter, show l + 2 = (l + 1) + 1 by rfl, Finset.sum_range_succ'] at hst
      simp only [esCoeff_zero, ← hM_def, pow_zero, mul_one, Nat.sub_zero] at hst
      have hmul := Nat.mul_le_mul_left (M ^ qExp r (l + 2)) hst
      rw [mul_add] at hmul
      -- Piece 1: s = 0 term
      have hP1 : 2 * (M ^ qExp r (l + 2) * (M * F ((ES r r).iter t) (l + 2))) ≤
          M ^ (l + 2) * ((esG r) ^ (l + 2) * ((M ^ t) ^ (l + 2))) := by
        have hih0 := ih (l + 2)
        have h2M : 2 * M ≤ M ^ (l + 2) := by
          calc 2 * M ≤ M * M := Nat.mul_le_mul_right M hM2
            _ = M ^ 2 := by ring
            _ ≤ M ^ (l + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 * (M ^ qExp r (l + 2) * (M * F ((ES r r).iter t) (l + 2)))
            = (2 * M) * (M ^ qExp r (l + 2) * F ((ES r r).iter t) (l + 2)) := by ring
          _ ≤ (M ^ (l + 2)) * ((esG r) ^ (l + 2) * ((M ^ t) ^ (l + 2))) :=
              Nat.mul_le_mul h2M hih0
      -- Piece 2: s + 1 terms
      have hP2_sum : M ^ qExp r (l + 2) *
          (∑ s ∈ range (l + 1), esCoeff r r (s + 1) * (M ^ t) ^ (s + 1) *
            F ((ES r r).iter t) (l + 2 - (s + 1))) ≤
          ∑ s ∈ range (l + 1), esCoeff r r (s + 1) *
            (M ^ (l + 2) * (esG r) ^ (l + 1) * ((M ^ t) ^ (l + 2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        have hsl : s < l + 1 := mem_range.1 hs
        by_cases hsr : r < s + 1
        · simp [esCoeff_eq_zero r r (s + 1) hsr]
        · have hqle : qExp r (l + 2 - r) ≤ qExp r (l + 2 - (s + 1)) :=
            qExp_mono hr (by omega)
          have hMpow : M ^ qExp r (l + 2 - r) ≤ M ^ qExp r (l + 2 - (s + 1)) :=
            Nat.pow_le_pow_right (by omega) hqle
          have hqeq : M ^ qExp r (l + 2) = M ^ (l + 2) * M ^ qExp r (l + 2 - r) := by
            rw [qExp_eq_of_two_le hr (by omega), pow_add]
          have hihs := ih (l + 2 - (s + 1))
          have hGpow : (esG r) ^ (l + 2 - (s + 1)) ≤ (esG r) ^ (l + 1) :=
            Nat.pow_le_pow_right hG1 (by omega)
          have hNpow : (M ^ t) ^ (s + 1) * (M ^ t) ^ (l + 2 - (s + 1)) = (M ^ t) ^ (l + 2) := by
            rw [← pow_add, show s + 1 + (l + 2 - (s + 1)) = l + 2 by omega]
          calc M ^ qExp r (l + 2) * (esCoeff r r (s + 1) * (M ^ t) ^ (s + 1) *
                F ((ES r r).iter t) (l + 2 - (s + 1)))
              = (esCoeff r r (s + 1) * M ^ (l + 2) * (M ^ t) ^ (s + 1)) *
                  (M ^ qExp r (l + 2 - r) * F ((ES r r).iter t) (l + 2 - (s + 1))) := by
                  rw [hqeq]; ring
            _ ≤ (esCoeff r r (s + 1) * M ^ (l + 2) * (M ^ t) ^ (s + 1)) *
                  (M ^ qExp r (l + 2 - (s + 1)) * F ((ES r r).iter t) (l + 2 - (s + 1))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMpow)
            _ ≤ (esCoeff r r (s + 1) * M ^ (l + 2) * (M ^ t) ^ (s + 1)) *
                  ((esG r) ^ (l + 2 - (s + 1)) * (M ^ t) ^ (l + 2 - (s + 1))) :=
                  Nat.mul_le_mul_left _ hihs
            _ = (esCoeff r r (s + 1) * M ^ (l + 2) * ((M ^ t) ^ (s + 1) *
                  (M ^ t) ^ (l + 2 - (s + 1)))) * (esG r) ^ (l + 2 - (s + 1)) := by ring
            _ = (esCoeff r r (s + 1) * M ^ (l + 2) * (M ^ t) ^ (l + 2)) *
                  (esG r) ^ (l + 2 - (s + 1)) := by rw [hNpow]
            _ ≤ (esCoeff r r (s + 1) * M ^ (l + 2) * (M ^ t) ^ (l + 2)) * (esG r) ^ (l + 1) :=
                  Nat.mul_le_mul_left _ hGpow
            _ = esCoeff r r (s + 1) * (M ^ (l + 2) * (esG r) ^ (l + 1) * ((M ^ t) ^ (l + 2))) := by
                  ring
      have hP2 : 2 * (M ^ qExp r (l + 2) *
          (∑ s ∈ range (l + 1), esCoeff r r (s + 1) * (M ^ t) ^ (s + 1) *
            F ((ES r r).iter t) (l + 2 - (s + 1)))) ≤
          M ^ (l + 2) * ((esG r) ^ (l + 2) * ((M ^ t) ^ (l + 2))) := by
        rw [← Finset.sum_mul] at hP2_sum
        have hB := Nat.mul_le_mul_right
          (M ^ (l + 2) * (esG r) ^ (l + 1) * ((M ^ t) ^ (l + 2))) (sum_esCoeff_shift_le r (l + 1))
        have hcomb := hP2_sum.trans hB
        have hGeq : (esG r) ^ (l + 2) = 2 * esB r * (esG r) ^ (l + 1) := by
          rw [pow_succ', esG]
        calc 2 * (M ^ qExp r (l + 2) * _)
            ≤ 2 * (esB r * (M ^ (l + 2) * (esG r) ^ (l + 1) * ((M ^ t) ^ (l + 2)))) :=
              Nat.mul_le_mul_left 2 hcomb
          _ = M ^ (l + 2) * ((2 * esB r * (esG r) ^ (l + 1)) * ((M ^ t) ^ (l + 2))) := by ring
          _ = M ^ (l + 2) * ((esG r) ^ (l + 2) * ((M ^ t) ^ (l + 2))) := by rw [← hGeq]
      have htot : 2 * (M ^ qExp r (l + 2) * F ((ES r r).iter (t + 1)) (l + 2)) ≤
          2 * ((esG r) ^ (l + 2) * ((M ^ (t + 1)) ^ (l + 2))) := by
        have hrw : M ^ (l + 2) * ((esG r) ^ (l + 2) * ((M ^ t) ^ (l + 2))) =
            (esG r) ^ (l + 2) * ((M ^ (t + 1)) ^ (l + 2)) := by
          rw [pow_succ' M t, mul_pow]; ring
        change 2 * (M ^ qExp r (l + 2) * F ((ES r r).subst ((ES r r).iter t)) (l + 2)) ≤ _
        linarith only [hmul, hP1, hP2, hrw]
      exact Nat.le_of_mul_le_mul_left htot (by decide)

/-! ## Final assembly -/

lemma cross_swap12 (a b c : Plane) : cross b a c = -cross a b c := by
  simp only [cross]; ring

lemma cross_swap23 (a b c : Plane) : cross a c b = -cross a b c := by
  simp only [cross]; ring

lemma gp_sorted {N : ℕ} {p : Fin N → Plane} (hp : Good p) {a b c : Fin N}
    (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) : cross (p a) (p b) (p c) ≠ 0 := by
  rcases lt_or_gt_of_ne hbc with hbc' | hcb
  · exact hp.gp a b c hab hbc'
  · rcases lt_or_gt_of_ne hac with hac' | hca
    · rw [cross_swap23]; exact neg_ne_zero.2 (hp.gp a c b hac' hcb)
    · rw [cross_swap23, cross_swap12]
      exact neg_ne_zero.2 (neg_ne_zero.2 (hp.gp c a b hca hab))

lemma good_gp {N : ℕ} {p : Fin N → Plane} (hp : Good p) : GeneralPosition p := by
  have hx : StrictMono fun i => (p i).1 := fun _ _ h => hp.mono _ _ h
  refine ⟨fun i j h => hx.injective (congrArg Prod.fst h), ?_⟩
  intro a b c hab hac hbc
  rcases lt_or_gt_of_ne hab with hab' | hba
  · exact gp_sorted hp hab' hac hbc
  · rw [cross_swap12]; exact neg_ne_zero.2 (gp_sorted hp hba hbc hac)

lemma sq_add_le_two_mul_add_sq (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (a + (a + d)) ^ 2 + d ^ 2 = 2 * (a ^ 2 + (a + d) ^ 2) := by ring
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (b + d + b) ^ 2 + d ^ 2 = 2 * ((b + d) ^ 2 + b ^ 2) := by ring
    omega

lemma cup_iter_bound {r : ℕ} (hr : 1 ≤ r) (t m : ℕ) :
    (ES r r).size ^ (qExp r m) * cupCount (pt ((ES r r).iter t)) m ≤
      (esG r) ^ m * (((ES r r).size ^ t) ^ m) :=
  iter_chain_bound hr (fun τ m => cupCount (pt τ) m)
    (fun τ => cupCount_zero (pt τ))
    (fun τ => cupCount_one (pt τ))
    (fun _ hm => cupCount_leaf_of_two_le hm)
    (fun σ m hm => cup_es r r σ m hm) t m

lemma cap_iter_bound {r : ℕ} (hr : 1 ≤ r) (t m : ℕ) :
    (ES r r).size ^ (qExp r m) * capCount (pt ((ES r r).iter t)) m ≤
      (esG r) ^ m * (((ES r r).size ^ t) ^ m) :=
  iter_chain_bound hr (fun τ m => capCount (pt τ) m)
    (fun τ => capCount_zero (pt τ))
    (fun τ => capCount_one (pt τ))
    (fun _ hm => capCount_leaf_of_two_le hm)
    (fun σ m hm => cap_es r r σ m hm) t m

theorem density_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ) ^ (-((1 / 2 - ε) * (k : ℝ) ^ 2)) := by
  obtain ⟨r, hr, hAsym⟩ := asym ε hε
  obtain ⟨K, hK⟩ := hAsym (esG r)
  refine ⟨K, fun k hk => ?_⟩
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
  let f : ℕ → ℕ := fun j => qExp r j + qExp r (k - j)
  let Q : ℕ := (Finset.range (k + 1)).inf' hne f
  have hQ_quad : k ^ 2 ≤ 4 * r * (Q + 2) := by
    obtain ⟨j₀, hj₀, hQj₀⟩ := Finset.exists_mem_eq_inf' hne f
    have hjle : j₀ ≤ k := by have := Finset.mem_range.1 hj₀; omega
    have h1 := qExp_quad hr j₀
    have h2 := qExp_quad hr (k - j₀)
    have h3 := sq_add_le_two_mul_add_sq j₀ (k - j₀)
    rw [show j₀ + (k - j₀) = k by omega] at h3
    change Q = qExp r j₀ + qExp r (k - j₀) at hQj₀
    calc k ^ 2 ≤ 2 * (j₀ ^ 2 + (k - j₀) ^ 2) := h3
      _ ≤ 2 * (2 * r * (qExp r j₀ + 1) + 2 * r * (qExp r (k - j₀) + 1)) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add h1 h2)
      _ = 4 * r * (Q + 2) := by rw [hQj₀]; ring
  refine (limitingDensity_le k _ ?_).trans (hK k hk Q hQ_quad)
  intro N₀
  let t := max N₀ k
  set τ := (ES r r).iter t with hτ_def
  set M := (ES r r).size with hM_def
  have hM2 : 2 ≤ M := esM_ge_two hr
  have hM_choose : M = (2 * r).choose r := by rw [hM_def, es_size, two_mul]
  have hτ_size : τ.size = M ^ t := size_iter (ES r r) t
  have ht_le : t ≤ τ.size := by
    rw [hτ_size]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hM2 t)
  have hN₀ : N₀ ≤ τ.size := (le_max_left N₀ k).trans ht_le
  have hk_le : k ≤ τ.size := (le_max_right N₀ k).trans ht_le
  refine ⟨τ.size, hN₀, ?_⟩
  have hgood := good_pt τ
  have hgp := good_gp hgood
  have hx : StrictMono fun i => (pt τ i).1 := fun _ _ h => hgood.mono _ _ h
  refine (extremal_le_of_config k τ.size (pt τ) hgp).trans ?_
  set C := Set.ncard {S : Finset (Fin τ.size) | S.card = k ∧ ConvexVertices (pt τ) S}
  have hC_le : C ≤ ∑ j ∈ Finset.range (k + 1), cupCount (pt τ) j * capCount (pt τ) (k - j) :=
    convex_count_le (pt τ) hx hgp.2 k
  have hNat : M ^ Q * C ≤ ((k + 1) * k ^ k * (esG r) ^ k) * τ.size.choose k := by
    calc M ^ Q * C
        ≤ M ^ Q * ∑ j ∈ Finset.range (k + 1), cupCount (pt τ) j * capCount (pt τ) (k - j) :=
            Nat.mul_le_mul_left _ hC_le
      _ = ∑ j ∈ Finset.range (k + 1), M ^ Q * (cupCount (pt τ) j * capCount (pt τ) (k - j)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (esG r) ^ k * τ.size ^ k := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ k := by have := Finset.mem_range.1 hj; omega
            have hQle : Q ≤ qExp r j + qExp r (k - j) := Finset.inf'_le f hj
            have hMpow : M ^ Q ≤ M ^ qExp r j * M ^ qExp r (k - j) := by
              rw [← pow_add]
              exact Nat.pow_le_pow_right (by omega) hQle
            have hcup := cup_iter_bound hr t j
            have hcap := cap_iter_bound hr t (k - j)
            rw [← hM_def, ← hτ_def, ← hτ_size] at hcup hcap
            calc M ^ Q * (cupCount (pt τ) j * capCount (pt τ) (k - j))
                ≤ (M ^ qExp r j * M ^ qExp r (k - j)) *
                    (cupCount (pt τ) j * capCount (pt τ) (k - j)) :=
                    Nat.mul_le_mul_right _ hMpow
              _ = (M ^ qExp r j * cupCount (pt τ) j) *
                    (M ^ qExp r (k - j) * capCount (pt τ) (k - j)) := by ring
              _ ≤ ((esG r) ^ j * τ.size ^ j) * ((esG r) ^ (k - j) * τ.size ^ (k - j)) :=
                    Nat.mul_le_mul hcup hcap
              _ = ((esG r) ^ j * (esG r) ^ (k - j)) * (τ.size ^ j * τ.size ^ (k - j)) := by ring
              _ = (esG r) ^ k * τ.size ^ k := by
                    rw [← pow_add, ← pow_add, show j + (k - j) = k by omega]
      _ = (k + 1) * ((esG r) ^ k * τ.size ^ k) := by
            simp [Finset.sum_const]
      _ ≤ (k + 1) * ((esG r) ^ k * (τ.size.choose k * k ^ k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_choose_mul τ.size k hk_le))
      _ = ((k + 1) * k ^ k * (esG r) ^ k) * τ.size.choose k := by ring
  have hCpos : (0 : ℝ) < (τ.size.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_le
  have hMpos : (0 : ℝ) < ((Nat.choose (2 * r) r : ℝ) ^ Q) := by
    rw [← hM_choose]; positivity
  rw [div_le_div_iff₀ hCpos hMpos]
  have hR : ((M : ℝ) ^ Q) * (C : ℝ) ≤
      ((k + 1 : ℝ) * (k : ℝ) ^ k * (esG r : ℝ) ^ k) * (τ.size.choose k : ℝ) := by
    exact_mod_cast hNat
  rw [hM_choose] at hR
  rw [mul_comm]
  exact hR

end H838

end

theorem solution:
    (∀ k : ℕ, 3 ≤ k → Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ)^(-((1/2-ε)*(k : ℝ)^2)) :=
  ⟨fun k _ => H838.extremal_tendsto k, H838.density_upper⟩
