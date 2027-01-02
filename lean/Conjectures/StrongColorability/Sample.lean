import Conjectures.StrongColorability.Color

/-!
# Sampling a graph with parts of fixed size

Every part has `s` slots, and every slot holds an independent uniform vertex of its part. Two slots of
different parts are adjacent when their vertices are. If every part has at least `(2 + ε) d` vertices,
then a slot rarely has more than `s / 2` neighbors, by a bound for the variance.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

variable {V ι : Type} {s : ℕ}

/-- The graph on the slots. -/
def slotG (G : SimpleGraph V) (cell : ι → Finset V) (X : ι × Fin s → V) :
    SimpleGraph (ι × Fin s) where
  Adj a b := a.1 ≠ b.1 ∧ X a ∈ cell a.1 ∧ X b ∈ cell b.1 ∧ G.Adj (X a) (X b)
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

/-- The weight of a slot. -/
def slotW (cell : ι → Finset V) (w : V → ℝ) (X : ι × Fin s → V) (a : ι × Fin s) : ℝ :=
  if X a ∈ cell a.1 then w (X a) else 0

/-- The graph on the cells: two cells are adjacent when an edge joins them. -/
def cellG (G : SimpleGraph V) (cell : ι → Finset V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ u ∈ cell i, ∃ v ∈ cell j, G.Adj u v
  symm.symm := fun _ _ ⟨h, u, hu, v, hv, e⟩ => ⟨h.symm, v, hv, u, hu, e.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

variable {G : SimpleGraph V} {cell : ι → Finset V} {X X' : ι × Fin s → V} {w w' : V → ℝ}

lemma slotG_parted : Parted (slotG G cell X) := fun _ _ h => h.1

lemma pg_slotG : pg (slotG G cell X) ≤ cellG G cell := by
  rintro i j ⟨h, a, b, e⟩
  exact ⟨h, _, e.2.1, _, e.2.2.1, e.2.2.2⟩

lemma slotW_nonneg (hw : ∀ v, 0 ≤ w v) (a : ι × Fin s) : 0 ≤ slotW cell w X a := by
  unfold slotW; split_ifs; exacts [hw _, le_rfl]

lemma slot_agree {C : Type} {col col' : ι → C} {i : ι}
    (hX : ∀ j ∈ ball (cellG G cell) 1 i, ∀ a, X (j, a) = X' (j, a))
    (hw : ∀ v ∈ cell i, w v = w' v) (hc : col i = col' i) :
    Agree (slotG G cell X) (slotG G cell X') (slotW cell w X) (slotW cell w' X') col col' i := by
  have h0 := hX i self_mem_ball
  have sub : ∀ (Y Y' : ι × Fin s → V), (∀ j ∈ ball (cellG G cell) 1 i, ∀ a, Y (j, a) = Y' (j, a)) →
      ∀ a b, (slotG G cell Y).Adj (i, a) b → (slotG G cell Y').Adj (i, a) b := by
    intro Y Y' h a b e
    have hb := h b.1 (adj_mem_ball (pg_slotG (slotG_parted.pg_adj e)) le_rfl) b.2
    have ha := h i self_mem_ball a
    obtain ⟨e1, e2, e3, e4⟩ := e
    have hb : Y b = Y' b := hb
    exact ⟨e1, ha ▸ e2, hb ▸ e3, by rw [← ha, ← hb]; exact e4⟩
  refine ⟨fun a => ?_, fun a => ?_, hc⟩
  · funext b
    exact propext ⟨sub X X' hX a b, sub X' X (fun j hj a => (hX j hj a).symm) a b⟩
  · unfold slotW
    rw [← h0 a]
    split_ifs with h
    · exact hw _ h
    · rfl

variable [Fintype V] [Fintype ι]

/-- The law of the slots. -/
def slotP (cell : ι → Finset V) (a : ι × Fin s) (v : V) : ℝ :=
  if v ∈ cell a.1 then 1 / (cell a.1).card else 0

omit [Fintype ι] in
lemma slotP_sum (f : V → ℝ) (a : ι × Fin s) :
    ∑ v, slotP cell a v * f v = (∑ v ∈ cell a.1, f v) / (cell a.1).card := by
  simp only [slotP, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, one_div, inv_mul_eq_div]

omit [Fintype ι] in
lemma slotP_prob (hc : ∀ i, 0 < (cell i).card) : IsProb (slotP (s := s) cell) where
  nonneg := fun _ _ => by unfold slotP; split_ifs <;> positivity
  total := fun a => by
    have := slotP_sum (cell := cell) (fun _ => 1) a
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    rw [this, div_self]
    exact_mod_cast (hc a.1).ne'

/-- Distinct vertices all occur in slots with a probability at most `(s / b) ^ ℓ`. -/
lemma joint_slots (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j) {b : ℕ} (hb : 0 < b)
    (hbc : ∀ i, b ≤ (cell i).card) (T : Finset V) :
    Ex (slotP (s := s) cell) (fun X => if ∀ v ∈ T, ∃ a : ι × Fin s, v ∈ cell a.1 ∧ X a = v
      then (1 : ℝ) else 0) ≤ (s / b) ^ T.card := by
  have hp := slotP_prob (s := s) fun i => hb.trans_le (hbc i)
  by_cases hT : ∀ v ∈ T, ∃ i, v ∈ cell i
  swap
  · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ (s / b) ^ T.card)
    have : ∀ X : ι × Fin s → V, (if ∀ v ∈ T, ∃ a : ι × Fin s, v ∈ cell a.1 ∧ X a = v
      then (1 : ℝ) else 0) = 0 := fun X => ite_eq_right fun h => hT fun v hv => by
        obtain ⟨a, ha, -⟩ := h v hv
        exact ⟨a.1, ha⟩
    simp only [this]
    exact Ex_const hp 0
  choose p hp' using hT
  let Ev : (T → Fin s) → Set (ι × Fin s → V) := fun j => {X | ∀ v : T, X (p v v.2, j v) = v}
  have one : ∀ j : T → Fin s, Pr (slotP (s := s) cell) (Ev j) ≤ (1 / b) ^ T.card := by
    intro j
    by_cases inj : Function.Injective fun v : T => (p v v.2, j v)
    · have e : Ev j ⊆ {X | ∀ a ∈ univ.image (fun v : T => (p v v.2, j v)),
          X a ∈ univ.filter fun v => ∃ h : v ∈ T, (p v h, j ⟨v, h⟩) = a} := by
        intro X hX a ha
        obtain ⟨v, -, rfl⟩ := mem_image.1 ha
        rw [hX v]
        simp
      refine (Pr_mono hp e).trans ?_
      rw [Pr_box hp, prod_image fun a _ b _ h => inj h]
      have t : ∀ v : T, ∑ u ∈ univ.filter (fun u => ∃ h : u ∈ T, (p u h, j ⟨u, h⟩) = (p v v.2, j v)),
          slotP cell (p v v.2, j v) u ≤ 1 / b := by
        intro v
        have : univ.filter (fun u => ∃ h : u ∈ T, (p u h, j ⟨u, h⟩) = (p v v.2, j v)) = {(v : V)} := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨h, e⟩
            exact congrArg Subtype.val (inj (a₁ := ⟨u, h⟩) (a₂ := v) e)
          · rintro rfl
            exact ⟨v.2, rfl⟩
        rw [this, sum_singleton, slotP, ite_eq_left (hp' v v.2)]
        have h1 : (0 : ℝ) < b := by exact_mod_cast hb
        have h2 : (b : ℝ) ≤ (cell (p v v.2)).card := by exact_mod_cast hbc _
        exact one_div_le_one_div_of_le h1 h2
      refine (prod_le_prod₀ (fun v _ => sum_nonneg fun u _ => hp.nonneg _ _) fun v _ => t v).trans ?_
      simp
    · have : Ev j = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro X hX
        refine inj fun u v e => Subtype.ext ?_
        rw [← hX u, ← hX v]
        exact congrArg X e
      rw [this]
      refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ (1 / b) ^ T.card)
      simp only [Pr, Set.mem_empty_iff_false, ite_false]
      exact Ex_const hp 0
  have union := Pr_le_sum hp univ
    {X | ∀ v ∈ T, ∃ a : ι × Fin s, v ∈ cell a.1 ∧ X a = v} Ev fun X hX => by
      have : ∀ v : T, ∃ k : Fin s, X (p v v.2, k) = v := fun v => by
        obtain ⟨a, ha, e⟩ := hX v v.2
        refine ⟨a.2, ?_⟩
        rw [hdis _ _ _ (hp' v v.2) ha]
        exact e
      choose j hj using this
      exact ⟨j, mem_univ _, hj⟩
  refine le_trans (le_of_eq ?_) (union.trans ((sum_le_sum fun j _ => one j).trans_eq ?_))
  · unfold Pr
    congr 1
    funext X
    by_cases h : ∀ v ∈ T, ∃ a : ι × Fin s, v ∈ cell a.1 ∧ X a = v
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  · rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, mul_one_div]

lemma cheb_num {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) {D m : ℝ} (hD : 2 * (2 + ε) / (β * ε ^ 2) ≤ D)
    (hm : m ≤ 2 * D / (2 + ε)) : m < D ∧ m ≤ β * (D - m) ^ 2 := by
  have h0 : 0 < 2 + ε := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h1 : D * ε / (2 + ε) ≤ D - m := by
    have : D * ε / (2 + ε) + 2 * D / (2 + ε) = D := by field_simp; ring
    linarith
  have h2 : 0 < D * ε / (2 + ε) := by positivity
  refine ⟨by linarith, hm.trans ?_⟩
  have h3 := pow_le_pow_left₀ h2.le h1 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hβ.le)
  rw [div_le_iff₀ (by positivity)] at hD
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ h0 (by positivity)]
  have := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ D * (2 + ε))
  nlinarith

/-- The number of slots in other parts whose vertex is a neighbor of `u`. -/
def nbSlots (G : SimpleGraph V) (i : ι) (u : V) (X : ι × Fin s → V) : ℝ :=
  ∑ c ∈ univ.filter (fun c : ι × Fin s => c.1 ≠ i), if G.Adj u (X c) then 1 else 0

/-- Few vertices have many neighbors among the slots. -/
lemma heavy_chance (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j) {b : ℕ} (hb : 0 < b)
    (hbc : ∀ i, b ≤ (cell i).card) {d : ℕ} {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hd : (2 + ε) * d ≤ b) {D : ℕ} (hsD : s = 2 * D) (hD : 2 * (2 + ε) / (β * ε ^ 2) ≤ D) (i : ι)
    {u : V} (hu : (univ.filter fun v => G.Adj u v ∧ ∃ j, v ∈ cell j).card ≤ d) :
    Ex (slotP (s := s) cell) (fun X => if (D : ℝ) < nbSlots G i u X then (1 : ℝ) else 0) ≤ β := by
  have hp := slotP_prob (s := s) fun i => hb.trans_le (hbc i)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set S := univ.filter (fun c : ι × Fin s => c.1 ≠ i) with hS
  let q : ι × Fin s → ℝ := fun c => ((cell c.1).filter (G.Adj u)).card / (cell c.1).card
  have hq : ∀ c, ∑ v, slotP cell c v * (if G.Adj u v then (1 : ℝ) else 0) = q c := by
    intro c
    rw [slotP_sum (fun v => if G.Adj u v then (1 : ℝ) else 0) c, sum_boole]
  have hq0 : ∀ c, 0 ≤ q c := fun c => by positivity
  set m := ∑ c ∈ S, q c with hm
  have bm : m ≤ 2 * D / (2 + ε) := by
    have h1 : m ≤ ∑ c : ι × Fin s, (((cell c.1).filter (G.Adj u)).card : ℝ) / b := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hq0 c).trans ?_
      refine sum_le_sum fun c _ => ?_
      have : (b : ℝ) ≤ (cell c.1).card := by exact_mod_cast hbc _
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb' this
    have h2 : ∑ j, ((cell j).filter (G.Adj u)).card ≤ d := by
      rw [← card_biUnion fun j _ k _ hne => disjoint_left.2 fun v hv hv' =>
        hne (hdis j k v (mem_filter.1 hv).1 (mem_filter.1 hv').1)]
      refine (card_le_card fun v hv => ?_).trans hu
      obtain ⟨j, -, hv⟩ := mem_biUnion.1 hv
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2, j, (mem_filter.1 hv).1⟩
    have h3 : ∑ c : ι × Fin s, (((cell c.1).filter (G.Adj u)).card : ℝ) / b =
        s * ((∑ j, ((cell j).filter (G.Adj u)).card : ℕ) : ℝ) / b := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [h3] at h1
    refine h1.trans ?_
    have h4 : ((∑ j, ((cell j).filter (G.Adj u)).card : ℕ) : ℝ) ≤ d := by exact_mod_cast h2
    have h5 : (s : ℝ) = 2 * D := by rw [hsD]; push_cast; ring
    rw [h5, div_le_div_iff₀ hb' (by linarith)]
    have h6 : ((∑ j, ((cell j).filter (G.Adj u)).card : ℕ) : ℝ) * (2 + ε) ≤ b := by nlinarith
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * D)
    linarith
  obtain ⟨m1, m2⟩ := cheb_num hε hβ hD bm
  have pos : 0 < (D - m) ^ 2 := by have := sub_pos.2 m1; positivity
  have var : Ex (slotP (s := s) cell)
      (fun X => (∑ c ∈ S, ((if G.Adj u (X c) then (1 : ℝ) else 0) - q c)) ^ 2) ≤ m := by
    rw [Ex_sq_sum hp S fun c v => (if G.Adj u v then (1 : ℝ) else 0) - q c]
    · refine sum_le_sum fun c _ => ?_
      have e : ∀ v, slotP cell c v * ((if G.Adj u v then (1 : ℝ) else 0) - q c) ^ 2 =
          (1 - 2 * q c) * (slotP cell c v * (if G.Adj u v then (1 : ℝ) else 0)) +
            q c ^ 2 * slotP cell c v := fun v => by split_ifs <;> ring
      rw [sum_congr rfl fun v _ => e v, sum_add_distrib, ← mul_sum, ← mul_sum, hq, hp.total]
      nlinarith [sq_nonneg (q c)]
    · intro c _
      simp only [mul_sub, sum_sub_distrib, hq, ← sum_mul, hp.total]
      ring
  have pt : ∀ X : ι × Fin s → V, (if (D : ℝ) < nbSlots G i u X then (1 : ℝ) else 0) ≤
      1 / (D - m) ^ 2 * (∑ c ∈ S, ((if G.Adj u (X c) then (1 : ℝ) else 0) - q c)) ^ 2 := by
    intro X
    have e : ∑ c ∈ S, ((if G.Adj u (X c) then (1 : ℝ) else 0) - q c) = nbSlots G i u X - m := by
      rw [sum_sub_distrib]; rfl
    rw [e]
    split_ifs with h
    · rw [one_div, inv_mul_eq_div, one_le_div pos]
      have := sub_pos.2 m1
      exact pow_le_pow_left₀ this.le (by linarith) 2
    · positivity
  refine (Ex_mono hp pt).trans ?_
  rw [Ex_const_mul, one_div, inv_mul_eq_div, div_le_iff₀ pos]
  exact var.trans m2

/-- **The weight kept in the sample.** -/
theorem sample_value (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j) {b : ℕ} (hb : 0 < b)
    (hbc : ∀ i, b ≤ (cell i).card) {d : ℕ} {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hd : (2 + ε) * d ≤ b) {D : ℕ} (hsD : s = 2 * D) (hD : 2 * (2 + ε) / (β * ε ^ 2) ≤ D)
    (deg : ∀ i, ∀ u ∈ cell i, (univ.filter fun v => G.Adj u v ∧ ∃ j, v ∈ cell j).card ≤ d)
    (hw : ∀ v, 0 ≤ w v) :
    (1 - β) * (s * ∑ i, (∑ v ∈ cell i, w v) / (cell i).card) ≤
      Ex (slotP (s := s) cell) fun X =>
        ∑ a, delW (slotW cell w X) (Heavy (slotG G cell X) D) a := by
  have hp := slotP_prob (s := s) fun i => hb.trans_le (hbc i)
  rw [Ex_sum]
  have e1 : (1 - β) * (s * ∑ i, (∑ v ∈ cell i, w v) / (cell i).card) =
      ∑ a : ι × Fin s, (1 - β) * ((∑ v ∈ cell a.1, w v) / (cell a.1).card) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e1]
  refine sum_le_sum fun a _ => ?_
  let w₀ : V → ℝ := fun u => if u ∈ cell a.1 then w u else 0
  have w0 : ∀ u, 0 ≤ w₀ u := fun u => by simp only [w₀]; split_ifs; exacts [hw u, le_rfl]
  have mean : ∑ u, slotP cell a u * w₀ u = (∑ v ∈ cell a.1, w v) / (cell a.1).card := by
    rw [slotP_sum]
    congr 1
    exact sum_congr rfl fun v hv => ite_eq_left hv
  have pt : ∀ X : ι × Fin s → V, w₀ (X a) - ∑ u, w₀ u * ((if X a = u then (1 : ℝ) else 0) *
      (if (D : ℝ) < nbSlots G a.1 u X then (1 : ℝ) else 0)) ≤
      delW (slotW cell w X) (Heavy (slotG G cell X) D) a := by
    intro X
    have e : ∑ u, w₀ u * ((if X a = u then (1 : ℝ) else 0) *
        (if (D : ℝ) < nbSlots G a.1 u X then (1 : ℝ) else 0)) =
        w₀ (X a) * if (D : ℝ) < nbSlots G a.1 (X a) X then (1 : ℝ) else 0 := by
      rw [sum_eq_single (X a)]
      · simp
      · intro u _ hu
        simp [Ne.symm hu]
      · simp
    rw [e]
    unfold delW
    split_ifs with h1 h2 h2
    · simp
    · have h3 := slotW_nonneg (cell := cell) (X := X) hw a
      linarith
    · exfalso
      refine h1 (lt_of_lt_of_le (Nat.cast_lt.2 h2) ?_)
      unfold nbSlots
      rw [sum_boole, filter_filter]
      refine Nat.cast_le.2 (card_le_card fun c hc => ?_)
      have hc := (mem_filter.1 hc).2
      exact mem_filter.2 ⟨mem_univ _, hc.1.symm, hc.2.2.2⟩
    · have e : slotW cell w X a = w₀ (X a) := rfl
      rw [e]; linarith
  refine le_trans ?_ (Ex_mono hp pt)
  rw [Ex_sub, Ex_coord hp a w₀, mean, Ex_sum]
  have bad : ∑ u, Ex (slotP (s := s) cell) (fun X => w₀ u * ((if X a = u then (1 : ℝ) else 0) *
      (if (D : ℝ) < nbSlots G a.1 u X then (1 : ℝ) else 0))) ≤
      β * ((∑ v ∈ cell a.1, w v) / (cell a.1).card) := by
    rw [← mean, mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases hu : u ∈ cell a.1
    · rw [Ex_const_mul, Ex_mul_of_disjoint hp (S := {a})
        (T := univ.filter fun c : ι × Fin s => c.1 ≠ a.1)
        (f := fun X => if X a = u then (1 : ℝ) else 0)
        (g := fun X => if (D : ℝ) < nbSlots G a.1 u X then (1 : ℝ) else 0),
        Ex_coord hp a fun v => if v = u then (1 : ℝ) else 0]
      · have h1 := heavy_chance (G := G) hdis hb hbc hε hβ hd hsD hD a.1 (deg a.1 u hu)
        have h2 : ∑ v, slotP cell a v * (if v = u then (1 : ℝ) else 0) = slotP cell a u := by simp
        rw [h2]
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (w0 u) (hp.nonneg a u))
        linarith
      · exact fun ω ω' h => by simp only [h a (mem_singleton_self a)]
      · intro ω ω' h
        have : nbSlots G a.1 u ω = nbSlots G a.1 u ω' :=
          sum_congr rfl fun c hc => by rw [h c hc]
        simp only [this]
      · rw [disjoint_singleton_left]; simp
    · have : w₀ u = 0 := ite_eq_right hu
      simp only [this, zero_mul, mul_zero]
      exact (Ex_const hp 0).le
  linarith

end
end StrongColorability
