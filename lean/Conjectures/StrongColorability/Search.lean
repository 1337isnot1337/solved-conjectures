import Conjectures.StrongColorability.Local

/-!
# Layered stars around a partial independent transversal

The vertices are `ι × Fin s`, and the first coordinate is the part. A state chooses at most one vertex
in every part and puts some other vertices, the centers, on levels `1, …, h`. The leaves of a center are
its chosen neighbors. Three moves raise a lexicographic potential: a new center, a center without leaves
that enters the transversal, and the removal of a center whose part is not represented by an earlier
leaf. At an index without a move, every suitable active vertex has a neighbor among the centers and
leaves.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {s : ℕ}

/-- The graph on the parts: two parts are adjacent when an edge joins them. -/
def pg (G : SimpleGraph (ι × Fin s)) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ a b, G.Adj (i, a) (j, b)
  symm.symm := fun _ _ ⟨h, a, b, e⟩ => ⟨h.symm, b, a, e.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

lemma pg_congr {G G' : SimpleGraph (ι × Fin s)} {j : ι}
    (h : ∀ a, G.Adj (j, a) = G'.Adj (j, a)) : (pg G).Adj j = (pg G').Adj j := by
  funext k
  simp only [pg, h]

/-- No edge joins two vertices of the same part. -/
def Parted (G : SimpleGraph (ι × Fin s)) : Prop := ∀ a b, G.Adj a b → a.1 ≠ b.1

lemma Parted.pg_adj {G : SimpleGraph (ι × Fin s)} (hG : Parted G) {a b : ι × Fin s}
    (h : G.Adj a b) : (pg G).Adj a.1 b.1 := ⟨hG a b h, a.2, b.2, h⟩

/-- The chosen vertex of a part, and the levels of its vertices. Level zero means no center. -/
abbrev St (s : ℕ) : Type := Option (Fin s) × (Fin s → ℕ)

section State
variable (G : SimpleGraph (ι × Fin s)) (act : ι × Fin s → Prop) (h : ℕ) (S : ι → St s)

/-- The vertex is chosen. -/
def Ch (a : ι × Fin s) : Prop := (S a.1).1 = some a.2

/-- The level of a vertex. -/
def lev (a : ι × Fin s) : ℕ := (S a.1).2 a.2

/-- The vertex is a leaf at level `l`. -/
def Lf (l : ℕ) (y : ι × Fin s) : Prop := Ch S y ∧ ∃ z, G.Adj y z ∧ lev S z = l

/-- The chosen vertex in the part of `x`, if any, is a leaf at a level in `[1, l)`. -/
def Sup (l : ℕ) (i : ι) : Prop :=
  ∀ b, Ch S (i, b) → ∃ z, G.Adj (i, b) z ∧ 0 < lev S z ∧ lev S z < l

/-- The constraints on a state. -/
def okS (i : ι) : Prop := ∀ a : Fin s,
  (Ch S (i, a) → act (i, a) ∧ lev S (i, a) = 0 ∧ (∀ b, G.Adj (i, a) b → ¬ Ch S b) ∧
    ∀ z z', G.Adj (i, a) z → G.Adj (i, a) z' → 0 < lev S z → 0 < lev S z' → z = z') ∧
  (0 < lev S (i, a) → act (i, a) ∧ lev S (i, a) ≤ h ∧ ∀ b, G.Adj (i, a) b → lev S b = 0)

/-- The number of supported centers of a level in a part. -/
def nX (l : ℕ) (i : ι) : ℕ := (univ.filter fun a => lev S (i, a) = l ∧ Sup G S l i).card

/-- The number of leaves of a level in a part. -/
def nY (l : ℕ) (i : ι) : ℕ := (univ.filter fun a => Lf G S l (i, a)).card

/-- The number of centers in a part. -/
def nZ (i : ι) : ℕ := (univ.filter fun a => 0 < lev S (i, a)).card

/-- The number of chosen vertices in a part. -/
def nT (i : ι) : ℕ := if (S i).1 = none then 0 else 1

/-- The coordinates of the lexicographic potential. -/
def co (i : ι) (k : ℕ) : ℤ :=
  if k = 0 then nT S i else if k = 2 * h + 1 then - nZ S i
    else if k % 2 = 1 then nX G S ((k + 1) / 2) i else - nY G S (k / 2) i

/-- The potential with positional weights. -/
def potS (M : ℕ) (i : ι) : ℤ :=
  ∑ k ∈ range (2 * h + 1 + 1), ((M : ℤ) + 1) ^ (2 * h + 1 - k) * co G h S i k

end State

/-! ### The lexicographic order -/

lemma lex_pos {M : ℤ} (c : ℕ → ℤ) (k₀ : ℕ) (zero : ∀ k < k₀, c k = 0) (one : 1 ≤ c k₀)
    (bd : ∀ k, |c k| ≤ M) (n : ℕ) (hn : k₀ ≤ n) :
    1 ≤ ∑ k ∈ range (n + 1), (M + 1) ^ (n - k) * c k := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (bd 0)
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sum_eq_zero fun k hk => by rw [zero k (mem_range.1 hk), mul_zero]]
    simpa using one
  | succ n hn ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have e : ∑ k ∈ range (n + 1), (M + 1) ^ (n + 1 - k) * c k =
        (M + 1) * ∑ k ∈ range (n + 1), (M + 1) ^ (n - k) * c k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hk)), pow_succ]
      ring
    have := (abs_le.1 (bd (n + 1))).1
    rw [e]
    nlinarith

variable {G G' : SimpleGraph (ι × Fin s)} {act act' : ι × Fin s → Prop} {h M : ℕ} {S S' : ι → St s}

lemma co_abs_le (hs : 0 < s) (i : ι) (k : ℕ) : |co G h S i k| ≤ s := by
  have hT : nT S i ≤ s := by unfold nT; split_ifs <;> omega
  unfold co
  split_ifs <;> simp only [abs_neg, Nat.abs_cast, Nat.cast_le]
  · exact hT
  · exact (card_le_univ _).trans (by simp)
  · exact (card_le_univ _).trans (by simp)
  · exact (card_le_univ _).trans (by simp)

/-! ### Locality of the constraints and of the potential -/

lemma ch_congr {a : ι × Fin s} (e : S a.1 = S' a.1) : Ch S a ↔ Ch S' a := by simp only [Ch, e]
lemma lev_congr {a : ι × Fin s} (e : S a.1 = S' a.1) : lev S a = lev S' a := by simp only [lev, e]

/-- The data read at a part. -/
structure Near (G : SimpleGraph (ι × Fin s)) (S S' : ι → St s) (i : ι) : Prop where
  self : S i = S' i
  nbr : ∀ a b, G.Adj (i, a) b → S b.1 = S' b.1

lemma Near.lf {i : ι} (n : Near G S S' i) (l : ℕ) (a : Fin s) :
    Lf G S l (i, a) ↔ Lf G S' l (i, a) :=
  and_congr (ch_congr n.self) (exists_congr fun z => and_congr_right fun hz => by
    rw [lev_congr (n.nbr a z hz)])

lemma Near.sup {i : ι} (n : Near G S S' i) (l : ℕ) : Sup G S l i ↔ Sup G S' l i :=
  forall_congr' fun b => imp_congr (ch_congr n.self) (exists_congr fun z =>
    and_congr_right fun hz => by rw [lev_congr (n.nbr b z hz)])

lemma Near.co {i : ι} (n : Near G S S' i) (k : ℕ) : co G h S i k = co G h S' i k := by
  have e : ∀ a : Fin s, lev S (i, a) = lev S' (i, a) := fun a => lev_congr n.self
  have hT : nT S i = nT S' i := by simp only [nT, n.self]
  simp only [StrongColorability.co, nZ, nX, nY, hT, e, n.lf, n.sup]

lemma Near.ok {i : ι} (n : Near G S S' i) : okS G act h S i ↔ okS G act h S' i := by
  have c : ∀ a : Fin s, Ch S (i, a) ↔ Ch S' (i, a) := fun a => ch_congr n.self
  have e : ∀ a : Fin s, lev S (i, a) = lev S' (i, a) := fun a => lev_congr n.self
  have c1 : ∀ a b, G.Adj (i, a) b → (Ch S b ↔ Ch S' b) := fun a b hb => ch_congr (n.nbr a b hb)
  have e1 : ∀ a b, G.Adj (i, a) b → lev S b = lev S' b := fun a b hb => lev_congr (n.nbr a b hb)
  refine forall_congr' fun a => ?_
  rw [c, e]
  refine and_congr (imp_congr Iff.rfl (and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall₂_congr fun b hb => by rw [c1 a b hb]) ?_)) (imp_congr Iff.rfl
    (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun b hb => by rw [e1 a b hb]))
  refine forall₂_congr fun z z' => forall₂_congr fun hz hz' => ?_
  rw [e1 a z hz, e1 a z' hz']

lemma near_of_ball (hG : Parted G) {i : ι} (e : ∀ j ∈ ball (pg G) 1 i, S j = S' j) :
    Near G S S' i :=
  ⟨e i self_mem_ball, fun _ _ hb => e _ (adj_mem_ball (hG.pg_adj hb) le_rfl)⟩

/-- The search for layered stars. -/
def starOpt {C : Type} (G : SimpleGraph (ι × Fin s)) (act : ι × Fin s → Prop) (h M : ℕ)
    (col : ι → C) : Opt ι (St s) C where
  P := pg G
  anc i := ∃ a, act (i, a)
  ok i S := okS G act h S i
  pot i S := potS G h S M i
  col := col

lemma starOpt_reads {C : Type} (hG : Parted G) (col : ι → C) :
    (starOpt G act h M col).Reads := fun i S S' e => by
  have n := near_of_ball hG e
  refine ⟨n.ok, ?_⟩
  simp only [starOpt, potS, n.co]

lemma starOpt_same [Fintype ι] {C : Type} {col col' : ι → C} {j : ι}
    (hA : ∀ a, G.Adj (j, a) = G'.Adj (j, a)) (ha : ∀ a, act (j, a) = act' (j, a))
    (hc : col j = col' j) : (starOpt G act h M col).Same (starOpt G' act' h M col') j := by
  refine ⟨pg_congr hA, ?_, ?_, ?_, hc⟩
  · simp only [starOpt, ha]
  · funext S
    simp only [starOpt, okS, hA, ha]
  · funext S
    have e1 : ∀ l, nX G S l j = nX G' S l j := fun l => by
      unfold nX
      congr 1
      exact filter_congr fun a _ => by simp only [Sup, hA]
    have e2 : ∀ l, nY G S l j = nY G' S l j := fun l => by
      unfold nY
      congr 1
      exact filter_congr fun a _ => by simp only [Lf, hA]
    simp only [starOpt, potS, co, e1, e2]

/-! ### Moves -/

section Moves
variable [Fintype ι] {C : Type} {col : ι → C} {v : ι}

/-- A change near `v` that keeps the constraints and first raises coordinate `k₀` is a move. -/
lemma enabled_of (hG : Parted G) (hs : 0 < s) (ha : ∃ a, act (v, a))
    (hM : ∀ i, 2 * s * (ballF (pg G) 3 i).card ≤ M)
    (off : ∀ j, j ∉ ball (pg G) 2 v → S' j = S j) (ok : ∀ i, okS G act h S' i)
    (k₀ : ℕ) (hk : k₀ ≤ 2 * h + 1) (low : ∀ k < k₀, ∀ i, co G h S' i k = co G h S i k)
    (up : ∀ i, co G h S i k₀ ≤ co G h S' i k₀) {i₀ : ι}
    (hi₀ : co G h S i₀ k₀ < co G h S' i₀ k₀) :
    v ∈ (starOpt G act h M col).enabled S := by
  have e : (starOpt G act h M col).patch v S' S = S' := by
    funext j
    unfold Opt.patch
    split_ifs with hj
    · rfl
    · exact (off j hj).symm
  refine mem_filter.2 ⟨mem_univ _, S', ha, fun i _ => ?_, ?_⟩
  · rw [e]; exact ok i
  rw [e]
  have hi₀' : i₀ ∈ ballF (pg G) 3 v := by
    by_contra hc
    have hc' : i₀ ∉ ball (pg G) 3 v := fun h' => hc (mem_ballF.2 h')
    refine hi₀.ne (Near.co (near_of_ball hG fun j hj => (off j fun h2 => hc' ?_).symm) k₀)
    exact ball_trans h2 (ball_symm hj)
  let c : ℕ → ℤ := fun k => ∑ i ∈ ballF (pg G) 3 v, (co G h S' i k - co G h S i k)
  have hc := lex_pos (M := M) c k₀ (fun k hk' => sum_eq_zero fun i _ => by rw [low k hk' i, sub_self])
    (by
      have : 0 < c k₀ := sum_pos' (fun i _ => sub_nonneg.2 (up i)) ⟨i₀, hi₀', sub_pos.2 hi₀⟩
      omega)
    (fun k => by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * s : ℤ) fun i _ => ?_).trans ?_)
      · have h1 := co_abs_le (G := G) (h := h) (S := S) hs i k
        have h2 := co_abs_le (G := G) (h := h) (S := S') hs i k
        have := abs_sub (co G h S' i k) (co G h S i k)
        linarith
      · rw [nsmul_eq_mul]
        have := hM v
        have h3 : ((2 * s * (ballF (pg G) 3 v).card : ℕ) : ℤ) ≤ M := by exact_mod_cast this
        push_cast at h3
        linarith) (2 * h + 1) hk
  have e2 : ∑ k ∈ range (2 * h + 1 + 1), ((M : ℤ) + 1) ^ (2 * h + 1 - k) * c k =
      ∑ i ∈ ballF (pg G) 3 v, potS G h S' M i - ∑ i ∈ ballF (pg G) 3 v, potS G h S M i := by
    simp only [c, potS, mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e2] at hc
  show ∑ i ∈ ballF (pg G) 3 v, potS G h S M i < ∑ i ∈ ballF (pg G) 3 v, potS G h S' M i
  omega

omit [Fintype ι] in
lemma co_cases {k : ℕ} {k₀ : ℕ} (hk : k < k₀) (hk₀ : k₀ ≤ 2 * h + 1) {i : ι} (hT : nT S' i = nT S i)
    (hX : ∀ l, 0 < l → 2 * l - 1 < k₀ → nX G S' l i = nX G S l i)
    (hY : ∀ l, 0 < l → 2 * l < k₀ → nY G S' l i = nY G S l i) :
    co G h S' i k = co G h S i k := by
  unfold co
  split_ifs with h1 h2 h3
  · rw [hT]
  · omega
  · rw [hX _ (by omega) (by omega)]
  · rw [hY _ (by omega) (by omega)]

omit [Fintype ι] in
lemma co_X {l : ℕ} (hl : 0 < l) (hl' : l ≤ h) (i : ι) : co G h S i (2 * l - 1) = nX G S l i := by
  unfold co
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2
  omega

omit [Fintype ι] in
lemma co_Y {l : ℕ} (hl : 0 < l) (i : ι) : co G h S i (2 * l) = - nY G S l i := by
  unfold co
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 3
  omega

omit [Fintype ι] in
lemma co_Z (i : ι) : co G h S i (2 * h + 1) = - nZ S i := by
  unfold co
  rw [ite_eq_right (by omega), ite_eq_left rfl]

/-- A new center. -/
lemma enabled_new (hG : Parted G) (hM : ∀ i, 2 * s * (ballF (pg G) 3 i).card ≤ M)
    (ok : ∀ i, okS G act h S i) {x : ι × Fin s} {l : ℕ} (hx : act x) (hl : 0 < l) (hl' : l ≤ h)
    (h1 : lev S x = 0 ∨ l < lev S x) (h2 : Sup G S l x.1)
    (h3 : ∀ b, G.Adj x b → ¬ (0 < lev S b ∧ lev S b ≤ l))
    (h4 : ∀ y, G.Adj x y → Ch S y → ∀ z, G.Adj y z → ¬ (0 < lev S z ∧ lev S z ≤ l)) :
    x.1 ∈ (starOpt G act h M col).enabled S := by
  have hs : 0 < s := x.2.pos
  have nx : ¬ Ch S x := fun hc => by
    obtain ⟨z, e, a, b⟩ := h2 x.2 hc
    exact h3 z e ⟨a, b.le⟩
  let del : ι × Fin s → Prop := fun a =>
    l < lev S a ∧ (G.Adj x a ∨ ∃ y, G.Adj x y ∧ Ch S y ∧ G.Adj y a)
  let S' : ι → St s := fun i => ((S i).1, fun a =>
    if (i, a) = x then l else if del (i, a) then 0 else lev S (i, a))
  have ch : ∀ a, Ch S' a ↔ Ch S a := fun a => Iff.rfl
  have lx : lev S' x = l := ite_eq_left rfl
  have ld : ∀ a, a ≠ x → del a → lev S' a = 0 := fun a h h' => by
    show (if a = x then l else if del a then 0 else lev S a) = 0
    rw [ite_eq_right h, ite_eq_left h']
  have lk : ∀ a, a ≠ x → ¬ del a → lev S' a = lev S a := fun a h h' => by
    show (if a = x then l else if del a then 0 else lev S a) = _
    rw [ite_eq_right h, ite_eq_right h']
  have lle : ∀ a, a ≠ x → 0 < lev S' a → ¬ del a ∧ lev S' a = lev S a := fun a h h' => by
    by_cases hd : del a
    · rw [ld a h hd] at h'; exact absurd h' (lt_irrefl _)
    · exact ⟨hd, lk a h hd⟩
  have small : ∀ a m, 0 < m → m < l → (lev S' a = m ↔ lev S a = m) := by
    intro a m hm hml
    by_cases ha : a = x
    · rw [ha, lx]; omega
    · by_cases hd : del a
      · rw [ld a ha hd]
        have := hd.1
        omega
      · rw [lk a ha hd]
  have sup : ∀ m ≤ l, ∀ i, Sup G S' m i ↔ Sup G S m i := by
    intro m hm i
    refine forall_congr' fun b => imp_congr (ch _) (exists_congr fun z => and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨p, q⟩
      rw [(small z _ p (by omega)).1 rfl]; exact ⟨p, q⟩
    · rintro ⟨p, q⟩
      rw [(small z _ p (by omega)).2 rfl]; exact ⟨p, q⟩
  refine enabled_of hG hs ⟨x.2, hx⟩ hM (S' := S') ?_ ?_ (2 * l - 1) (by omega) ?_ ?_ (i₀ := x.1) ?_
  · intro j hj
    refine Prod.ext rfl (funext fun a => ?_)
    show lev S' (j, a) = lev S (j, a)
    refine lk _ (fun e => hj (by rw [← e]; exact self_mem_ball)) fun hd => hj ?_
    rcases hd.2 with e | ⟨y, e, -, e'⟩
    · exact adj_mem_ball (hG.pg_adj e) (by norm_num)
    · exact ball_trans (r := 1) (t := 1) (adj_mem_ball (hG.pg_adj e) le_rfl)
        (adj_mem_ball (hG.pg_adj e') le_rfl)
  · intro i a
    refine ⟨fun hc => ?_, fun hp => ?_⟩
    · obtain ⟨o1, o2, o3, o4⟩ := (ok i a).1 hc
      have hax : (i, a) ≠ x := fun e => nx (e ▸ hc)
      refine ⟨o1, ?_, o3, ?_⟩
      · by_cases hd : del (i, a)
        · exact ld _ hax hd
        · rw [lk _ hax hd, o2]
      · have key : ∀ z, G.Adj (i, a) x → G.Adj (i, a) z → 0 < lev S' z → z = x := by
          intro z e e' p
          by_contra hz
          obtain ⟨hd, he⟩ := lle z hz p
          refine h4 (i, a) e.symm hc z e' ⟨he ▸ p, not_lt.1 fun hlt => hd ⟨hlt, .inr ⟨_, e.symm, hc, e'⟩⟩⟩
        intro z z' e e' p p'
        by_cases hz : z = x
        · rw [hz, key z' (hz ▸ e) e' p']
        by_cases hz' : z' = x
        · rw [hz', key z (hz' ▸ e') e p]
        exact o4 z z' e e' ((lle z hz p).2 ▸ p) ((lle z' hz' p').2 ▸ p')
    · by_cases hax : (i, a) = x
      · rw [hax, lx]
        refine ⟨hx, hl', fun b e => ?_⟩
        by_cases hd : l < lev S b
        · exact ld b e.ne' ⟨hd, .inl e⟩
        · have := h3 b e
          rw [lk b e.ne' fun hd' => hd hd'.1]
          omega
      · obtain ⟨hd, he⟩ := lle _ hax hp
        rw [he] at hp ⊢
        obtain ⟨o1, o2, o3⟩ := (ok i a).2 hp
        refine ⟨o1, o2, fun b e => ?_⟩
        by_cases hb : b = x
        · exfalso
          subst hb
          exact hd ⟨not_le.1 fun hle => h3 _ e.symm ⟨hp, hle⟩, .inl e.symm⟩
        · by_cases hd' : del b
          · exact ld b hb hd'
          · rw [lk b hb hd', o3 b e]
  · intro k hk i
    refine co_cases hk (by omega) rfl (fun m hm hm' => ?_) (fun m hm hm' => ?_)
    · unfold nX
      congr 1
      exact filter_congr fun a _ => by rw [small _ m hm (by omega), sup m (by omega)]
    · unfold nY
      congr 1
      refine filter_congr fun a _ => and_congr (ch _) (exists_congr fun z => and_congr_right fun _ => ?_)
      exact small z m hm (by omega)
  · have sub : ∀ i, (univ.filter fun a => lev S (i, a) = l ∧ Sup G S l i) ⊆
        univ.filter fun a => lev S' (i, a) = l ∧ Sup G S' l i := by
      intro i a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      refine ⟨?_, (sup l le_rfl i).2 ha.2⟩
      by_cases hax : (i, a) = x
      · rw [hax, lx]
      · rw [lk _ hax fun hd => by have := hd.1; omega, ha.1]
    intro i
    rw [co_X hl hl', co_X hl hl']
    exact_mod_cast card_le_card (sub i)
  · rw [co_X hl hl', co_X hl hl']
    have : nX G S l x.1 < nX G S' l x.1 := by
      refine card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at ha ⊢
        refine ⟨?_, (sup l le_rfl _).2 ha.2⟩
        by_cases hax : (x.1, a) = x
        · rw [hax, lx]
        · rw [lk _ hax fun hd => by have := hd.1; omega, ha.1]
      · have := hsub (mem_filter.2 ⟨mem_univ _, lx, (sup l le_rfl _).2 h2⟩)
        have := (mem_filter.1 this).2.1
        rw [show ((x.1, x.2) : ι × Fin s) = x from rfl] at this
        omega
    exact_mod_cast this

/-- A supported center without leaves enters the transversal. -/
lemma enabled_enter (hG : Parted G) (hM : ∀ i, 2 * s * (ballF (pg G) 3 i).card ≤ M)
    (ok : ∀ i, okS G act h S i) {x : ι × Fin s} (hx : 0 < lev S x) (h2 : Sup G S (lev S x) x.1)
    (h3 : ∀ b, G.Adj x b → ¬ Ch S b) : x.1 ∈ (starOpt G act h M col).enabled S := by
  have hs : 0 < s := x.2.pos
  obtain ⟨ax, lxh, cx⟩ := (ok x.1 x.2).2 hx
  have lxh : lev S x ≤ h := lxh
  have nx : ¬ Ch S x := fun hc => by rw [((ok x.1 x.2).1 hc).2.1] at hx; exact lt_irrefl _ hx
  let S' : ι → St s := fun i => (if i = x.1 then some x.2 else (S i).1, fun a =>
    if (i, a) = x then 0 else lev S (i, a))
  have chx : Ch S' x := ite_eq_left rfl
  have cho : ∀ a, a.1 ≠ x.1 → (Ch S' a ↔ Ch S a) := fun a ha => by
    show (if a.1 = x.1 then some x.2 else (S a.1).1) = some a.2 ↔ _
    rw [ite_eq_right ha]; rfl
  have chi : ∀ a, a.1 = x.1 → Ch S' a → a = x := fun a ha hc => by
    have : (if a.1 = x.1 then some x.2 else (S a.1).1) = some a.2 := hc
    rw [ite_eq_left ha] at this
    exact Prod.ext ha (Option.some.inj this).symm
  have lx : lev S' x = 0 := ite_eq_left rfl
  have lo : ∀ a, a ≠ x → lev S' a = lev S a := fun a ha => ite_eq_right ha
  have lle : ∀ a, 0 < lev S' a → lev S' a = lev S a := fun a h' => by
    by_cases ha : a = x
    · rw [ha, lx] at h'; exact absurd h' (lt_irrefl _)
    · exact lo a ha
  have off : ∀ j, j ∉ ball (pg G) 2 x.1 → S' j = S j := by
    intro j hj
    have hjx : j ≠ x.1 := fun e => hj (by rw [e]; exact self_mem_ball)
    refine Prod.ext (ite_eq_right hjx) (funext fun a => ?_)
    exact lo (j, a) fun e => hjx (congrArg Prod.fst e)
  have okk : ∀ i, okS G act h S' i := by
    intro i a
    refine ⟨fun hc => ?_, fun hp => ?_⟩
    · by_cases hi : i = x.1
      · rw [chi (i, a) hi hc]
        refine ⟨ax, lx, fun b e => ?_, fun z z' e _ p _ => ?_⟩
        · rw [cho b fun e' => hG _ _ e e'.symm]; exact h3 b e
        · rw [lle z p, cx z e] at p; exact absurd p (lt_irrefl _)
      · have hc' := (cho (i, a) hi).1 hc
        obtain ⟨o1, o2, o3, o4⟩ := (ok i a).1 hc'
        refine ⟨o1, ?_, fun b e hb => ?_, fun z z' e e' p p' => o4 z z' e e' (lle z p ▸ p) (lle z' p' ▸ p')⟩
        · rw [lo _ fun e => hi (congrArg Prod.fst e), o2]
        · by_cases hbx : b.1 = x.1
          · rw [chi b hbx hb] at e
            exact h3 _ e.symm hc'
          · exact o3 b e ((cho b hbx).1 hb)
    · have he := lle _ hp
      rw [he] at hp ⊢
      obtain ⟨o1, o2, o3⟩ := (ok i a).2 hp
      refine ⟨o1, o2, fun b e => ?_⟩
      by_cases hb : b = x
      · rw [hb, lx]
      · rw [lo b hb, o3 b e]
  have nT0 : ∀ i, i ≠ x.1 → nT S' i = nT S i := fun i hi => by
    simp only [nT, S', ite_eq_right hi]
  have nTx : nT S' x.1 = 1 := by simp [nT, S']
  by_cases hr : (S x.1).1 = none
  · refine enabled_of hG hs ⟨x.2, ax⟩ hM off okk 0 (by omega) (fun k hk => absurd hk (by omega))
      (fun i => ?_) (i₀ := x.1) ?_
    · simp only [co, ↓reduceIte]
      by_cases hi : i = x.1
      · rw [hi, nTx, nT, ite_eq_left hr]; norm_num
      · rw [nT0 i hi]
    · simp only [co, ↓reduceIte]
      rw [nTx, nT, ite_eq_left hr]; norm_num
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hr
  have hb : Ch S (x.1, b) := hb
  obtain ⟨z, ez, pz, qz⟩ := h2 b hb
  have uz : ∀ z', G.Adj (x.1, b) z' → 0 < lev S z' → z' = z := fun z' e p =>
    ((ok x.1 b).1 hb).2.2.2 z' z e ez p pz
  have only : ∀ a, Ch S (x.1, a) → a = b := fun a ha => Option.some.inj (ha.symm.trans hb)
  have zh : lev S z ≤ h := qz.le.trans lxh
  refine enabled_of hG hs ⟨x.2, ax⟩ hM off okk (2 * lev S z) (by omega) ?_ ?_ (i₀ := x.1) ?_
  · intro k hk i
    refine co_cases hk (by omega) ?_ (fun m hm hm' => ?_) (fun m hm hm' => ?_)
    · by_cases hi : i = x.1
      · rw [hi, nTx, nT, ite_eq_right hr]
      · exact nT0 i hi
    · unfold nX
      congr 1
      refine filter_congr fun a _ => ?_
      by_cases hi : i = x.1
      · constructor
        · rintro ⟨-, p⟩
          obtain ⟨z', e, p', -⟩ := p x.2 (hi ▸ chx)
          rw [hi] at e
          rw [lle z' p', cx z' e] at p'
          exact absurd p' (lt_irrefl _)
        · rintro ⟨-, p⟩
          obtain ⟨z', e, p', q'⟩ := p b (hi ▸ hb)
          rw [hi] at e
          rw [uz z' e p'] at q'
          omega
      · rw [lo _ fun e => hi (congrArg Prod.fst e)]
        refine and_congr_right fun _ => forall_congr' fun c => imp_congr (cho _ hi)
          (exists_congr fun z' => and_congr_right fun _ => ?_)
        by_cases hz : z' = x
        · rw [hz, lx]; omega
        · rw [lo z' hz]
    · unfold nY
      congr 1
      refine filter_congr fun a _ => ?_
      by_cases hi : i = x.1
      · constructor
        · rintro ⟨p, z', e, q⟩
          rw [chi _ hi p] at e
          rw [lle z' (by omega), cx z' e] at q
          omega
        · rintro ⟨p, z', e, q⟩
          rw [hi] at p e
          rw [only a p] at e
          rw [uz z' e (by omega)] at q
          omega
      · refine and_congr (cho _ hi) (exists_congr fun z' => and_congr_right fun _ => ?_)
        by_cases hz : z' = x
        · rw [hz, lx]; omega
        · rw [lo z' hz]
  · have sub : ∀ i, nY G S' (lev S z) i ≤ nY G S (lev S z) i := by
      intro i
      refine card_le_card fun a ha => ?_
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      obtain ⟨p, z', e, q⟩ := ha
      by_cases hi : i = x.1
      · rw [chi _ hi p] at e
        rw [lle z' (by omega), cx z' e] at q
        omega
      · exact ⟨(cho _ hi).1 p, z', e, by rw [← lle z' (by omega), q]⟩
    intro i
    rw [co_Y pz, co_Y pz]
    have := sub i
    omega
  · rw [co_Y pz, co_Y pz]
    have : nY G S' (lev S z) x.1 < nY G S (lev S z) x.1 := by
      have e0 : nY G S' (lev S z) x.1 = 0 := by
        unfold nY
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro a - ⟨p, z', e, q⟩
        rw [chi (x.1, a) rfl p] at e
        rw [lle z' (by omega), cx z' e] at q
        omega
      rw [e0]
      exact card_pos.2 ⟨b, mem_filter.2 ⟨mem_univ _, hb, z, ez, rfl⟩⟩
    omega

/-- A center whose part is represented, but not by an earlier leaf, can be removed. -/
lemma enabled_drop (hG : Parted G) (hM : ∀ i, 2 * s * (ballF (pg G) 3 i).card ≤ M)
    (ok : ∀ i, okS G act h S i) {x : ι × Fin s} (hx : 0 < lev S x)
    (h2 : ¬ Sup G S (lev S x) x.1) : x.1 ∈ (starOpt G act h M col).enabled S := by
  have hs : 0 < s := x.2.pos
  obtain ⟨ax, lxh, cx⟩ := (ok x.1 x.2).2 hx
  have lxh : lev S x ≤ h := lxh
  let S' : ι → St s := fun i => ((S i).1, fun a => if (i, a) = x then 0 else lev S (i, a))
  have ch : ∀ a, Ch S' a ↔ Ch S a := fun a => Iff.rfl
  have lx : lev S' x = 0 := ite_eq_left rfl
  have lo : ∀ a, a ≠ x → lev S' a = lev S a := fun a ha => ite_eq_right ha
  have lle : ∀ a, 0 < lev S' a → lev S' a = lev S a := fun a h' => by
    by_cases ha : a = x
    · rw [ha, lx] at h'; exact absurd h' (lt_irrefl _)
    · exact lo a ha
  have off : ∀ j, j ∉ ball (pg G) 2 x.1 → S' j = S j := by
    intro j hj
    refine Prod.ext rfl (funext fun a => ?_)
    exact lo (j, a) fun e => hj (by rw [← e]; exact self_mem_ball)
  have okk : ∀ i, okS G act h S' i := by
    intro i a
    refine ⟨fun hc => ?_, fun hp => ?_⟩
    · obtain ⟨o1, o2, o3, o4⟩ := (ok i a).1 hc
      refine ⟨o1, ?_, o3, fun z z' e e' p p' => o4 z z' e e' (lle z p ▸ p) (lle z' p' ▸ p')⟩
      by_cases hi : (i, a) = x
      · rw [hi, lx]
      · rw [lo _ hi, o2]
    · have he := lle _ hp
      rw [he] at hp ⊢
      obtain ⟨o1, o2, o3⟩ := (ok i a).2 hp
      refine ⟨o1, o2, fun b e => ?_⟩
      by_cases hb : b = x
      · rw [hb, lx]
      · rw [lo b hb, o3 b e]
  -- supported centers of a level are unchanged when the relevant leaves are
  have hXX : ∀ m, 0 < m → (∀ i, Sup G S' m i ↔ Sup G S m i) → ∀ i, nX G S' m i = nX G S m i := by
    intro m hm hsup i
    unfold nX
    congr 1
    refine filter_congr fun a _ => ?_
    rw [hsup]
    by_cases hi : (i, a) = x
    · rw [hi, lx]
      constructor
      · rintro ⟨p, -⟩; omega
      · rintro ⟨p, q⟩
        rw [← p, show i = x.1 from congrArg Prod.fst hi] at q
        exact absurd q h2
    · rw [lo _ hi]
  by_cases hl : ∃ y, G.Adj x y ∧ Ch S y
  · obtain ⟨y, ey, cy⟩ := hl
    have keep : ∀ z m, 0 < m → m < lev S x → (lev S' z = m ↔ lev S z = m) := fun z m hm hm' => by
      by_cases hz : z = x
      · rw [hz, lx]; omega
      · rw [lo z hz]
    refine enabled_of hG hs ⟨x.2, ax⟩ hM off okk (2 * lev S x) (by omega) ?_ ?_ (i₀ := y.1) ?_
    · intro k hk i
      refine co_cases hk (by omega) rfl (fun m hm hm' => hXX m hm (fun i => ?_) i) (fun m hm hm' => ?_)
      · refine forall_congr' fun b => imp_congr (ch _) (exists_congr fun z => and_congr_right fun _ => ?_)
        by_cases hz : z = x
        · rw [hz, lx]; omega
        · rw [lo z hz]
      · unfold nY
        congr 1
        exact filter_congr fun a _ => and_congr (ch _) (exists_congr fun z => and_congr_right fun _ =>
          keep z m hm (by omega))
    · have sub : ∀ i, nY G S' (lev S x) i ≤ nY G S (lev S x) i := by
        intro i
        refine card_le_card fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        obtain ⟨p, z', e, q⟩ := ha
        exact ⟨p, z', e, by rw [← lle z' (by omega), q]⟩
      intro i
      rw [co_Y hx, co_Y hx]
      have := sub i
      omega
    · rw [co_Y hx, co_Y hx]
      have : nY G S' (lev S x) y.1 < nY G S (lev S x) y.1 := by
        refine card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at ha ⊢
          obtain ⟨p, z', e, q⟩ := ha
          exact ⟨p, z', e, by rw [← lle z' (by omega), q]⟩
        · have := hsub (mem_filter.2 ⟨mem_univ _, cy, x, ey.symm, rfl⟩)
          obtain ⟨-, z', e, q⟩ := (mem_filter.1 this).2
          have hz : z' = x := ((ok y.1 y.2).1 cy).2.2.2 z' x e ey.symm
            (by rw [← lle z' (by omega)]; omega) hx
          rw [hz, lx] at q
          omega
      omega
  · push Not at hl
    have keep : ∀ y, Ch S y → ∀ z, G.Adj y z → lev S' z = lev S z := fun y cy z e =>
      lo z fun hz => hl y (hz ▸ e.symm) cy
    refine enabled_of hG hs ⟨x.2, ax⟩ hM off okk (2 * h + 1) le_rfl ?_ ?_ (i₀ := x.1) ?_
    · intro k hk i
      refine co_cases hk le_rfl rfl (fun m hm hm' => hXX m hm (fun i => ?_) i) (fun m hm hm' => ?_)
      · exact forall_congr' fun b => forall_congr' fun cb => exists_congr fun z =>
          and_congr_right fun e => by rw [keep _ cb z e]
      · unfold nY
        congr 1
        exact filter_congr fun a _ => and_congr_right fun ca => exists_congr fun z =>
          and_congr_right fun e => by rw [keep _ ca z e]
    · intro i
      rw [co_Z, co_Z]
      have : nZ S' i ≤ nZ S i := card_le_card fun a ha => by
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        rwa [← lle _ ha]
      omega
    · rw [co_Z, co_Z]
      have : nZ S' x.1 < nZ S x.1 := by
        refine card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at ha ⊢
          rwa [← lle _ ha]
        · have := hsub (mem_filter.2 ⟨mem_univ _, hx⟩)
          have := (mem_filter.1 this).2
          rw [show ((x.1, x.2) : ι × Fin s) = x from rfl, lx] at this
          exact absurd this (lt_irrefl _)
      omega

end Moves
end
end StrongColorability
