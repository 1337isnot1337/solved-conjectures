import Conjectures.BlowupThresholdAccumulationPoints.Defs
import Conjectures.BlowupThresholdInterval.Lower
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The lower bound: the graphs `G(L,h)`

The graph `LG m k h L` contains no copy of `H m k`. For fixed `h` and large `L` the ratio of its
minimum degree and its order is at least `((m-1)(2k-1)-1)/(m(2k-1)) - o(1)`. If `h` is large
compared with `|F|` and `L` is large compared with `m` and `k`, then no `H m k`-free graph above it
on the same vertices is a blowup of `F`.
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph Finset

open BlowupThresholdInterval (IsTemplate)

/-- The vertices of the lower-bound graph. The parts are numbered `0, …, m-1`.
* `z r j b` are the ends of `k-1` disjoint edges inside part `r`; for `r = 0` they are the vertices
  `x_j`, `x_j'` of the written proof;
* `p` lies in part `0`;
* `a i` and `b i` are the vertices of `A_0` and `B_0`, in the parts `0` and `1`;
* `s r y l` are the vertices of the large set of part `r`. The index `y` runs through the `2k-1`
  vertices of `P`, where `none` stands for `p` and `some (j, b)` for `z 0 j b`; so `s 1 y l` with
  `l < L` are the vertices of the set `B^y`. -/
inductive LV (m k h L : ℕ) : Type
  | z (r : Fin m) (j : Fin (k - 1)) (b : Bool)
  | p
  | a (i : Fin h)
  | b (i : Fin h)
  | s (r : Fin m) (y : Option (Fin (k - 1) × Bool)) (l : Fin L)
  deriving DecidableEq, Fintype

variable {m k h L : ℕ}

/-- The part of a vertex. -/
def part : LV m k h L → ℕ
  | .z r _ _ => r
  | .p => 0
  | .a _ => 0
  | .b _ => 1
  | .s r _ _ => r

/-- The edges inside the parts, each listed in at least one direction. -/
def LIn : LV m k h L → LV m k h L → Prop
  | .z r j b, .z r' j' b' => r = r' ∧ j = j' ∧ b ≠ b'
  | .p, .a _ => True
  | _, _ => False

/-- The missing edges between different parts, each listed in at least one direction. -/
def LEx : LV m k h L → LV m k h L → Prop
  | .z r j b, .s r' y _ => r.val = 0 ∧ r'.val = 1 ∧ y = some (j, b)
  | .p, .s r' y _ => r'.val = 1 ∧ y = none
  | .a _, .z _ _ _ => True
  | .a i, .b i' => i ≠ i'
  | _, _ => False

/-- The graph `G(L,h)` of the written proof. -/
def LG (m k h L : ℕ) : SimpleGraph (LV m k h L) where
  Adj u v := (part u = part v ∧ (LIn u v ∨ LIn v u)) ∨ (part u ≠ part v ∧ ¬ LEx u v ∧ ¬ LEx v u)
  symm := ⟨fun u v h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    fun h => Or.inr ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · cases u <;> simp [LIn] at h
    · exact h rfl⟩

lemma LG_adj {u v : LV m k h L} : (LG m k h L).Adj u v ↔
    (part u = part v ∧ (LIn u v ∨ LIn v u)) ∨ (part u ≠ part v ∧ ¬ LEx u v ∧ ¬ LEx v u) := Iff.rfl

lemma card_LV_le : Fintype.card (LV m k h L) ≤
    m * (2 * (k - 1) + 1) * L + (2 * m * (k - 1) + 1 + 2 * h) := by
  let g : (Fin m × Fin (k - 1) × Bool) ⊕ Unit ⊕ Fin h ⊕ Fin h ⊕
      (Fin m × Option (Fin (k - 1) × Bool) × Fin L) → LV m k h L
    | .inl (r, j, b) => .z r j b
    | .inr (.inl _) => .p
    | .inr (.inr (.inl i)) => .a i
    | .inr (.inr (.inr (.inl i))) => .b i
    | .inr (.inr (.inr (.inr (r, y, l)))) => .s r y l
  have hg : Function.Surjective g := by
    rintro (⟨r, j, b⟩ | _ | i | i | ⟨r, y, l⟩)
    exacts [⟨.inl (r, j, b), rfl⟩, ⟨.inr (.inl ()), rfl⟩, ⟨.inr (.inr (.inl i)), rfl⟩,
      ⟨.inr (.inr (.inr (.inl i))), rfl⟩, ⟨.inr (.inr (.inr (.inr (r, y, l)))), rfl⟩]
  refine (Fintype.card_le_of_surjective g hg).trans (le_of_eq ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit, Fintype.card_option]
  ring

lemma part_lt (hm : 2 ≤ m) (v : LV m k h L) : part v < m := by
  cases v <;> simp only [part] <;> omega

/-- Every vertex has at least `((m-1)(2k-1)-1)L` neighbours. -/
lemma le_degree (hm : 2 ≤ m) [DecidableRel (LG m k h L).Adj] (v : LV m k h L) :
    ((m - 1) * (2 * (k - 1) + 1) - 1) * L ≤ (LG m k h L).degree v := by
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin m × Option (Fin (k - 1) × Bool),
      ∀ r y l, r.val ≠ part v → (r, y) ≠ x0 → (LG m k h L).Adj v (.s r y l) := by
    rcases v with ⟨r0, j, b⟩ | _ | i | i | ⟨r0, y0, l0⟩
    · refine ⟨(⟨1, by omega⟩, some (j, b)), fun r y l h1 h2 => LG_adj.2 (Or.inr ⟨h1.symm, ?_, ?_⟩)⟩
      · rintro ⟨-, h3, h4⟩
        exact h2 (Prod.ext (Fin.ext h3) h4)
      · simp [LEx]
    · refine ⟨(⟨1, by omega⟩, none), fun r y l h1 h2 => LG_adj.2 (Or.inr ⟨h1.symm, ?_, ?_⟩)⟩
      · rintro ⟨h3, h4⟩
        exact h2 (Prod.ext (Fin.ext h3) h4)
      · simp [LEx]
    all_goals
      exact ⟨(⟨1, by omega⟩, none), fun r y l h1 h2 =>
        LG_adj.2 (Or.inr ⟨h1.symm, by simp [LEx], by simp [LEx]⟩)⟩
  let R : Finset (Fin m × Option (Fin (k - 1) × Bool)) :=
    (((univ : Finset (Fin m)).erase ⟨part v, part_lt hm v⟩) ×ˢ univ).erase x0
  have hR : (m - 1) * (2 * (k - 1) + 1) - 1 ≤ #R := by
    refine le_trans (le_of_eq ?_) Finset.pred_card_le_card_erase
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool]
    ring_nf
  have := Finset.card_le_card_of_injOn (s := R ×ˢ (univ : Finset (Fin L)))
    (t := (LG m k h L).neighborFinset v) (fun x => .s x.1.1 x.1.2 x.2)
    (fun x hx => by
      simp only [R, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_product, Finset.mem_univ, and_true] at hx
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact hx0 _ _ _ (fun e => hx.2 (Fin.ext e)) hx.1)
    (fun x _ y _ hxy => by
      simp only [LV.s.injEq] at hxy
      exact Prod.ext (Prod.ext hxy.1 hxy.2.1) hxy.2.2)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree] at this
  exact (Nat.mul_le_mul_right _ hR).trans this

/-! ### The graph contains no `H m k` -/

/-- The set `Y` of the written proof. -/
def Yset (m k h L : ℕ) : Finset (LV m k h L) :=
  insert .p (univ.image fun x : Fin m × Fin (k - 1) × Bool => .z x.1 x.2.1 x.2.2)

lemma card_Yset : #(Yset m k h L) ≤ 2 * m * (k - 1) + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_image_le.trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

lemma mem_Y_p : LV.p ∈ Yset m k h L := Finset.mem_insert_self _ _

lemma mem_Y_z (r j b) : LV.z r j b ∈ Yset m k h L :=
  Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(r, j, b), Finset.mem_univ _, rfl⟩)

/-- Fact (2) of the written proof. -/
lemma not_adj_of_part {u v : LV m k h L} (hv : v ∉ Yset m k h L) (hu : u ≠ .p)
    (hp : part u = part v) : ¬ (LG m k h L).Adj u v := by
  rw [LG_adj]
  rintro (⟨-, h1⟩ | ⟨h1, -⟩)
  · rcases v with ⟨r0, j, b⟩ | _ | i | i | ⟨r0, y0, l0⟩
    · exact hv (mem_Y_z _ _ _)
    · exact hv mem_Y_p
    all_goals cases u <;> simp [LIn] at h1 hu
  · exact h1 hp

/-- The edges inside a part that avoid `p`. -/
lemma edge_in_part {u v : LV m k h L} (hu : u ≠ .p) (hv : v ≠ .p) (hp : part u = part v)
    (huv : (LG m k h L).Adj u v) : ∃ r j b, u = .z r j b ∧ v = .z r j (!b) := by
  rcases LG_adj.1 huv with ⟨-, h1⟩ | ⟨h1, -⟩
  · rcases u with ⟨r0, j, b⟩ | _ | i | i | ⟨r0, y0, l0⟩ <;>
      rcases v with ⟨r1, j', b'⟩ | _ | i' | i' | ⟨r1, y1, l1⟩ <;> simp [LIn] at h1 hu hv
    refine ⟨r0, j, b, rfl, ?_⟩
    rcases h1 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> cases b <;> cases b' <;> simp_all
  · exact (h1 hp).elim

lemma edge_at_p {v : LV m k h L} (hp : part v = 0) (huv : (LG m k h L).Adj .p v) :
    ∃ i, v = .a i := by
  rcases LG_adj.1 huv with ⟨-, h1⟩ | ⟨h1, -⟩
  · rcases v with ⟨r1, j', b'⟩ | _ | i' | i' | ⟨r1, y1, l1⟩ <;> simp [LIn] at h1 ⊢
  · exact (h1 hp.symm).elim

/-- The first case of the proof: a vertex of part `1` outside `Y` that sees `P` and `a i`. -/
lemma eq_b {v : LV m k h L} {i : Fin h} (hm : 2 ≤ m) (hv : v ∉ Yset m k h L) (h1 : part v = 1)
    (hp : (LG m k h L).Adj .p v)
    (hz : ∀ j b, (LG m k h L).Adj (.z ⟨0, by omega⟩ j b) v)
    (ha : (LG m k h L).Adj (.a i) v) : v = .b i := by
  rcases v with ⟨r1, j', b'⟩ | _ | i' | i' | ⟨r1, y1, l1⟩
  · exact (hv (mem_Y_z _ _ _)).elim
  · exact (hv mem_Y_p).elim
  · simp [part] at h1
  · have := LG_adj.1 ha
    simp [part, LEx] at this
    rw [this]
  · simp only [part] at h1
    rcases y1 with _ | ⟨j, b⟩
    · have := LG_adj.1 hp
      simp [part, LEx, h1] at this
    · have := LG_adj.1 (hz j b)
      simp [part, LEx, h1] at this

/-- The second case of the proof. -/
lemma false_of_part_zero {v : LV m k h L} (hv : v ∉ Yset m k h L) (h1 : part v = 0)
    (hp : (LG m k h L).Adj .p v) {r : Fin m} (hr : r.val ≠ 0) {j b}
    (hz : (LG m k h L).Adj (.z r j b) v) : False := by
  obtain ⟨i, rfl⟩ := edge_at_p h1 hp
  have := LG_adj.1 hz
  simp [part, LEx, LIn, hr] at this

/-- An injective map from `m-1` to `m` elements misses only one element. -/
lemma miss_unique {g : Fin (m - 1) → ℕ} (hg : Function.Injective g) (hlt : ∀ i, g i < m)
    {x y : ℕ} (hx : x < m) (hy : y < m) (hx' : ∀ i, g i ≠ x) (hy' : ∀ i, g i ≠ y) : x = y := by
  by_contra hxy
  have h1 : insert x (insert y (univ.image g)) ⊆ range m := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨i, rfl⟩
    exacts [Finset.mem_range.2 hx, Finset.mem_range.2 hy, Finset.mem_range.2 (hlt i)]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem (by simpa [hxy] using hx'),
    Finset.card_insert_of_notMem (by simpa using hy'), Finset.card_image_of_injective _ hg] at h2
  simp at h2
  omega

/-- `G(L,h)` contains no copy of `H m k`. -/
theorem LG_free (hm : 2 ≤ m) (hk : 2 ≤ k) : (H m k).Free (LG m k h L) := by
  classical
  rintro ⟨φ⟩
  have hinj := φ.injective
  have hadj : ∀ a b, HRel a b → a ≠ b → (LG m k h L).Adj (φ a) (φ b) := fun a b h1 h2 =>
    φ.toHom.map_adj (H_adj h1 h2)
  have huf : ∀ i a j e, (LG m k h L).Adj (φ (.f j e)) (φ (.u i a)) := fun i a j e =>
    (hadj (.u i a) (.f j e) trivial (by simp)).symm
  have huu : ∀ i i' a a', i ≠ i' → (LG m k h L).Adj (φ (.u i a)) (φ (.u i' a')) :=
    fun i i' a a' h => hadj _ _ h (by simp [h])
  have hff : ∀ j b, (LG m k h L).Adj (φ (.f j b)) (φ (.f j (!b))) := fun j b =>
    hadj _ _ (by cases b <;> simp [HRel]) (by cases b <;> simp)
  -- two vertices outside `Y` in each of the independent sets
  have htwo : ∀ i, ∃ a a', a ≠ a' ∧ φ (.u i a) ∉ Yset m k h L ∧ φ (.u i a') ∉ Yset m k h L := by
    intro i
    have h1 := Finset.le_card_sdiff (Yset m k h L) (univ.image fun a => φ (.u i a))
    have hi : Function.Injective fun a => φ (.u i a) := fun a a' h => by simpa using hinj h
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h1
    have h0 := K_eq (m := m) (k := k) (by omega) (by omega)
    have h2 := card_Yset (m := m) (k := k) (h := h) (L := L)
    have h3 : 1 < #((univ.image fun a => φ (.u i a)) \ Yset m k h L) := by
      have : 2 * m * (k - 1) = 2 * (m * (k - 1)) := by ring
      omega
    obtain ⟨v, hv, v', hv', hne⟩ := Finset.one_lt_card.1 h3
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hv hv'
    obtain ⟨⟨a, rfl⟩, h4⟩ := hv
    obtain ⟨⟨a', rfl⟩, h5⟩ := hv'
    exact ⟨a, a', fun e => hne (by rw [e]), h4, h5⟩
  choose a a' haa ha ha' using htwo
  let g : Fin (m - 1) → ℕ := fun i => part (φ (.u i (a i)))
  have hYp : ∀ v, v ∉ Yset m k h L → v ≠ .p := fun v hv e => hv (e ▸ mem_Y_p)
  have hg : Function.Injective g := by
    intro i i' h
    by_contra hne
    exact not_adj_of_part (ha i') (hYp _ (ha i)) h (huu _ _ _ _ hne)
  have hglt : ∀ i, g i < m := fun i => part_lt hm _
  -- the ends of the edges `f_j` other than `p` lie in the remaining part
  have hf1 : ∀ j b, φ (.f j b) ≠ .p → ∀ i, g i ≠ part (φ (.f j b)) := fun j b hp i h =>
    not_adj_of_part (ha i) hp h.symm (huf _ _ _ _)
  obtain ⟨j1, b1, hx⟩ : ∃ j b, φ (.f j b) ≠ .p := by
    by_contra hcon
    push Not at hcon
    have := hinj ((hcon ⟨0, by omega⟩ false).trans (hcon ⟨0, by omega⟩ true).symm)
    simp at this
  obtain ⟨r, hr⟩ : ∃ r, r = part (φ (.f j1 b1)) := ⟨_, rfl⟩
  have hrm : r < m := hr ▸ part_lt hm _
  have hrg : ∀ i, g i ≠ r := fun i => hr ▸ hf1 _ _ hx i
  have hfr : ∀ j b, φ (.f j b) ≠ .p → part (φ (.f j b)) = r := fun j b hp =>
    miss_unique hg hglt (part_lt hm _) hrm (hf1 j b hp) hrg
  have hga' : ∀ i, part (φ (.u i (a' i))) = g i := by
    intro i
    by_contra hne
    have h1 : part (φ (.u i (a' i))) = r := by
      refine miss_unique hg hglt (part_lt hm _) hrm (fun i' h => ?_) hrg
      by_cases hii : i' = i
      · subst hii; exact hne h.symm
      · exact not_adj_of_part (ha' i) (hYp _ (ha i')) h (huu _ _ _ _ hii)
    exact not_adj_of_part (ha' i) hx (hr.symm.trans h1.symm) (huf _ _ _ _)
  have hsur : ∀ r', r' < m → r' ≠ r → ∃ i, g i = r' := by
    intro r' h1 h2
    by_contra hcon
    push Not at hcon
    exact h2 (miss_unique hg hglt h1 hrm hcon hrg)
  -- the edges `f_j` that avoid `p`
  have hedge : ∀ j, (∀ b, φ (.f j b) ≠ .p) → ∃ j', ∀ b, ∃ b', φ (.f j b') = .z ⟨r, hrm⟩ j' b := by
    intro j hj
    obtain ⟨r1, j', b, h1, h2⟩ := edge_in_part (hj false) (hj true)
      ((hfr _ _ (hj false)).trans (hfr _ _ (hj true)).symm) (hff j false)
    have h3 : r1 = ⟨r, hrm⟩ := Fin.ext (by
      have := hfr _ _ (hj false)
      rw [h1] at this
      exact this)
    subst h3
    refine ⟨j', fun b2 => ?_⟩
    by_cases h : b2 = b
    · exact ⟨false, by rw [h1, h]⟩
    · refine ⟨true, ?_⟩
      have h4 : b2 = !b := by cases b <;> cases b2 <;> first | rfl | exact (h rfl).elim
      rw [h2, h4]
  have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  choose! e he using hedge
  have hei : ∀ j j', (∀ b, φ (.f j b) ≠ .p) → (∀ b, φ (.f j' b) ≠ .p) → e j = e j' → j = j' := by
    intro j j' h1 h2 h3
    obtain ⟨c, hc⟩ := he j h1 false
    obtain ⟨c', hc'⟩ := he j' h2 false
    have := hinj (hc.trans ((congrArg (fun z => LV.z ⟨r, hrm⟩ z false) h3).trans hc'.symm))
    simp at this
    exact this.1
  -- one of the edges `f_j` contains `p`
  obtain ⟨j0, b0, hp⟩ : ∃ j b, φ (.f j b) = .p := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_injective e fun j j' h => hei j j' (hcon j) (hcon j') h
    simp at this
    omega
  have hq : φ (.f j0 (!b0)) ≠ .p := fun h => by
    have := hinj (h.trans hp.symm)
    simp at this
  have hother : ∀ j, j ≠ j0 → ∀ b, φ (.f j b) ≠ .p := fun j hj b h => by
    have := hinj (h.trans hp.symm)
    simp at this
    exact hj this.1
  -- the others are all the edges of the remaining part that avoid `p`
  have hall : ∀ j' b, ∃ j b', φ (.f j b') = .z ⟨r, hrm⟩ j' b := by
    have himg : (univ.erase j0).image e = univ := by
      rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      · simp
      · intro j hj j' hj' h
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
          Set.mem_singleton_iff] at hj hj'
        exact hei j j' (hother j hj) (hother j' hj') h
    intro j' b
    have : j' ∈ (univ.erase j0).image e := himg ▸ Finset.mem_univ _
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 this
    obtain ⟨b', hb'⟩ := he j (hother j (Finset.ne_of_mem_erase hj)) b
    exact ⟨j, b', hb'⟩
  have hpu : ∀ i a, (LG m k h L).Adj .p (φ (.u i a)) := fun i a => hp ▸ huf i a j0 b0
  by_cases hr0 : r = 0
  · obtain ⟨i, hi⟩ : ∃ i, φ (.f j0 (!b0)) = .a i :=
      edge_at_p ((hfr _ _ hq).trans hr0) (hp ▸ hff j0 b0)
    obtain ⟨i1, hi1⟩ := hsur 1 (by omega) (by omega)
    have hz : ∀ c j b, (LG m k h L).Adj (.z ⟨0, by omega⟩ j b) (φ (.u i1 c)) := by
      intro c j b
      obtain ⟨j', b', h'⟩ := hall j b
      have h2 := huf i1 c j' b'
      rw [h'] at h2
      simpa only [hr0] using h2
    have h1 := eq_b hm (ha i1) hi1 (hpu _ _) (hz _) (hi ▸ huf i1 _ j0 (!b0))
    have h2 := eq_b hm (ha' i1) ((hga' i1).trans hi1) (hpu _ _) (hz _) (hi ▸ huf i1 _ j0 (!b0))
    have := hinj (h1.trans h2.symm)
    simp at this
    exact haa _ this
  · obtain ⟨i1, hi1⟩ := hsur 0 (by omega) (Ne.symm hr0)
    obtain ⟨j', b', h'⟩ := hall ⟨0, by omega⟩ false
    exact false_of_part_zero (ha i1) hi1 (hpu _ _) (r := ⟨r, hrm⟩) hr0 (h' ▸ huf i1 _ j' b')

/-! ### No bounded template -/

/-- If all `a (I i)` are joined to all `b (I j)`, then a graph above `G(L,h)` contains `H m k`. -/
theorem contains_of_complete (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hL : 2 * K m k + 1 + (m - 1) * (k - 1) ≤ L)
    (G : SimpleGraph (LV m k h L)) (hG : LG m k h L ≤ G)
    (I : Fin (2 * K m k + 1) → Fin h) (hI : Function.Injective I)
    (hc : ∀ i j, G.Adj (.a (I i)) (.b (I j))) : H m k ⊑ G := by
  have hrel : ∀ u v, (LG m k h L).Adj u v → G.Adj u v := fun u v h1 => hG h1
  let r0 : Fin m := ⟨0, by omega⟩
  let e : Fin ((m - 1) * (k - 1)) → Fin (m - 1) × Fin (k - 1) := finProdFinEquiv.symm
  have hei : ∀ i i', e i = e i' → i = i' := fun i i' h => finProdFinEquiv.symm.injective h
  let g : HV m k → LV m k h L
    | .u i a => if i.val = 0 then .b (I a)
        else .s ⟨i.val + 1, by omega⟩ none ⟨a.val, by omega⟩
    | .f j b => if hj : j.val < k - 1 then .z r0 ⟨j.val, hj⟩ b
        else if b then .a (I 0) else .p
    | .q i x => if hx : x.val = m then .z ⟨(e i).1.val + 1, by omega⟩ (e i).2 true
        else if x.val = (e i).1.val + 1 then .z ⟨(e i).1.val + 1, by omega⟩ (e i).2 false
        else .s ⟨x.val, by omega⟩ none ⟨2 * K m k + 1 + i.val, by omega⟩
  have hgi : Function.Injective g := by
    rintro (⟨i, a⟩ | ⟨j, b⟩ | ⟨i, x⟩) (⟨i', a'⟩ | ⟨j', b'⟩ | ⟨i', x'⟩) hx
    · simp only [g] at hx
      split_ifs at hx with h1 h2 h2
      · simp only [LV.b.injEq] at hx
        rw [hI hx, Fin.ext (h1.trans h2.symm)]
      · simp only [LV.s.injEq, Fin.mk.injEq] at hx
        rw [Fin.ext hx.2.2, Fin.ext (by omega : i.val = i'.val)]
    · simp only [g] at hx; split_ifs at hx
    · simp only [g] at hx
      split_ifs at hx
      simp only [LV.s.injEq, Fin.mk.injEq] at hx
      omega
    · simp only [g] at hx; split_ifs at hx
    · simp only [g] at hx
      split_ifs at hx
      · simp only [LV.z.injEq, Fin.mk.injEq] at hx
        rw [Fin.ext hx.2.1, hx.2.2]
      · rw [Fin.ext (by omega : j.val = j'.val)]
        cases b <;> cases b' <;> simp_all
      · rw [Fin.ext (by omega : j.val = j'.val)]
        cases b <;> cases b' <;> simp_all
    · simp only [g] at hx
      split_ifs at hx <;> simp [r0] at hx
    · simp only [g] at hx
      split_ifs at hx
      simp only [LV.s.injEq, Fin.mk.injEq] at hx
      omega
    · simp only [g] at hx
      split_ifs at hx <;> simp [r0] at hx
    · simp only [g] at hx
      split_ifs at hx with h1 h2 h2 h2 h3 h3 h3
      all_goals
        simp only [LV.z.injEq, LV.s.injEq, Fin.mk.injEq, reduceCtorEq, and_false] at hx
      · rw [hei i i' (Prod.ext (Fin.ext (by omega)) hx.2.1), Fin.ext (h1.trans h2.symm)]
      · have := hei i i' (Prod.ext (Fin.ext (by omega)) hx.2.1)
        subst this
        rw [Fin.ext (by omega : x.val = x'.val)]
      · rw [Fin.ext (by omega : i.val = i'.val), Fin.ext (by omega : x.val = x'.val)]
  refine H_isContained g hgi ?_
  rintro (⟨i, a⟩ | ⟨j, b⟩ | ⟨i, x⟩) (⟨i', a'⟩ | ⟨j', b'⟩ | ⟨i', x'⟩) hx <;> simp only [HRel] at hx
  · have hx' : i.val ≠ i'.val := fun e => hx (Fin.ext e)
    simp only [g]
    split_ifs with h1 h2 h2
    · omega
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))
  · simp only [g]
    split_ifs with h1 h2 h3 h2 h3
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp [part, r0], by simp [LEx], by simp [LEx]⟩))
    · exact (hc _ _).symm
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp [part], by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp [part, r0], by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp [part], by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp [part], by simp [LEx], by simp [LEx, h1]⟩))
  · obtain ⟨h1, -, h2⟩ := hx
    simp only [g]
    rw [ite_eq_left h1, dite_eq_right (by omega), ite_eq_right (by omega)]
    exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp [part, h2], by simp [LEx], by simp [LEx]⟩))
  · obtain ⟨rfl, hne⟩ := hx
    simp only [g]
    split_ifs with h1 h2 h3 h3
    · exact hrel _ _ (LG_adj.2 (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, hne⟩⟩))
    · simp_all
    · exact hrel _ _ (LG_adj.2 (Or.inl ⟨rfl, Or.inr trivial⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inl ⟨rfl, Or.inl trivial⟩))
    · simp_all
  · obtain ⟨rfl, hne⟩ := hx
    have hne' : x.val ≠ x'.val := fun e => hne (Fin.ext e)
    simp only [g]
    split_ifs with h1 h2 h3 h2 h3 h3 h3
    · omega
    · exact hrel _ _ (LG_adj.2 (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩))
    · omega
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))
    · exact hrel _ _ (LG_adj.2 (Or.inr ⟨by simp only [part]; omega, by simp [LEx], by simp [LEx]⟩))

/-- The number `d_* = (m-1)/m - 1/(m(2k-1))` of the written proof. -/
noncomputable def dstar (m k : ℕ) : ℝ := (m - 1) / m - 1 / (m * (2 * k - 1))

lemma dstar_eq (hm : 2 ≤ m) (hk : 2 ≤ k) :
    dstar m k = (((m - 1) * (2 * (k - 1) + 1) - 1 : ℕ) : ℝ) / (m * (2 * (k - 1) + 1) : ℕ) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  have h1 : 1 ≤ M * (2 * κ + 1) := Nat.mul_pos (by omega) (by omega)
  simp only [Nat.add_sub_cancel, dstar]
  rw [Nat.cast_sub h1]
  push_cast
  have h2 : (2 * ((κ : ℝ) + 1) - 1) = 2 * κ + 1 := by ring
  have h3 : (2 * (κ : ℝ) + 1) ≠ 0 := by positivity
  have h4 : ((M : ℝ) + 1) ≠ 0 := by positivity
  rw [h2]
  field_simp
  ring

/-- No finite graph is a template for a ratio `α < d_*`. -/
theorem not_isTemplate (hm : 2 ≤ m) (hk : 2 ≤ k) {α : ℝ} (hα : α < dstar m k)
    {n : ℕ} (F : SimpleGraph (Fin n)) : ¬ IsTemplate (H m k) α F := by
  classical
  intro hF
  rw [dstar_eq hm hk] at hα
  set A : ℕ := (m - 1) * (2 * (k - 1) + 1) - 1 with hA
  set B : ℕ := m * (2 * (k - 1) + 1) with hB
  set t := 2 * K m k + 1 with ht
  set h := t * (n * n) with hh
  set c : ℕ := 2 * m * (k - 1) + 1 + 2 * h with hc
  have hB0 : 0 < B := Nat.mul_pos (by omega) (by omega)
  have hD : (0 : ℝ) < B := by exact_mod_cast hB0
  rw [lt_div_iff₀ hD] at hα
  obtain ⟨L0, hL0⟩ := exists_nat_ge (|α| * c / (A - α * B))
  set L := L0 + (t + (m - 1) * (k - 1)) with hL
  have hgap : (0 : ℝ) < A - α * B := by linarith
  have hL1 : |α| * c ≤ (A - α * B) * L := by
    rw [div_le_iff₀ hgap] at hL0
    have h1 : (L0 : ℝ) ≤ L := by exact_mod_cast (by omega : L0 ≤ L)
    nlinarith
  obtain ⟨G, hle, hG⟩ := Finite.exists_le_maximal
    (p := fun G : SimpleGraph (LV m k h L) => (H m k).Free G) (LG_free (L := L) hm hk)
  have hcard : Fintype.card (LV m k h L) ≤ B * L + c := card_LV_le
  have hmin : A * L ≤ G.minDegree := by
    have : Nonempty (LV m k h L) := ⟨.p⟩
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_
    exact (le_degree hm v).trans (SimpleGraph.degree_le_of_le hle)
  have hcard' : (Fintype.card (LV m k h L) : ℝ) ≤ B * L + c := by exact_mod_cast hcard
  have hmin' : (A * L : ℝ) ≤ G.minDegree := by exact_mod_cast hmin
  obtain ⟨φ, hφ⟩ := hF.apply G hG (by
    rcases le_or_gt α 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · rw [abs_of_pos h0] at hL1
      nlinarith)
  have : Nonempty (Fin n × Fin n) := ⟨(φ .p, φ .p)⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := t)
    (fun i : Fin h => (φ (.a i), φ (.b i))) (by simp [hh, mul_comm])
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hy
  let I : Fin t → Fin h := fun i => T.orderEmbOfFin hTc i
  have hI : ∀ i, φ (.a (I i)) = y.1 ∧ φ (.b (I i)) = y.2 := by
    intro i
    have := hT (T.orderEmbOfFin_mem hTc i)
    simpa [Prod.ext_iff] using this
  refine hG.1 (contains_of_complete hm hk (by omega) G hle I (T.orderEmbOfFin hTc).injective ?_)
  intro i j
  have hab : G.Adj (.a (I i)) (.b (I i)) :=
    hle (LG_adj.2 (Or.inr ⟨by simp [part], by simp [LEx], by simp [LEx]⟩))
  rw [hφ, (hI i).1, (hI i).2] at hab
  rw [hφ, (hI i).1, (hI j).2]
  exact hab

end BlowupThresholdAccumulationPoints
