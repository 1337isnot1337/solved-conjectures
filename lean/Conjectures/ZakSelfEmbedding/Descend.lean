import Conjectures.ZakSelfEmbedding.Enumerate
import Conjectures.ZakSelfEmbedding.Size

/-!
# Soundness of extension and descent

`DescCert.sound` treats the graphs contained in a listed code, and `ExtCert.sound` the graphs
obtained from those by adding a vertex.
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-! ## Adding a vertex -/

lemma testBit_sum_pow (S : Finset ℕ) (b : ℕ) :
    (∑ a ∈ S, 2 ^ a).testBit b = decide (b ∈ S) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hS ih =>
    have hlt : ∑ c ∈ S, 2 ^ c < 2 ^ a := by
      have h1 : S ⊆ range a := fun c hc => mem_range.mpr (hS c hc)
      have h2 := Nat.geomSum_eq (le_refl 2) a
      have h3 := sum_le_sum_of_subset (f := fun c => 2 ^ c) h1
      have := Nat.one_le_two_pow (n := a)
      omega
    rw [sum_insert (fun h => lt_irrefl _ (hS a h)), ← mul_one (2 ^ a),
      Nat.testBit_two_pow_mul_add _ hlt]
    split_ifs with h
    · rw [ih]
      simp [h.ne]
    · by_cases hb : b = a
      · subst hb; simp
      · have h4 : b ∉ S := fun hbS => h (hS b hbS)
        obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
        rw [hk]
        simp [hb, h4, Nat.testBit_succ]

/-- `φ` places the vertices outside `s` in the coded graph on `0, …, n - 1`. -/
def Lab (F : SimpleGraph V) (s : Finset V) (n T : ℕ) (φ : V → ℕ) : Prop :=
  (∀ x ∉ s, ∀ y ∉ s, φ x = φ y → x = y) ∧ (∀ x ∉ s, φ x < n) ∧
  ∀ x ∉ s, ∀ y ∉ s, F.Adj x y → Adj' T (φ x) (φ y)

omit [Fintype V] in
lemma Lab.inCode {F : SimpleGraph V} {n T : ℕ} {φ : V → ℕ} (h : Lab F ∅ n T φ) :
    InCode F n T := ⟨φ, by simpa [Lab, Function.Injective] using h⟩

omit [Fintype V] in
lemma exists_lab_of_del {F : SimpleGraph V} {s : Finset V} {n T : ℕ}
    (h : InCode (del F s) n T) : ∃ φ, Lab F s n T φ := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  refine ⟨fun x => if hx : x ∉ s then φ ⟨x, hx⟩ else 0, fun x hx y hy hxy => ?_, fun x hx => ?_,
    fun x hx y hy hxy => ?_⟩
  · simp only [hx, hy, not_false_eq_true, dite_true] at hxy
    simpa using h1 hxy
  · simp only [hx, not_false_eq_true, dite_true]; exact h2 _
  · simp only [hx, hy, not_false_eq_true, dite_true]
    exact h3 ⟨x, hx⟩ ⟨y, hy⟩ hxy

/-- Adding the vertex `u` in position `i`. The set `S` lists the positions of its neighbours. -/
lemma Lab.add {F : SimpleGraph V} {s S : Finset V} {S' : Finset ℕ} {u : V} {i T : ℕ} {φ : V → ℕ}
    (hi : i < 15) (hu : u ∉ s) (h : Lab F (insert u s) i T φ) (hS : F.neighborFinset u \ s = S)
    (hS' : S.image φ = S') : S' ∈ (range i).powersetCard S.card ∧
      Lab F s (i + 1) (ins i (∑ a ∈ S', 2 ^ a) T) (Function.update φ u i) := by
  subst hS hS'
  obtain ⟨h1, h2, h3⟩ := h
  have hoff : ∀ x ∉ s, x ≠ u → x ∉ insert u s := fun x hx hxu => by simp [hx, hxu]
  have hN : ∀ y ∈ F.neighborFinset u \ s, y ∉ insert u s := fun y hy => by
    rw [mem_sdiff, mem_neighborFinset] at hy
    exact hoff y hy.2 hy.1.ne.symm
  set S := (F.neighborFinset u \ s).image φ with hS
  have hSi : S ⊆ range i := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (h2 y (hN y hy))
  have hw : ∑ a ∈ S, 2 ^ a < 2 ^ 15 := by
    refine (sum_le_sum_of_subset hSi).trans_lt ?_
    refine lt_of_lt_of_le (Nat.lt_of_succ_le (n := ∑ a ∈ range i, 2 ^ a) (m := 2 ^ i) ?_)
      (Nat.pow_le_pow_right (by norm_num) hi.le)
    have := Nat.geomSum_eq (le_refl 2) i
    have := Nat.one_le_two_pow (n := i)
    omega
  have hbit : ∀ y ∉ s, F.Adj u y → (∑ a ∈ S, 2 ^ a).testBit (φ y) = true := fun y hy huy => by
    rw [testBit_sum_pow, decide_eq_true_eq]
    exact mem_image_of_mem φ (by simp [huy, hy])
  refine ⟨mem_powersetCard.mpr ⟨hSi, card_image_of_injOn fun x hx y hy h =>
    h1 x (hN x hx) y (hN y hy) h⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · rw [hxu, hyu]
    · rw [hxu, Function.update_self, Function.update_of_ne hyu] at hxy
      have := h2 y (hoff y hy hyu); omega
    · rw [hyu, Function.update_self, Function.update_of_ne hxu] at hxy
      have := h2 x (hoff x hx hxu); omega
    · rw [Function.update_of_ne hxu, Function.update_of_ne hyu] at hxy
      exact h1 x (hoff x hx hxu) y (hoff y hy hyu) hxy
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu, Function.update_self]; omega
    · rw [Function.update_of_ne hxu]; have := h2 x (hoff x hx hxu); omega
  · intro x hx y hy hxy
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact absurd (hxu.trans hyu.symm) hxy.ne
    · subst hxu
      rw [Function.update_self, Function.update_of_ne hyu]
      exact (adj'_ins T (by omega) hw (hbit y hy hxy)).1
    · subst hyu
      rw [Function.update_self, Function.update_of_ne hxu]
      exact (adj'_ins T (by omega) hw (hbit x hx hxy.symm)).2
    · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
      exact adj'_ins_of_adj' (h3 x (hoff x hx hxu) y (hoff y hy hyu) hxy)

/-! ## Descent -/

lemma bitb_eq (m e : ℕ) : bitb m e = m.testBit e := by
  have : m.testBit e = decide ((m >>> e) % 2 = 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rw [this, ← Nat.and_one_is_mod]
  rfl

lemma mem_edg {T e : ℕ} (l : List ℕ) :
    e ∈ edg T l ↔ e ∈ l ∧ T.testBit (32 + e) = true := by
  induction l with
  | nil => simp [edg]
  | cons a l ih =>
    change e ∈ ifb (bitb T (32 + a)) (a :: edg T l) (edg T l) ↔ _
    rw [ifb_eq, bitb_eq]
    split_ifs with h
    · rw [List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | h1)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1.1, h1.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [List.mem_cons, ih]
      constructor
      · exact fun h1 => ⟨Or.inr h1.1, h1.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 h
        · exact ⟨h1, h2⟩

lemma nodup_edg {T : ℕ} {l : List ℕ} (hl : l.Nodup) : (edg T l).Nodup := by
  induction l with
  | nil => simp [edg]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    change (ifb (bitb T (32 + a)) (a :: edg T l) (edg T l)).Nodup
    rw [ifb_eq]
    split_ifs
    · exact List.nodup_cons.mpr ⟨fun h => hl.1 ((mem_edg l).mp h).1, ih hl.2⟩
    · exact ih hl.2

lemma inc_iff {a e : ℕ} : inc a e = true ↔ e / 16 = a ∨ e % 16 = a := by
  change ifb (Nat.beq (e / 16) a) true (Nat.beq (e % 16) a) = true ↔ _
  rw [ifb_eq]
  split_ifs with h
  · simp [Nat.eq_of_beq_eq_true h]
  · rw [Nat.beq_eq] at h ⊢
    simp [h]

lemma degIn_eq (a : ℕ) {l : List ℕ} (hl : l.Nodup) :
    degIn a l = (l.toFinset.filter (fun e => inc a e = true)).card := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    change ifb (inc a e) (degIn a l + 1) (degIn a l) = _
    rw [ifb_eq, List.toFinset_cons, filter_insert, ih hl.2]
    split_ifs
    · rw [card_insert_of_notMem (by simp [hl.1])]
    · rfl

lemma mem_pairs {n e : ℕ} (hn : n ≤ 16) : e ∈ pairs n ↔ e / 16 < e % 16 ∧ e % 16 < n := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩; omega
  · intro h; exact ⟨e / 16, by omega, e % 16, ⟨h.2, h.1⟩, by omega⟩

/-- The bound is nonincreasing in the maximum degree. -/
lemma cap_anti {c t s : ℕ} (h : s ≤ t + (c + 1)) : Antitone (cap c t s) := by
  intro d e hde
  change ifb (Nat.ble e c) t (s - e) ≤ ifb (Nat.ble d c) t (s - d)
  simp only [ifb_eq, Nat.ble_eq]
  split_ifs <;> omega

/-- The graphs which a descent does not have to pack. -/
def Accepted (F : SimpleGraph V) (n : ℕ) (L : List ℕ) (B : Bnd) : Prop :=
  (B.iso = true ∧ ∃ z, ∀ y, ¬ F.Adj z y) ∨ (∃ M ∈ L, InCode F n M) ∨
  ∃ φ : V → ℕ, Function.Injective φ ∧ (∀ x, φ x < n) ∧
    ∀ x y, φ x < φ y → (F.Adj x y ↔ Adj' B.exc (φ x) (φ y))

lemma testBit_cut {T e t : ℕ} (h1 : t ≠ e) (h2 : t ≠ 16 * (e % 16) + e / 16) :
    (cut T e).testBit (32 + t) = T.testBit (32 + t) := by
  change (tag (T >>> 32 ^^^ (2 ^ e ||| 2 ^ (16 * (e % 16) + e / 16)))).testBit _ = _
  rw [testBit_tag, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow,
    Nat.testBit_shiftRight]
  simp [h1.symm, h2.symm]

/-- The pairs of the list `E` which are all edges of `F` bound its size and its degrees. -/
lemma bounds_of_edges [Nonempty V] {F : SimpleGraph V} {n : ℕ} (e : V ≃ Fin n)
    {E : Finset ℕ} (hE : ∀ p ∈ E, p / 16 < p % 16 ∧ p % 16 < n)
    (hF : ∀ x y, (e x).val < (e y).val → 16 * (e x).val + (e y).val ∈ E → F.Adj x y) :
    E.card ≤ esz F ∧ ∀ x, (E.filter (fun p => inc (e x).val p = true)).card ≤ F.degree x := by
  have hex : ∀ p ∈ E, ∃ x y, (e x).val = p / 16 ∧ (e y).val = p % 16 ∧ F.Adj x y := by
    intro p hp
    obtain ⟨h1, h2⟩ := hE p hp
    refine ⟨e.symm ⟨p / 16, by omega⟩, e.symm ⟨p % 16, h2⟩, by simp, by simp, ?_⟩
    refine hF _ _ (by simpa using h1) ?_
    simp only [Equiv.apply_symm_apply]
    rwa [Nat.div_add_mod]
  choose! f g h1 h2 h3 using hex
  have hinj : ∀ x y, (e x).val = (e y).val → x = y := fun x y h => e.injective (Fin.ext h)
  constructor
  · rw [esz_eq]
    refine card_le_card_of_injOn (fun p => s(f p, g p)) (fun p hp => ?_) ?_
    · simpa using h3 p hp
    · intro p hp q hq hpq
      rw [mem_coe] at hp hq
      have a1 := hE p hp
      have a2 := hE q hq
      have b1 := h1 p hp
      have b2 := h2 p hp
      have c1 := h1 q hq
      have c2 := h2 q hq
      rcases Sym2.eq_iff.mp hpq with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [h4] at b1; rw [h5] at b2; omega
      · rw [h4] at b1; rw [h5] at b2; omega
  · intro x
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn (fun p => if f p = x then g p else f p) (fun p hp => ?_) ?_
    · rw [mem_coe, mem_filter, inc_iff] at hp
      rw [mem_coe, mem_neighborFinset]
      dsimp only
      have := h3 p hp.1
      split_ifs with h
      · rwa [h] at this
      · rcases hp.2 with h4 | h4
        · exact absurd (hinj _ _ ((h1 p hp.1).trans h4)) h
        · rw [← hinj _ _ ((h2 p hp.1).trans h4)]; exact this.symm
    · intro p hp q hq hpq
      rw [mem_coe, mem_filter, inc_iff] at hp hq
      dsimp only at hpq
      have a1 := hE p hp.1
      have a2 := hE q hq.1
      have b1 := h1 p hp.1
      have b2 := h2 p hp.1
      have c1 := h1 q hq.1
      have c2 := h2 q hq.1
      split_ifs at hpq with h h' h'
      · rw [h] at b1; rw [h'] at c1; rw [hpq] at b2; omega
      · rw [h] at b1; rw [hpq] at b2
        have : q % 16 = (e x).val := hq.2.resolve_left fun h => h' (hinj _ _ (c1.trans h))
        omega
      · rw [h'] at c1; rw [hpq] at b1
        have : p % 16 = (e x).val := hp.2.resolve_left fun h4 => h (hinj _ _ (by
          rw [← h4, h1 p hp.1]))
        omega
      · rw [hpq] at b1
        have h5 : p % 16 = (e x).val := hp.2.resolve_left fun h4 => h (hinj _ _ (by
          rw [← h4, h1 p hp.1]))
        have h6 : q % 16 = (e x).val := hq.2.resolve_left fun h4 => h' (hinj _ _ (c1.trans h4))
        omega

/-- The hypotheses on a graph and a bound under which the descent is sound. -/
structure Fits (F : SimpleGraph V) (n : ℕ) (B : Bnd) : Prop where
  pos : 0 < n
  le : n ≤ 15
  card : Fintype.card V = n
  prs : B.prs = pairs n
  anti : B.s ≤ B.t + (B.c + 1)
  size : ∀ d, (∀ x, F.degree x ≤ d) → (∃ x, F.degree x = d) → esz F ≤ cap B.c B.t B.s d

lemma nodup_pairs {n : ℕ} (hn : n ≤ 15) : (pairs n).Nodup := by
  interval_cases n <;> decide

lemma star_sound {c t s : ℕ} {E : List ℕ} {k a : ℕ} (h : star c t s E k = a + 1) :
    a < k ∧ cap c t s (degIn a E) < degIn a E := by
  induction k with
  | zero => exact absurd h (by simp [star])
  | succ k ih =>
    change force (degIn k E) (fun d => ifb (Nat.blt (cap c t s d) d) (Nat.succ k)
      (star c t s E k)) = _ at h
    rw [force_eq, ifb_eq] at h
    split_ifs at h with h1
    · obtain rfl : k = a := Nat.succ.inj h
      exact ⟨Nat.lt_succ_self _, by simpa [Nat.blt_eq] using h1⟩
    · exact ⟨(ih h).1.trans (Nat.lt_succ_self _), (ih h).2⟩

lemma viol_sound {c t s len : ℕ} {E : List ℕ} {k : ℕ} (h : viol c t s E len k = true) :
    ∃ a < k, cap c t s (degIn a E) < len := by
  induction k with
  | zero => exact absurd h (by simp [viol])
  | succ k ih =>
    change ifb _ _ _ = _ at h
    rw [ifb_eq] at h
    split_ifs at h with h1
    · exact ⟨k, Nat.lt_succ_self _, by simpa [Nat.blt_eq] using h1⟩
    · obtain ⟨a, h2, h3⟩ := ih h
      exact ⟨a, h2.trans (Nat.lt_succ_self _), h3⟩

lemma hasIso_sound {T k : ℕ} (h : hasIso T k = true) : ∃ a < k, rowOf T a = 0 := by
  induction k with
  | zero => exact absurd h (by simp [hasIso])
  | succ k ih =>
    change z _ _ _ = _ at h
    rw [z_eq] at h
    split_ifs at h with h1
    · exact ⟨k, Nat.lt_succ_self _, h1⟩
    · obtain ⟨a, h2, h3⟩ := ih h
      exact ⟨a, h2.trans (Nat.lt_succ_self _), h3⟩

private lemma ifb_and (a b : Bool) : ifb a b false = (a && b) := by cases a <;> rfl

private lemma ifb_or (a b : Bool) : ifb a true b = (a || b) := by cases a <;> rfl

/-- If some removable edge in the list is missing, then the branch at a missing edge succeeds. -/
lemma branch_sound {ih : ℕ → ℕ → Bool} {T : ℕ} {f : ℕ → Bool} {Miss : ℕ → Prop}
    (hT : ∀ e, Miss e → T.testBit (32 + e) = true) (l : List ℕ) {m : ℕ}
    (hm : ∀ e, Miss e → m.testBit e = true) (hl : ∃ e ∈ l, Miss e ∧ f e = true)
    (h : branch ih T f l m = true) : ∃ e m', Miss e ∧ ih (cut T e) m' = true ∧
      ∀ e', Miss e' → e' ≠ e → m'.testBit e' = true := by
  induction l generalizing m with
  | nil => obtain ⟨e, he, _⟩ := hl; exact absurd he (by simp)
  | cons e l ihl =>
    change ifb (ifb (bitb T (32 + e)) (ifb (bitb m e) (f e) false) false)
      (force (m ^^^ 2 ^ e) fun m' => ifb (force (cut T e) fun T' => ih T' m')
        (branch ih T f l m') false) (branch ih T f l m) = true at h
    rw [force_eq, force_eq, bitb_eq, bitb_eq, ifb_and, ifb_and, ifb_and, ifb_eq] at h
    have hm' : ∀ e', Miss e' → e' ≠ e → (m ^^^ 2 ^ e).testBit e' = true := fun e' h1 h2 => by
      rw [Nat.testBit_xor, Nat.testBit_two_pow, hm e' h1]; simp [h2.symm]
    split_ifs at h with h1
    · rw [Bool.and_eq_true] at h
      by_cases he : Miss e
      · exact ⟨e, _, he, h.1, hm'⟩
      · obtain ⟨e', h3, h4, h5⟩ := hl
        have hne : e' ≠ e := fun h => he (h ▸ h4)
        refine ihl (fun e' h => hm' e' h fun h' => he (h' ▸ h)) ⟨e', ?_, h4, h5⟩ h.2
        exact (List.mem_cons.mp h3).resolve_left hne
    · obtain ⟨e', h3, h4, h5⟩ := hl
      rcases List.mem_cons.mp h3 with rfl | h3
      · exact absurd (by rw [hT _ h4, hm _ h4, h5]; rfl) h1
      · exact ihl hm ⟨e', h3, h4, h5⟩ h

/-- **Soundness of the descent.** -/
theorem descend_sound {F : SimpleGraph V} {P : Par} {B : Bnd} (hB : Fits F P.n B)
    (hF : ¬ SelfPacks F) (fuel : ℕ) {T m : ℕ} {φ : V → ℕ} (h1 : Function.Injective φ)
    (h2 : ∀ x, φ x < P.n) (h3 : ∀ x y, F.Adj x y → Adj' T (φ x) (φ y))
    (hm : ∀ x y, φ x < φ y → Adj' T (φ x) (φ y) → ¬ F.Adj x y →
      m.testBit (16 * φ x + φ y) = true)
    (h : descend P B fuel T m = true) : Accepted F P.n P.L B := by
  have hle := hB.le
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hB.card]; exact hB.pos)
  obtain ⟨e, he⟩ := exists_labelling hB.card h1 h2
  induction fuel generalizing T m with
  | zero => exact absurd h (by simp [descend])
  | succ fuel ih =>
    change ifb (ifb B.iso (hasIso T P.n) false) true (ifb (leaf P T) true
      (Nat.rec (ifb (ifb (Nat.beq T B.exc) true
          (viol B.c B.t B.s (edg T B.prs) (edg T B.prs).length P.n))
        (branch (descend P B fuel) T (fun _ => true) B.prs m) false)
      (fun a _ => branch (descend P B fuel) T (inc a) B.prs m)
      (star B.c B.t B.s (edg T B.prs) P.n))) = true at h
    rw [ifb_and, ifb_or, ifb_or, ifb_or, ifb_and, Bool.or_eq_true, Bool.or_eq_true,
      Bool.and_eq_true] at h
    rcases h with ⟨hiso, h⟩ | h | h
    · obtain ⟨a, ha, h0⟩ := hasIso_sound h
      refine Or.inl ⟨hiso, e.symm ⟨a, ha⟩, fun y hy => ?_⟩
      have := h3 _ _ hy
      rw [← he, Equiv.apply_symm_apply, Adj', h0] at this
      simp at this
    · rcases leaf_sound hB.pos hB.le h with h4 | h4
      · exact absurd (selfPacks_of_inCode hB.card ⟨φ, h1, h2, h3⟩ h4) hF
      · exact Or.inr (Or.inl ⟨T, h4, φ, h1, h2, h3⟩)
    -- the edges of the code which are missing in `F`
    set Miss : ℕ → Prop := fun p => ∃ x y, φ x < φ y ∧ p = 16 * φ x + φ y ∧
      Adj' T (φ x) (φ y) ∧ ¬ F.Adj x y with hMiss
    have hT : ∀ p, Miss p → T.testBit (32 + p) = true := by
      rintro p ⟨x, y, -, rfl, hxy, -⟩
      exact (adj'_iff.mp hxy).2
    have hm0 : ∀ p, Miss p → m.testBit p = true := by
      rintro p ⟨x, y, hlt, rfl, hxy, hn⟩
      exact hm x y hlt hxy hn
    have hprs : ∀ p, Miss p → p ∈ B.prs := by
      rintro p ⟨x, y, hlt, rfl, -, -⟩
      rw [hB.prs, mem_pairs (by omega)]
      have := h2 y
      omega
    -- removal of a missing edge
    have hstep : ∀ f, (∃ p ∈ B.prs, Miss p ∧ f p = true) →
        branch (descend P B fuel) T f B.prs m = true → Accepted F P.n P.L B := by
      intro f hex hbr
      obtain ⟨p, m', hp, hrec, hm'⟩ := branch_sound hT B.prs hm0 hex hbr
      have hpT := hT p hp
      obtain ⟨x, y, hlt, rfl, hxy, hn⟩ := hp
      have hx16 : φ x < 16 := (h2 x).trans_le (by omega)
      have hy16 : φ y < 16 := (h2 y).trans_le (by omega)
      have hflip : 16 * ((16 * φ x + φ y) % 16) + (16 * φ x + φ y) / 16 = 16 * φ y + φ x := by
        omega
      refine ih (T := cut T (16 * φ x + φ y)) (m := m') (fun a b hab => ?_)
        (fun a b hlt' hab hn' => ?_) hrec
      · have h4 := adj'_iff.mp (h3 a b hab)
        rw [adj'_iff]
        refine ⟨h4.1, ?_⟩
        rw [testBit_cut, h4.2]
        · intro h5
          refine hn ?_
          rw [← h1 (show φ a = φ x by omega), ← h1 (show φ b = φ y by omega)]
          exact hab
        · intro h5
          rw [hflip] at h5
          refine hn ?_
          rw [← h1 (show φ b = φ x by omega), ← h1 (show φ a = φ y by omega)]
          exact hab.symm
      · have ha16 : φ a < 16 := (h2 a).trans_le (by omega)
        rw [adj'_iff] at hab
        have hne : 16 * φ a + φ b ≠ 16 * φ x + φ y := by
          intro h5
          rw [h5] at hab
          have : (cut T (16 * φ x + φ y)).testBit (32 + (16 * φ x + φ y)) = false := by
            change (tag (T >>> 32 ^^^ _)).testBit _ = _
            rw [testBit_tag, Nat.testBit_xor, Nat.testBit_shiftRight, hpT]
            change (true ^^ (2 ^ (16 * φ x + φ y) ||| _).testBit _) = _
            rw [Nat.testBit_or, Nat.testBit_two_pow_self]
            simp
          rw [this] at hab
          simp at hab
        refine hm' _ ⟨a, b, hlt', rfl, ?_, hn'⟩ hne
        rw [adj'_iff]
        exact ⟨hab.1, by rw [← testBit_cut hne (by omega)]; exact hab.2⟩
    -- the sizes when a set of edges is present
    set E := edg T B.prs with hE
    have hEn : E.Nodup := nodup_edg (hB.prs ▸ nodup_pairs hB.le)
    have hEm : ∀ p, p ∈ E ↔ (p / 16 < p % 16 ∧ p % 16 < P.n) ∧ T.testBit (32 + p) = true :=
      fun p => by rw [hE, mem_edg, hB.prs, mem_pairs (by omega)]
    have hpres : ∀ f : ℕ → Bool, (¬ ∃ p ∈ B.prs, Miss p ∧ f p = true) →
        (E.toFinset.filter (fun p => f p = true)).card ≤ esz F ∧
        ∀ x, ((E.toFinset.filter (fun p => f p = true)).filter
          (fun p => inc (e x).val p = true)).card ≤ F.degree x := by
      intro f hno
      refine bounds_of_edges e (fun p hp => ?_) fun x y hlt hp => ?_
      · exact ((hEm p).mp (by simpa using (mem_filter.mp hp).1)).1
      · obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        rw [List.mem_toFinset, hEm] at hp1
        rw [he, he] at hlt hp1 hp2
        by_contra hn
        have hM : Miss (16 * φ x + φ y) :=
          ⟨x, y, hlt, rfl, adj'_iff.mpr ⟨(h2 y).trans_le (by omega), hp1.2⟩, hn⟩
        exact hno ⟨_, hprs _ hM, hM, hp2⟩
    obtain ⟨v, hv⟩ := F.exists_maximal_degree_vertex
    have hsize := hB.size (F.degree v) (fun x => hv ▸ F.degree_le_maxDegree x) ⟨v, rfl⟩
    have hvmax : ∀ x, F.degree x ≤ F.degree v := fun x => hv ▸ F.degree_le_maxDegree x
    have hanti := cap_anti hB.anti
    rcases hst : star B.c B.t B.s E P.n with _ | a
    · rw [hst] at h
      change (_ && _) = true at h
      rw [Bool.and_eq_true, Bool.or_eq_true] at h
      by_cases hex : ∃ p ∈ B.prs, Miss p ∧ (fun _ : ℕ => true) p = true
      · exact hstep _ hex h.2
      · rcases h.1 with hexc | hviol
        · refine Or.inr (Or.inr ⟨φ, h1, h2, fun x y hlt => ?_⟩)
          rw [← Nat.eq_of_beq_eq_true hexc]
          refine ⟨h3 x y, fun hxy => ?_⟩
          by_contra hn
          have hM : Miss (16 * φ x + φ y) := ⟨x, y, hlt, rfl, hxy, hn⟩
          exact hex ⟨_, hprs _ hM, hM, rfl⟩
        · obtain ⟨a, ha, hlt⟩ := viol_sound hviol
          obtain ⟨g1, g2⟩ := hpres _ hex
          have g3 := g2 (e.symm ⟨a, ha⟩)
          rw [degIn_eq a hEn] at hlt
          simp only [filter_true, Equiv.apply_symm_apply] at g1 g3
          rw [List.toFinset_card_of_nodup hEn] at g1
          have := hanti (g3.trans (hvmax _))
          omega
    · rw [hst] at h
      change branch (descend P B fuel) T (inc a) B.prs m = true at h
      by_cases hex : ∃ p ∈ B.prs, Miss p ∧ inc a p = true
      · exact hstep _ hex h
      · obtain ⟨ha, hlt⟩ := star_sound hst
        obtain ⟨g1, g2⟩ := hpres _ hex
        have g3 := g2 (e.symm ⟨a, ha⟩)
        rw [degIn_eq a hEn] at hlt
        simp only [filter_filter, Equiv.apply_symm_apply, and_self] at g3
        have := hanti (g3.trans (hvmax _))
        omega

lemma testBit_allMarks {t : ℕ} (h : t < 256) : allMarks.testBit t = true := by
  rw [allMarks, Nat.testBit_two_pow_sub_one]; simpa using h

theorem descend_all_sound {F : SimpleGraph V} {P : Par} {B : Bnd} (hB : Fits F P.n B)
    (hF : ¬ SelfPacks F) {fuel T : ℕ} (hT : InCode F P.n T)
    (h : descend P B fuel T allMarks = true) : Accepted F P.n P.L B := by
  obtain ⟨φ, h1, h2, h3⟩ := hT
  have := hB.le
  exact descend_sound hB hF fuel h1 h2 h3 (fun x y _ _ _ => testBit_allMarks (by
    have := h2 x; have := h2 y; omega)) h

/-- The descent succeeds for all codes in `Ms`. -/
def DescCert (n : ℕ) (L : List ℕ) (B : Bnd) (Ms : List ℕ) : Prop :=
  ∀ M ∈ Ms, ∃ los hs, descend ⟨n, los, hs, L⟩ B 60 M allMarks = true

lemma DescCert.sound {F : SimpleGraph V} {n : ℕ} {L Ms : List ℕ} {B : Bnd}
    (h : DescCert n L B Ms) (hB : Fits F n B) (hF : ¬ SelfPacks F)
    (hM : ∃ M ∈ Ms, InCode F n M) : Accepted F n L B := by
  obtain ⟨M, hM, hin⟩ := hM
  obtain ⟨los, hs, h⟩ := h M hM
  exact descend_all_sound (P := ⟨n, los, hs, L⟩) hB hF hin h

lemma descCert_of_descends {n : ℕ} {L los hs Ms : List ℕ} {B : Bnd}
    (h : descends ⟨n, los, hs, L⟩ B Ms = true) : DescCert n L B Ms := by
  induction Ms with
  | nil => simp [DescCert]
  | cons M Ms ih =>
    change ifb (descend _ B 60 M allMarks) (descends _ B Ms) false = true at h
    rw [ifb_and, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨⟨los, hs, h.1⟩, ih h.2⟩

/-- The descent succeeds for all codes obtained from `Ms` by adding vertex `i` with neighbours in
`ws`. -/
def ExtCert (n : ℕ) (L : List ℕ) (B : Bnd) (i : ℕ) (ws Ms : List ℕ) : Prop :=
  ∀ M ∈ Ms, ∀ w ∈ ws, ∃ los hs, descend ⟨n, los, hs, L⟩ B 60 (ins i w M) allMarks = true

lemma ExtCert.sound {F : SimpleGraph V} {n i : ℕ} {L ws Ms : List ℕ} {B : Bnd}
    (h : ExtCert n L B i ws Ms) (hB : Fits F n B) (hF : ¬ SelfPacks F)
    (hM : ∃ M ∈ Ms, ∃ w ∈ ws, InCode F n (ins i w M)) : Accepted F n L B := by
  obtain ⟨M, hM, w, hw, hin⟩ := hM
  obtain ⟨los, hs, h⟩ := h M hM w hw
  exact descend_all_sound (P := ⟨n, los, hs, L⟩) hB hF hin h

lemma extCert_of_exts {n i : ℕ} {L los hs ws Ms : List ℕ} {B : Bnd}
    (h : exts ⟨n, los, hs, L⟩ B i ws Ms = true) : ExtCert n L B i ws Ms := by
  induction Ms with
  | nil => simp [ExtCert]
  | cons M Ms ih =>
    have hws : ∀ ws' : List ℕ, (List.rec true (fun w _ ih => ifb (force (ins i w M) fun T =>
        descend ⟨n, los, hs, L⟩ B 60 T allMarks) ih false) ws' : Bool) = true → ∀ w ∈ ws',
        descend ⟨n, los, hs, L⟩ B 60 (ins i w M) allMarks = true := by
      intro ws'
      induction ws' with
      | nil => simp
      | cons w ws' ihw =>
        intro h
        change ifb (force _ _) _ _ = true at h
        rw [ifb_and, force_eq, Bool.and_eq_true] at h
        exact List.forall_mem_cons.mpr ⟨h.1, ihw h.2⟩
    change ifb _ (exts _ B i ws Ms) false = true at h
    rw [ifb_and, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨fun w hw => ⟨los, hs, hws ws h.1 w hw⟩, ih h.2⟩

end ZakSelfEmbedding
