import Conjectures.WidthSurfaceEar

/-!
# Adding a pair of loops at a vertex

The walk `W` from `h` to `h` becomes `W A B A⁻¹ B⁻¹`, where `A` and `B` are loops at `h` with new
interior vertices.
-/

namespace WidthSurface

open Relation

variable {X : Type*}

/-- A loop at `h` with new interior vertices. -/
structure Loop (W : List (X × X)) (h : X) (f : ℕ → X) (n : ℕ) : Prop extends Fresh W f n where
  three : 3 ≤ n
  zero : f 0 = h
  last : f n = h

/-- The new boundary walk. -/
def torus (W : List (X × X)) (f : ℕ → X) (m : ℕ) (g : ℕ → X) (n : ℕ) : List (X × X) :=
  W ++ (fw f m ++ (fw g n ++ (bw f m ++ bw g n)))

variable {W : List (X × X)} {f g : ℕ → X} {m n : ℕ} {h : X}

namespace Loop

theorem ne (hf : Loop W h f n) {i : ℕ} (h1 : 0 < i) (h2 : i < n) : f i ≠ h := by
  intro e
  have := hf.inj h2.le (Nat.zero_le n) h1 h2 (e.trans hf.zero.symm)
  omega

theorem eq (hf : Loop W h f n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (e : f i = f j) :
    i = j ∨ (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0) := by
  by_cases c : 0 < i ∧ i < n
  · exact .inl (hf.inj hi hj c.1 c.2 e)
  by_cases c' : 0 < j ∧ j < n
  · exact .inl (hf.inj hj hi c'.1 c'.2 e.symm).symm
  omega

theorem dart_new (hW : Ring W) (hf : Loop W h f n) {i : ℕ} (hi : i < n) :
    (f i, f (i + 1)) ∉ W ∧ (f (i + 1), f i) ∉ W := by
  have := hf.three
  by_cases c : 0 < i
  · exact ⟨hf.new c hi, fun h => hf.new c hi (hW.symm h)⟩
  · exact ⟨fun h => hf.new (i := i + 1) (by omega) (by omega) (hW.symm h),
      hf.new (by omega) (by omega)⟩

theorem nodup (hf : Loop W h f n) : (fw f n ++ bw f n).Nodup := by
  have h3 := hf.three
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have := hf.eq (by omega) (by omega) (congrArg Prod.fst e)
    omega
  · rw [bw, List.nodup_reverse, fw, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have := hf.eq (by omega) (by omega) (congrArg Prod.snd e)
    omega
  · rintro d hd e he rfl
    obtain ⟨i, hi, rfl⟩ := mem_fw.1 hd
    obtain ⟨j, hj, e⟩ := mem_bw.1 he
    have a := hf.eq (by omega) (by omega) (congrArg Prod.fst e)
    have b := hf.eq (by omega) (by omega) (congrArg Prod.snd e)
    omega

/-- Every directed edge of a loop has an interior end. -/
theorem interior (hf : Loop W h f n) {d : X × X} (hd : d ∈ fw f n ++ bw f n) :
    ∃ i, 0 < i ∧ i < n ∧ (d.1 = f i ∨ d.2 = f i) := by
  have := hf.three
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨i, hi, rfl⟩ := mem_fw.1 hd
    by_cases c : 0 < i
    · exact ⟨i, c, hi, .inl rfl⟩
    · exact ⟨i + 1, by omega, by omega, .inr rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_bw.1 hd
    by_cases c : 0 < i
    · exact ⟨i, c, hi, .inr rfl⟩
    · exact ⟨i + 1, by omega, by omega, .inl rfl⟩

end Loop

theorem mem_torus {d : X × X} : d ∈ torus W f m g n ↔ d ∈ W ∨
    ((∃ i < m, d = (f i, f (i + 1))) ∨ (∃ i < m, d = (f (i + 1), f i))) ∨
    (∃ i < n, d = (g i, g (i + 1))) ∨ (∃ i < n, d = (g (i + 1), g i)) := by
  have aux : ∀ {P A B C D : Prop}, (P ∨ A ∨ B ∨ C ∨ D) ↔ (P ∨ (A ∨ C) ∨ B ∨ D) := by tauto
  simp only [torus, List.mem_append, mem_fw, mem_bw]
  exact aux

theorem length_torus : (torus W f m g n).length = W.length + 2 * m + 2 * n := by
  simp only [torus, List.length_append, length_fw, length_bw]
  omega

/-- The ends of the old walk, or the ends that the new one has if the old one is empty. -/
def Ends (W : List (X × X)) (h : X) (f g : ℕ → X) (x y : X) : Prop :=
  (W.head? = some (h, y) ∧ W.getLast? = some (x, h)) ∨ (W = [] ∧ x = g 1 ∧ y = f 1)

private theorem aux1 {N A B C D a b c d e : Prop} :
    ((N ∨ (A ∨ (C ∨ (B ∨ D ∨ c) ∨ b) ∨ a) ∨ d) ∨ e) ↔
      (N ∨ (A ∨ B) ∨ (C ∨ D) ∨ a ∨ b ∨ c ∨ d ∨ e) := by tauto

private theorem aux2 {A B C D a b c e : Prop} : ((A ∨ (C ∨ (B ∨ D ∨ c) ∨ b) ∨ a) ∨ e) ↔
    (False ∨ (A ∨ B) ∨ (C ∨ D) ∨ a ∨ b ∨ c ∨ e ∨ e) := by tauto

theorem cyc_torus {x y : X} (hm : 0 < m) (hn : 0 < n) (f0 : f 0 = h) (fm : f m = h) (g0 : g 0 = h)
    (gn : g n = h) (hx : Ends W h f g x y) {d e : X × X} : Cyc (torus W f m g n) d e ↔ Next W d e ∨
    ((∃ i, i + 1 < m ∧ d = (f i, f (i + 1)) ∧ e = (f (i + 1), f (i + 2))) ∨
      (∃ i, i + 1 < m ∧ d = (f (i + 2), f (i + 1)) ∧ e = (f (i + 1), f i))) ∨
    ((∃ i, i + 1 < n ∧ d = (g i, g (i + 1)) ∧ e = (g (i + 1), g (i + 2))) ∨
      (∃ i, i + 1 < n ∧ d = (g (i + 2), g (i + 1)) ∧ e = (g (i + 1), g i))) ∨
    (d = (f (m - 1), h) ∧ e = (h, g 1)) ∨ (d = (g (n - 1), h) ∧ e = (h, f (m - 1))) ∨
    (d = (f 1, h) ∧ e = (h, g (n - 1))) ∨ (d = (x, h) ∧ e = (h, f 1)) ∨
    (d = (g 1, h) ∧ e = (h, y)) := by
  unfold Cyc torus
  rcases hx with ⟨h1, h2⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [next_append, next_fw, next_bw, List.head?_append, List.getLast?_append,
      head_fw f hm, last_fw f hm, head_bw f hm, last_bw f hm, head_fw g hn, last_fw g hn,
      head_bw g hn, last_bw g hn, h1, h2, Option.or_some, Option.some.injEq, Option.getD_some,
      f0, fm, g0, gn]
    simp only [eq_comm (b := d), eq_comm (b := e)]
    exact aux1
  · simp only [next_append, next_fw, next_bw, List.head?_append, List.getLast?_append,
      head_fw f hm, last_fw f hm, head_bw f hm, last_bw f hm, head_fw g hn, last_fw g hn,
      head_bw g hn, last_bw g hn, Option.or_some, Option.some.injEq, Option.getD_some,
      List.nil_append, f0, fm, g0, gn]
    simp only [eq_comm (b := d), eq_comm (b := e)]
    exact aux2

theorem Ring.torus (hW : Ring W) (hf : Loop W h f m) (hg : Loop W h g n)
    (fg : ∀ {i j}, 0 < i → i < m → 0 < j → j < n → f i ≠ g j) {x y : X}
    (hx : Ends W h f g x y) : Ring (torus W f m g n) := by
  have m3 := hf.three
  have n3 := hg.three
  have new := @cyc_torus X W f g m n h x y (by omega) (by omega) hf.zero hf.last hg.zero hg.last hx
  have fx : ∀ {i b}, 0 < i → i < m → (h, b) ∈ W → b ≠ f i :=
    fun h1 h2 hb e => hf.new h1 h2 (e ▸ hW.symm hb)
  have gx : ∀ {i b}, 0 < i → i < n → (h, b) ∈ W → b ≠ g i :=
    fun h1 h2 hb e => hg.new h1 h2 (e ▸ hW.symm hb)
  have hxy : ((x, h) ∈ W ∧ (h, y) ∈ W) ∨ (x = g 1 ∧ y = f 1) := by
    rcases hx with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
    · exact .inl ⟨List.mem_of_getLast? h2, List.mem_of_head? h1⟩
    · exact .inr ⟨h1, h2⟩
  have fg' : ∀ {i j}, 0 < i → i < m → j ≤ n → f i ≠ g j := by
    intro i j h1 h2 h3
    by_cases c : 0 < j ∧ j < n
    · exact fg h1 h2 c.1 c.2
    · rcases (by omega : j = 0 ∨ j = n) with e | e
      · rw [e, hg.zero]; exact hf.ne h1 h2
      · rw [e, hg.last]; exact hf.ne h1 h2
  -- the corners at the base point
  have s1 : Cyc (WidthSurface.torus W f m g n) (g 1, h) (h, y) := new.2 (by simp)
  have s2 : Cyc (WidthSurface.torus W f m g n) (f (m - 1), h) (h, g 1) := new.2 (by simp)
  have s3 : Cyc (WidthSurface.torus W f m g n) (g (n - 1), h) (h, f (m - 1)) := new.2 (by simp)
  have s4 : Cyc (WidthSurface.torus W f m g n) (f 1, h) (h, g (n - 1)) := new.2 (by simp)
  have s5 : Cyc (WidthSurface.torus W f m g n) (x, h) (h, f 1) := new.2 (by simp)
  let R : X → X → Prop := fun b a => Cyc (WidthSurface.torus W f m g n) (a, h) (h, b)
  have t1 : ReflTransGen R y (g 1) := .single s1
  have t2 : ReflTransGen R y (f (m - 1)) := t1.tail s2
  have t3 : ReflTransGen R y (g (n - 1)) := t2.tail s3
  have t4 : ReflTransGen R y (f 1) := t3.tail s4
  have t5 : ReflTransGen R y x := t4.tail s5
  have sub : ∀ {v b a}, Cyc W (a, v) (v, b) →
      ReflTransGen (fun b a => Cyc (WidthSurface.torus W f m g n) (a, v) (v, b)) b a := by
    intro v b a hc
    rcases hc with hc | ⟨h1, h2⟩
    · exact .single (new.2 (.inl hc))
    · rcases hx with ⟨h3, h4⟩ | ⟨rfl, _⟩
      · rw [h3] at h2; rw [h4] at h1; cases h1; cases h2
        exact t5
      · cases h1
  have lift : ∀ {v b c}, (v, b) ∈ W → (v, c) ∈ W →
      ReflTransGen (fun b a => Cyc (WidthSurface.torus W f m g n) (a, v) (v, b)) b c := by
    intro v b c hb hc
    have := hW.link hb hc
    induction this with
    | refl => exact .refl
    | tail _ h ih => exact (ih h.mem.2).trans (sub h)
  have u5 : ReflTransGen R x y := by
    rcases hxy with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · exact lift (hW.symm h1) h2
    · exact ((ReflTransGen.single (r := R) s2).tail s3).tail s4
  have u4 : ReflTransGen R (f 1) y := .head s5 u5
  have u3 : ReflTransGen R (g (n - 1)) y := .head s4 u4
  have u2 : ReflTransGen R (f (m - 1)) y := .head s3 u3
  have u1 : ReflTransGen R (g 1) y := .head s2 u2
  constructor
  · have hp : (WidthSurface.torus W f m g n).Perm
        (W ++ ((fw f m ++ bw f m) ++ (fw g n ++ bw g n))) := by
      classical
      rw [List.perm_iff_count]
      intro d
      simp only [WidthSurface.torus, List.count_append]
      omega
    rw [hp.nodup_iff, List.nodup_append, List.nodup_append]
    refine ⟨hW.nodup, ⟨hf.nodup, hg.nodup, ?_⟩, ?_⟩
    · rintro d hd e he rfl
      obtain ⟨i, i0, i1, hi⟩ := hf.interior hd
      have : ∃ j ≤ n, ∃ l ≤ n, d.1 = g j ∧ d.2 = g l := by
        rcases List.mem_append.1 he with he | he
        · obtain ⟨j, hj, rfl⟩ := mem_fw.1 he
          exact ⟨j, by omega, j + 1, by omega, rfl, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := mem_bw.1 he
          exact ⟨j + 1, by omega, j, by omega, rfl, rfl⟩
      obtain ⟨j, hj, l, hl, e1, e2⟩ := this
      rcases hi with hi | hi
      · exact fg' i0 i1 hj (hi.symm.trans e1)
      · exact fg' i0 i1 hl (hi.symm.trans e2)
    · rintro d hd e he rfl
      simp only [List.mem_append, mem_fw, mem_bw] at he
      rcases he with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact (hf.dart_new hW hi).1 hd
      · exact (hf.dart_new hW hi).2 hd
      · exact (hg.dart_new hW hi).1 hd
      · exact (hg.dart_new hW hi).2 hd
  · intro a b hd
    rw [mem_torus] at hd ⊢
    rcases hd with hd | (⟨i, hi, hd⟩ | ⟨i, hi, hd⟩) | ⟨i, hi, hd⟩ | ⟨i, hi, hd⟩
    · exact .inl (hW.symm hd)
    all_goals cases hd
    · exact .inr (.inl (.inr ⟨i, hi, rfl⟩))
    · exact .inr (.inl (.inl ⟨i, hi, rfl⟩))
    · exact .inr (.inr (.inr ⟨i, hi, rfl⟩))
    · exact .inr (.inr (.inl ⟨i, hi, rfl⟩))
  · intro a b hd
    rcases mem_torus.1 hd with hd | (⟨i, hi, hd⟩ | ⟨i, hi, hd⟩) | ⟨i, hi, hd⟩ | ⟨i, hi, hd⟩
    · exact hW.irrefl hd
    all_goals cases hd; intro e
    · have := hf.eq (by omega) (by omega) e; omega
    · have := hf.eq (by omega) (by omega) e; omega
    · have := hg.eq (by omega) (by omega) e; omega
    · have := hg.eq (by omega) (by omega) e; omega
  · intro d e hc
    rcases new.1 hc with hc | (⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩) |
      (⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact hW.chain (.inl hc)
    all_goals rfl
  · intro a v b hc
    rcases new.1 hc with hc | (⟨i, hi, e, e'⟩ | ⟨i, hi, e, e'⟩) |
      (⟨i, hi, e, e'⟩ | ⟨i, hi, e, e'⟩) | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact hW.norev (.inl hc)
    all_goals cases e; cases e'
    · intro e; have := hf.eq (by omega) (by omega) e; omega
    · intro e; have := hf.eq (by omega) (by omega) e; omega
    · intro e; have := hg.eq (by omega) (by omega) e; omega
    · intro e; have := hg.eq (by omega) (by omega) e; omega
    · exact fg' (by omega) (by omega) (by omega)
    · exact (fg' (by omega) (by omega) (by omega)).symm
    · exact fg' (by omega) (by omega) (by omega)
    · rcases hxy with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
      · exact fx (by omega) (by omega) (hW.symm h1)
      · exact (fg' (by omega) (by omega) (by omega)).symm
    · rcases hxy with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
      · exact (gx (by omega) (by omega) h2).symm
      · exact (fg' (by omega) (by omega) (by omega)).symm
  · intro v b c hb hc
    by_cases e0 : v = h
    · subst e0
      have key : ∀ {b}, (v, b) ∈ WidthSurface.torus W f m g n →
          ReflTransGen R b y ∧ ReflTransGen R y b := by
        intro b hb
        rcases mem_torus.1 hb with hb | (⟨i, hi, e⟩ | ⟨i, hi, e⟩) | ⟨i, hi, e⟩ | ⟨i, hi, e⟩
        · rcases hxy with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
          · exact ⟨lift hb h2, lift h2 hb⟩
          · rcases hx with ⟨h3, h4⟩ | ⟨rfl, _⟩
            · exact ⟨lift hb (List.mem_of_head? h3), lift (List.mem_of_head? h3) hb⟩
            · cases hb
        · have := hf.eq (by omega) (by omega) (hf.zero.trans (congrArg Prod.fst e))
          obtain rfl : i = 0 := by omega
          obtain rfl : b = f 1 := congrArg Prod.snd e
          exact ⟨u4, t4⟩
        · have := hf.eq (by omega) (by omega) (hf.zero.trans (congrArg Prod.fst e))
          obtain rfl : i = m - 1 := by omega
          obtain rfl : b = f (m - 1) := congrArg Prod.snd e
          exact ⟨u2, t2⟩
        · have := hg.eq (by omega) (by omega) (hg.zero.trans (congrArg Prod.fst e))
          obtain rfl : i = 0 := by omega
          obtain rfl : b = g 1 := congrArg Prod.snd e
          exact ⟨u1, t1⟩
        · have := hg.eq (by omega) (by omega) (hg.zero.trans (congrArg Prod.fst e))
          obtain rfl : i = n - 1 := by omega
          obtain rfl : b = g (n - 1) := congrArg Prod.snd e
          exact ⟨u3, t3⟩
      exact (key hb).1.trans (key hc).2
    -- an interior vertex of a new loop
    have inner : ∀ {F : ℕ → X} {l : ℕ}, Loop W h F l →
        (∀ {i}, i + 1 < l → Cyc (WidthSurface.torus W f m g n) (F i, F (i + 1))
          (F (i + 1), F (i + 2)) ∧ Cyc (WidthSurface.torus W f m g n) (F (i + 2), F (i + 1))
          (F (i + 1), F i)) →
        (∀ {i b}, 0 < i → i < l → (F i, b) ∈ WidthSurface.torus W f m g n →
          b = F (i + 1) ∨ b = F (i - 1)) → (∃ i, 0 < i ∧ i < l ∧ v = F i) →
        ReflTransGen (fun b a => Cyc (WidthSurface.torus W f m g n) (a, v) (v, b)) b c := by
      rintro F l hF h1 h2 ⟨i, i0, i1, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨a1, a2⟩ := h1 i1
      have b1 := h2 i0 i1 hb
      have c1 := h2 i0 i1 hc
      rw [Nat.add_sub_cancel] at b1 c1
      rcases b1 with rfl | rfl <;> rcases c1 with rfl | rfl
      · exact .refl
      · exact .single a1
      · exact .single a2
      · exact .refl
    by_cases ef : ∃ i, 0 < i ∧ i < m ∧ v = f i
    · refine inner hf (fun {i} hi => ⟨new.2 (.inr (.inl (.inl ⟨i, hi, rfl, rfl⟩))),
        new.2 (.inr (.inl (.inr ⟨i, hi, rfl, rfl⟩)))⟩) (fun {i b} i0 i1 hd => ?_) ef
      rcases mem_torus.1 hd with hd | (⟨j, hj, e⟩ | ⟨j, hj, e⟩) | ⟨j, hj, e⟩ | ⟨j, hj, e⟩
      · exact absurd hd (hf.new i0 i1)
      · have := hf.inj (by omega) (by omega) i0 i1 (congrArg Prod.fst e)
        subst this; exact .inl (congrArg Prod.snd e)
      · have := hf.inj (by omega) (by omega) i0 i1 (congrArg Prod.fst e)
        subst this; exact .inr (congrArg Prod.snd e)
      · exact absurd (congrArg Prod.fst e) (fg' i0 i1 (by omega))
      · exact absurd (congrArg Prod.fst e) (fg' i0 i1 (by omega))
    by_cases eg : ∃ i, 0 < i ∧ i < n ∧ v = g i
    · have gf : ∀ {i j}, 0 < i → i < n → j ≤ m → g i ≠ f j := by
        intro i j h1 h2 h3 e
        by_cases c : 0 < j ∧ j < m
        · exact fg c.1 c.2 h1 h2 e.symm
        · rcases (by omega : j = 0 ∨ j = m) with e' | e'
          · rw [e', hf.zero] at e; exact hg.ne h1 h2 e
          · rw [e', hf.last] at e; exact hg.ne h1 h2 e
      refine inner hg (fun {i} hi => ⟨new.2 (.inr (.inr (.inl (.inl ⟨i, hi, rfl, rfl⟩)))),
        new.2 (.inr (.inr (.inl (.inr ⟨i, hi, rfl, rfl⟩))))⟩) (fun {i b} i0 i1 hd => ?_) eg
      rcases mem_torus.1 hd with hd | (⟨j, hj, e⟩ | ⟨j, hj, e⟩) | ⟨j, hj, e⟩ | ⟨j, hj, e⟩
      · exact absurd hd (hg.new i0 i1)
      · exact absurd (congrArg Prod.fst e) (gf i0 i1 (by omega))
      · exact absurd (congrArg Prod.fst e) (gf i0 i1 (by omega))
      · have := hg.inj (by omega) (by omega) i0 i1 (congrArg Prod.fst e)
        subst this; exact .inl (congrArg Prod.snd e)
      · have := hg.inj (by omega) (by omega) i0 i1 (congrArg Prod.fst e)
        subst this; exact .inr (congrArg Prod.snd e)
    · have od : ∀ {b}, (v, b) ∈ WidthSurface.torus W f m g n → (v, b) ∈ W := by
        have no : ∀ {F : ℕ → X} {l : ℕ}, Loop W h F l → (¬ ∃ i, 0 < i ∧ i < l ∧ v = F i) →
            ∀ {j}, j ≤ l → v ≠ F j := by
          intro F l hF h1 j hj e
          by_cases c : 0 < j ∧ j < l
          · exact h1 ⟨j, c.1, c.2, e⟩
          · rcases (by omega : j = 0 ∨ j = l) with e' | e'
            · rw [e', hF.zero] at e; exact e0 e
            · rw [e', hF.last] at e; exact e0 e
        intro b hd
        rcases mem_torus.1 hd with hd | (⟨j, hj, e⟩ | ⟨j, hj, e⟩) | ⟨j, hj, e⟩ | ⟨j, hj, e⟩
        · exact hd
        · exact absurd (congrArg Prod.fst e) (no hf ef (by omega))
        · exact absurd (congrArg Prod.fst e) (no hf ef (by omega))
        · exact absurd (congrArg Prod.fst e) (no hg eg (by omega))
        · exact absurd (congrArg Prod.fst e) (no hg eg (by omega))
      exact lift (od hb) (od hc)

end WidthSurface
