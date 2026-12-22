import Conjectures.WidthSurfaceWord

/-!
# Adding a pair of paths between two vertices

The first path is a single edge and the second one has new interior vertices. The walk
`u X a Z u` becomes `u P a Z u a P⁻¹ u X a u`.
-/

namespace WidthSurface

open Relation

variable {X : Type*}

/-- A path from `u` to `a` with new interior vertices. -/
structure Fresh (W : List (X × X)) (f : ℕ → X) (n : ℕ) : Prop where
  two : 2 ≤ n
  inj : ∀ {i j}, i ≤ n → j ≤ n → 0 < i → i < n → f i = f j → i = j
  new : ∀ {i b}, 0 < i → i < n → (f i, b) ∉ W

/-- The new boundary walk. -/
def ear (A B : List (X × X)) (f : ℕ → X) (n : ℕ) : List (X × X) :=
  fw f n ++ (B ++ ((f 0, f n) :: (bw f n ++ (A ++ [(f n, f 0)]))))

variable {A B : List (X × X)} {f : ℕ → X} {n : ℕ}

private theorem aux {F b p G a q : Prop} :
    (F ∨ b ∨ p ∨ G ∨ a ∨ q) ↔ ((a ∨ b) ∨ F ∨ G ∨ p ∨ q) := by
  tauto

private theorem aux' {F G P Q a b c d e g : Prop} :
    ((F ∨ (Q ∨ (((G ∨ (P ∨ e) ∨ d) ∨ c) ∨ b)) ∨ a) ∨ g) ↔
      ((P ∨ Q) ∨ F ∨ G ∨ a ∨ b ∨ c ∨ d ∨ e ∨ g) := by
  tauto

theorem mem_ear {d : X × X} : d ∈ ear A B f n ↔ d ∈ A ++ B ∨ (∃ i < n, d = (f i, f (i + 1))) ∨
    (∃ i < n, d = (f (i + 1), f i)) ∨ d = (f 0, f n) ∨ d = (f n, f 0) := by
  simp only [ear, List.mem_append, List.mem_cons, mem_fw, mem_bw, List.not_mem_nil, or_false]
  exact aux

theorem length_ear : (ear A B f n).length = (A ++ B).length + 2 * n + 2 := by
  simp only [ear, List.length_append, List.length_cons, length_fw, length_bw, List.length_nil]
  omega

theorem cyc_ear {x y s t : X} (hn : 0 < n) (h1 : A.head? = some (f 0, y))
    (h2 : A.getLast? = some (s, f n)) (h3 : B.head? = some (f n, t))
    (h4 : B.getLast? = some (x, f 0)) {d e : X × X} : Cyc (ear A B f n) d e ↔
    (Next A d e ∨ Next B d e) ∨
    (∃ i, i + 1 < n ∧ d = (f i, f (i + 1)) ∧ e = (f (i + 1), f (i + 2))) ∨
    (∃ i, i + 1 < n ∧ d = (f (i + 2), f (i + 1)) ∧ e = (f (i + 1), f i)) ∨
    (d = (f (n - 1), f n) ∧ e = (f n, t)) ∨ (d = (x, f 0) ∧ e = (f 0, f n)) ∨
    (d = (f 0, f n) ∧ e = (f n, f (n - 1))) ∨ (d = (f 1, f 0) ∧ e = (f 0, y)) ∨
    (d = (s, f n) ∧ e = (f n, f 0)) ∨ (d = (f n, f 0) ∧ e = (f 0, f 1)) := by
  have c : ∀ (z : X × X) l, z :: l = [z] ++ l := fun _ _ => rfl
  unfold Cyc ear
  rw [c (f 0, f n)]
  simp only [next_append, next_fw, next_bw, List.head?_append, List.getLast?_append, head_fw f hn,
    last_fw f hn, head_bw f hn, last_bw f hn, h1, h2, h3, h4, List.head?_cons,
    List.getLast?_singleton, Option.or_some, Option.some.injEq, Next, false_or, Option.getD_some]
  simp only [eq_comm (b := d), eq_comm (b := e)]
  exact aux'

theorem cyc_old {x y s t u a : X} (h1 : A.head? = some (u, y))
    (h2 : A.getLast? = some (s, a)) (h3 : B.head? = some (a, t))
    (h4 : B.getLast? = some (x, u)) {d e : X × X} : Cyc (A ++ B) d e ↔
    (Next A d e ∨ Next B d e) ∨ (d = (s, a) ∧ e = (a, t)) ∨ (d = (x, u) ∧ e = (u, y)) := by
  unfold Cyc
  simp only [next_append, List.head?_append, List.getLast?_append, h1, h2, h3, h4,
    Option.some.injEq, Option.some_or]
  simp only [eq_comm (b := d), eq_comm (b := e)]
  tauto

theorem Ring.ear (hW : Ring (A ++ B)) (hf : Fresh (A ++ B) f n) (hne : f 0 ≠ f n)
    (hua : (f 0, f n) ∉ A ++ B) {x y s t : X} (h1 : A.head? = some (f 0, y))
    (h2 : A.getLast? = some (s, f n)) (h3 : B.head? = some (f n, t))
    (h4 : B.getLast? = some (x, f 0)) : Ring (ear A B f n) := by
  have hn := hf.two
  have old := @cyc_old X A B x y s t (f 0) (f n) h1 h2 h3 h4
  have new := @cyc_ear X A B f n x y s t (by omega) h1 h2 h3 h4
  have hau : (f n, f 0) ∉ A ++ B := fun h => hua (hW.symm h)
  have mx : (x, f 0) ∈ A ++ B := List.mem_append_right _ (List.mem_of_getLast? h4)
  have my : (f 0, y) ∈ A ++ B := List.mem_append_left _ (List.mem_of_head? h1)
  have ms : (s, f n) ∈ A ++ B := List.mem_append_left _ (List.mem_of_getLast? h2)
  have mt : (f n, t) ∈ A ++ B := List.mem_append_right _ (List.mem_of_head? h3)
  -- interior vertices are new
  have fr : ∀ {i b}, 0 < i → i < n → (f i, b) ∉ A ++ B ∧ (b, f i) ∉ A ++ B :=
    fun h h' => ⟨hf.new h h', fun h2 => hf.new h h' (hW.symm h2)⟩
  have fi : ∀ {i j}, i ≤ n → j ≤ n → f i = f j → i = j := by
    intro i j hi hj h
    by_cases c : 0 < i ∧ i < n
    · exact hf.inj hi hj c.1 c.2 h
    by_cases c' : 0 < j ∧ j < n
    · exact (hf.inj hj hi c'.1 c'.2 h.symm).symm
    rcases (by omega : i = 0 ∨ i = n) with e | e <;>
      rcases (by omega : j = 0 ∨ j = n) with e' | e' <;> rw [e, e'] at h ⊢
    · exact absurd h hne
    · exact absurd h.symm hne
  have np : ∀ {i}, i < n → (f i, f (i + 1)) ∉ A ++ B ∧ (f (i + 1), f i) ∉ A ++ B := by
    intro i hi
    by_cases c : 0 < i
    · exact ⟨(fr c hi).1, (fr c hi).2⟩
    · have := fr (i := i + 1) (b := f i) (by omega) (by omega)
      exact ⟨this.2, this.1⟩
  -- the old walk is a sub-relation up to a detour at the two cuts
  have sub : ∀ {v b a}, Cyc (A ++ B) (a, v) (v, b) →
      ReflTransGen (fun b a => Cyc (WidthSurface.ear A B f n) (a, v) (v, b)) b a := by
    intro v b a h
    rcases old.1 h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .single (new.2 (.inl h))
    · cases h; cases h'
      exact .head (b := f (n - 1)) (new.2 (by simp)) (.head (b := f 0) (new.2 (by simp)) (.single (new.2 (by simp))))
    · cases h; cases h'
      exact .head (b := f 1) (new.2 (by simp))
        (.head (b := f n) (new.2 (by simp)) (.single (new.2 (by simp))))
  have lift : ∀ {v b c}, (v, b) ∈ A ++ B → (v, c) ∈ A ++ B →
      ReflTransGen (fun b a => Cyc (WidthSurface.ear A B f n) (a, v) (v, b)) b c := by
    intro v b c hb hc
    have := hW.link hb hc
    induction this with
    | refl => exact .refl
    | tail _ h ih => exact (ih h.mem.2).trans (sub h)
  constructor
  · -- distinct entries
    have hp : (WidthSurface.ear A B f n).Perm
        ((A ++ B) ++ (fw f n ++ (bw f n ++ [(f 0, f n), (f n, f 0)]))) := by
      classical
      rw [List.perm_iff_count]
      intro d
      simp only [WidthSurface.ear, List.count_append, List.count_cons, List.count_nil]
      omega
    rw [hp.nodup_iff, List.nodup_append]
    refine ⟨hW.nodup, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · refine List.Nodup.map_on ?_ List.nodup_range
        intro i hi j hj h
        rw [List.mem_range] at hi hj
        exact fi (by omega) (by omega) (congrArg Prod.fst h)
      · rw [bw, List.nodup_reverse, fw, List.map_map]
        refine List.Nodup.map_on ?_ List.nodup_range
        intro i hi j hj h
        rw [List.mem_range] at hi hj
        exact fi (by omega) (by omega) (congrArg Prod.snd h)
      · simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        exact fun h => hne h.1
      · rintro d hd e he rfl
        obtain ⟨i, hi, rfl⟩ := mem_bw.1 hd
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
        rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
        · have := fi (by omega) (by omega) h; omega
        · have := fi (by omega) (by omega) h
          have := fi (by omega) (by omega) h'; omega
      · rintro d hd e he rfl
        obtain ⟨i, hi, rfl⟩ := mem_fw.1 hd
        rcases List.mem_append.1 he with he | he
        · obtain ⟨j, hj, e⟩ := mem_bw.1 he
          have a := fi (by omega) (by omega) (congrArg Prod.fst e)
          have b := fi (by omega) (by omega) (congrArg Prod.snd e)
          omega
        · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
          rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
          · have := fi (by omega) (by omega) h
            have := fi (by omega) (by omega) h'; omega
          · have := fi (by omega) (by omega) h; omega
    · rintro d hd e he rfl
      simp only [List.mem_append, mem_fw, mem_bw, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl
      · exact (np hi).1 hd
      · exact (np hi).2 hd
      · exact hua hd
      · exact hau hd
  · intro a b h
    rw [mem_ear] at h ⊢
    rcases h with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h | h
    · exact .inl (hW.symm h)
    all_goals cases h
    · exact .inr (.inr (.inl ⟨i, hi, rfl⟩))
    · exact .inr (.inl ⟨i, hi, rfl⟩)
    · simp
    · simp
  · intro a b h
    rcases mem_ear.1 h with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h | h
    · exact hW.irrefl h
    all_goals cases h
    · intro h; have := fi (by omega) (by omega) h; omega
    · intro h; have := fi (by omega) (by omega) h; omega
    · exact hne
    · exact hne.symm
  · intro d e h
    rcases new.1 h with h | ⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hW.chain (old.2 (.inl h))
    all_goals rfl
  · intro a v b h
    rcases new.1 h with h | ⟨i, hi, h, h'⟩ | ⟨i, hi, h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ |
      ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hW.norev (old.2 (.inl h))
    all_goals cases h; cases h'
    · intro h; have := fi (by omega) (by omega) h; omega
    · intro h; have := fi (by omega) (by omega) h; omega
    · intro h; exact (fr (i := n - 1) (by omega) (by omega)).2 (h ▸ mt)
    · intro h; exact hau (h ▸ mx)
    · intro h; have := fi (by omega) (by omega) h; omega
    · intro h; exact (fr (i := 1) (by omega) (by omega)).2 (h ▸ my)
    · intro h; exact hua (h ▸ ms)
    · intro h; have := fi (by omega) (by omega) h; omega
  · -- a single cycle at every vertex
    have atu : ∀ {b}, (f 0, b) ∈ WidthSurface.ear A B f n →
        ReflTransGen (fun b a => Cyc (WidthSurface.ear A B f n) (a, f 0) (f 0, b)) b y ∧
        ReflTransGen (fun b a => Cyc (WidthSurface.ear A B f n) (a, f 0) (f 0, b)) y b := by
      intro b h
      have s1 : Cyc (WidthSurface.ear A B f n) (f 1, f 0) (f 0, y) := new.2 (by simp)
      have s2 : Cyc (WidthSurface.ear A B f n) (f n, f 0) (f 0, f 1) := new.2 (by simp)
      have s3 : Cyc (WidthSurface.ear A B f n) (x, f 0) (f 0, f n) := new.2 (by simp)
      have s4 := lift (hW.symm mx) my
      rcases mem_ear.1 h with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h | h
      · exact ⟨lift h my, lift my h⟩
      · have e := fi (by omega) (by omega) (congrArg Prod.fst h)
        subst e
        obtain rfl : b = f 1 := congrArg Prod.snd h
        exact ⟨.head s2 (.head s3 s4), .single s1⟩
      · have e := fi (by omega) (by omega) (congrArg Prod.fst h); omega
      · obtain rfl : b = f n := congrArg Prod.snd h
        exact ⟨.head s3 s4, .head s1 (.single s2)⟩
      · exact absurd (congrArg Prod.fst h) hne
    have ata : ∀ {b}, (f n, b) ∈ WidthSurface.ear A B f n →
        ReflTransGen (fun b a => Cyc (WidthSurface.ear A B f n) (a, f n) (f n, b)) b t ∧
        ReflTransGen (fun b a => Cyc (WidthSurface.ear A B f n) (a, f n) (f n, b)) t b := by
      intro b h
      have s1 : Cyc (WidthSurface.ear A B f n) (f (n - 1), f n) (f n, t) := new.2 (by simp)
      have s2 : Cyc (WidthSurface.ear A B f n) (f 0, f n) (f n, f (n - 1)) := new.2 (by simp)
      have s3 : Cyc (WidthSurface.ear A B f n) (s, f n) (f n, f 0) := new.2 (by simp)
      have s4 := lift (hW.symm ms) mt
      rcases mem_ear.1 h with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h | h
      · exact ⟨lift h mt, lift mt h⟩
      · have e := fi (by omega) (by omega) (congrArg Prod.fst h); omega
      · have e := fi (by omega) (by omega) (congrArg Prod.fst h)
        obtain rfl : b = f (n - 1) := by
          have h2 : b = f i := congrArg Prod.snd h
          rw [h2]; congr 1; omega
        exact ⟨.head s2 (.head s3 s4), .single s1⟩
      · exact absurd (congrArg Prod.fst h).symm hne
      · obtain rfl : b = f 0 := congrArg Prod.snd h
        exact ⟨.head s3 s4, .head s1 (.single s2)⟩
    intro v b c hb hc
    by_cases e0 : v = f 0
    · subst e0; exact (atu hb).1.trans (atu hc).2
    by_cases en : v = f n
    · subst en; exact (ata hb).1.trans (ata hc).2
    by_cases ei : ∃ i, 0 < i ∧ i < n ∧ v = f i
    · obtain ⟨i, i0, i1, rfl⟩ := ei
      have nb : ∀ {b}, (f i, b) ∈ WidthSurface.ear A B f n → b = f (i + 1) ∨ b = f (i - 1) := by
        intro b h
        rcases mem_ear.1 h with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | h | h
        · exact absurd h (fr i0 i1).1
        · have := fi (by omega) (by omega) (congrArg Prod.fst h)
          subst this; exact .inl (congrArg Prod.snd h)
        · have := fi (by omega) (by omega) (congrArg Prod.fst h)
          subst this; exact .inr (congrArg Prod.snd h)
        · have := fi (by omega) (by omega) (congrArg Prod.fst h); omega
        · have := fi (by omega) (by omega) (congrArg Prod.fst h); omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel] at nb
      have s1 : Cyc (WidthSurface.ear A B f n) (f j, f (j + 1)) (f (j + 1), f (j + 1 + 1)) :=
        new.2 (.inr (.inl ⟨j, i1, rfl, rfl⟩))
      have s2 : Cyc (WidthSurface.ear A B f n) (f (j + 1 + 1), f (j + 1)) (f (j + 1), f j) :=
        new.2 (.inr (.inr (.inl ⟨j, i1, rfl, rfl⟩)))
      rcases nb hb with rfl | rfl <;> rcases nb hc with rfl | rfl
      · exact .refl
      · exact .single s1
      · exact .single s2
      · exact .refl
    · have od : ∀ {b}, (v, b) ∈ WidthSurface.ear A B f n → (v, b) ∈ A ++ B := by
        intro b h
        rcases mem_ear.1 h with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | h | h
        · exact h
        · have := congrArg Prod.fst h
          simp only at this
          rcases Nat.eq_zero_or_pos j with rfl | j0
          · exact absurd this e0
          · exact absurd ⟨j, j0, hj, this⟩ ei
        · have := congrArg Prod.fst h
          simp only at this
          rcases (by omega : j + 1 = n ∨ j + 1 < n) with j0 | j0
          · exact absurd (j0 ▸ this) en
          · exact absurd ⟨j + 1, by omega, j0, this⟩ ei
        · exact absurd (congrArg Prod.fst h) e0
        · exact absurd (congrArg Prod.fst h) en
      exact lift (od hb) (od hc)

end WidthSurface
