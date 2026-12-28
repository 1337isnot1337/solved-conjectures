import Conjectures.ListColourUniversal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Choosable graphs are sparse

Alon's theorem in the qualitative form that is needed: for every `d` there is a `D` such that every
finite subgraph of a `d`-choosable graph has a vertex of degree at most `D`. The proof is the usual
one with random lists, written as a count. The second part counts cliques in degenerate graphs.
-/

namespace ListColourUniversal

open Finset

variable {V : Type*}

/-- Exponential decay, in the form without division. -/
lemma exists_mul_pow_lt (C q : ℕ) (hq : 1 ≤ q) :
    ∃ N₀, ∀ N ≥ N₀, C * (q - 1) ^ N < q ^ N := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((q - 1 : ℕ) : ℝ) / q < 1 := by
    rw [div_lt_one hq0]; exact_mod_cast Nat.sub_lt hq one_pos
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).const_mul (C : ℝ))
  rw [mul_zero] at h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds one_pos))
  refine ⟨N₀, fun N hN => ?_⟩
  have := hN₀ N hN
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at this
  exact_mod_cast this

/-- The random choice in Alon's proof. In a graph of minimum degree at least `D` on `T` we find
lists `(ω v).1` and a small set `{v | (ω v).2 = 0}` such that few vertices `a` miss some list `s`
among their neighbours in the small set. -/
lemma exists_alon_choice {T Λ : Type*} [Fintype T] [Fintype Λ] [Nonempty Λ] (R : T → T → Prop)
    [DecidableEq Λ] [DecidableRel R] {N D : ℕ} [NeZero N] (hdeg : ∀ a, D ≤ #{b | R a b})
    (hD : 8 * Fintype.card Λ * (Fintype.card Λ * N - 1) ^ D ≤ (Fintype.card Λ * N) ^ D) :
    ∃ ω : T → Λ × Fin N, N * #{v | (ω v).2 = 0} +
      8 * #{a | ∃ s, ∀ b, R a b → ω b ≠ (s, 0)} ≤ 2 * Fintype.card T := by
  classical
  set q := Fintype.card Λ
  set M := q * N with hM
  set n := Fintype.card T
  have hq : 0 < q := Fintype.card_pos
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hMpos : 0 < M := Nat.mul_pos hq hN
  have hΩ : Fintype.card (Λ × Fin N) = M := by simp [hM, q]
  have htot : #(univ : Finset (T → Λ × Fin N)) = M ^ n := by
    rw [card_univ, Fintype.card_fun, hΩ]
  have hB : N * ∑ ω : T → Λ × Fin N, #{v | (ω v).2 = 0} = n * M ^ n := by
    simp_rw [card_filter]
    rw [sum_comm, mul_sum]
    have : ∀ v : T, N * ∑ ω : T → Λ × Fin N, (if (ω v).2 = 0 then 1 else 0) = M ^ n := by
      intro v
      rw [← card_filter]
      have : (univ.filter fun ω : T → Λ × Fin N => (ω v).2 = 0) =
          Fintype.piFinset (Function.update (fun _ => univ) v (univ.filter fun p => p.2 = 0)) := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro h u
          rcases eq_or_ne u v with rfl | hne
          · simpa using h
          · simp [hne]
        · intro h
          simpa using h v
      rw [this, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ v)]
      have h1 : #(univ.filter fun p : Λ × Fin N => p.2 = 0) = q := by
        have : (univ.filter fun p : Λ × Fin N => p.2 = 0) = univ ×ˢ {0} := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [this, card_product]; simp [q]
      have h2 : ∏ u ∈ univ.erase v, #((Function.update (fun _ => (univ : Finset (Λ × Fin N))) v
          (univ.filter fun p => p.2 = 0)) u) = M ^ (n - 1) := by
        rw [prod_congr rfl fun u hu => by
          rw [Function.update_of_ne (ne_of_mem_erase hu), card_univ, hΩ]]
        simp [n, card_erase_of_mem]
      rw [h2, Function.update_self, h1, ← mul_assoc, mul_comm N q, ← hM, ← pow_succ']
      congr 1
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨v⟩)
    rw [sum_congr rfl fun v _ => this v]
    simp [n]
  have hNG : 8 * ∑ ω : T → Λ × Fin N, #{a | ∃ s, ∀ b, R a b → ω b ≠ (s, 0)} ≤ n * M ^ n := by
    have key : ∀ (a : T) (s : Λ),
        8 * q * #{ω : T → Λ × Fin N | ∀ b, R a b → ω b ≠ (s, 0)} ≤ M ^ n := by
      intro a s
      have : (univ.filter fun ω : T → Λ × Fin N => ∀ b, R a b → ω b ≠ (s, 0)) =
          Fintype.piFinset fun b => if R a b then univ.erase (s, 0) else univ := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        refine forall_congr' fun b => ?_
        split_ifs with h <;> simp [h]
      rw [this, Fintype.card_piFinset]
      have h1 : ∀ b, #(if R a b then univ.erase (s, (0 : Fin N)) else univ) =
          if R a b then M - 1 else M := fun b => by
        split_ifs
        · rw [card_erase_of_mem (mem_univ _), card_univ, hΩ]
        · rw [card_univ, hΩ]
      simp_rw [h1]
      rw [prod_ite, prod_const, prod_const]
      set k := #{b | R a b}
      have hk : #{b | ¬ R a b} = n - k := by
        have := card_filter_add_card_filter_not (s := (univ : Finset T)) (R a)
        rw [card_univ] at this
        change k + _ = n at this
        omega
      have hkn : k ≤ n := card_le_univ _
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show D ≤ k from hdeg a)
      rw [hk]
      calc 8 * q * ((M - 1) ^ k * M ^ (n - k))
          = (8 * q * (M - 1) ^ D) * (M - 1) ^ j * M ^ (n - k) := by rw [hj, pow_add]; ring
        _ ≤ M ^ D * M ^ j * M ^ (n - k) := by gcongr; omega
        _ = M ^ n := by rw [← pow_add, ← hj, ← pow_add]; congr 1; omega
    have hle : ∀ ω : T → Λ × Fin N, #{a | ∃ s, ∀ b, R a b → ω b ≠ (s, 0)} ≤
        ∑ a : T, ∑ s : Λ, if (∀ b, R a b → ω b ≠ (s, 0)) then 1 else 0 := by
      intro ω
      rw [card_filter]
      refine sum_le_sum fun a _ => ?_
      split_ifs with h
      · obtain ⟨s, hs⟩ := h
        exact (by rw [ite_eq_left hs] : 1 = if (∀ b, R a b → ω b ≠ (s, 0)) then 1 else 0).le.trans
          (single_le_sum (f := fun s => if (∀ b, R a b → ω b ≠ (s, 0)) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ s))
      · exact Nat.zero_le _
    calc 8 * ∑ ω : T → Λ × Fin N, #{a | ∃ s, ∀ b, R a b → ω b ≠ (s, 0)}
        ≤ 8 * ∑ a : T, ∑ s : Λ, #{ω : T → Λ × Fin N | ∀ b, R a b → ω b ≠ (s, 0)} := by
          gcongr
          refine (sum_le_sum fun ω _ => hle ω).trans_eq ?_
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          simp_rw [card_filter]
      _ ≤ n * M ^ n := by
          rw [mul_sum]
          refine (sum_le_card_nsmul _ _ (M ^ n) fun a _ => ?_).trans_eq (by simp [n])
          have : q * (8 * ∑ s : Λ, #{ω : T → Λ × Fin N | ∀ b, R a b → ω b ≠ (s, 0)}) ≤
              q * M ^ n := by
            calc _ = ∑ s : Λ, 8 * q * #{ω : T → Λ × Fin N | ∀ b, R a b → ω b ≠ (s, 0)} := by
                  rw [← mul_sum]; ring
              _ ≤ ∑ _s : Λ, M ^ n := sum_le_sum fun s _ => key a s
              _ = _ := by simp [q]
          exact Nat.le_of_mul_le_mul_left this hq
  by_contra! hcon
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (T → Λ × Fin N)))
    (card_pos.1 (by rw [htot]; positivity)) fun ω _ => hcon ω
  rw [sum_const, htot, sum_add_distrib, ← mul_sum, ← mul_sum, hB, smul_eq_mul] at hlt
  nlinarith

lemma count_aux {d q N b k : ℕ} (hb : N * b ≤ 4 * k) (hk : k ≠ 0)
    (hd : 0 < d)
    (hN : d ^ 4 * (q - 1) ^ N < q ^ N) : d ^ b * (q - 1) ^ k < q ^ k := by
  refine lt_of_pow_lt_pow_left₀ N (Nat.zero_le _) ?_
  calc (d ^ b * (q - 1) ^ k) ^ N = d ^ (N * b) * (q - 1) ^ (N * k) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N, mul_comm N]
    _ ≤ d ^ (4 * k) * (q - 1) ^ (N * k) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd hb)
    _ = (d ^ 4 * (q - 1) ^ N) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ < (q ^ N) ^ k := Nat.pow_lt_pow_left hN hk
    _ = (q ^ k) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- **Alon's theorem**, qualitative form: for every `d` there is a number `D` such that every
nonempty finite set of vertices of a `d`-choosable graph contains a vertex with at most `D`
neighbours in the set. -/
theorem exists_degenerate (d : ℕ) :
    ∃ D, ∀ {V : Type*} {G : SimpleGraph V}, Choosable G d → Degenerate G D := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun {V G} hG S hS => ?_⟩
    obtain ⟨f, hf⟩ := hG (fun _ => ∅) (by simp)
    exact absurd (hf hS.choose) (by simp)
  set Λ := {s // s ∈ powersetCard d (range (2 * d - 1))}
  have : Nonempty Λ := by
    obtain ⟨s, hs⟩ := powersetCard_nonempty.2 (by simp; omega : d ≤ #(range (2 * d - 1)))
    exact ⟨⟨s, hs⟩⟩
  set q := Fintype.card Λ with hqdef
  have hq : 1 ≤ q := Fintype.card_pos
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_lt (d ^ 4) q hq
  set N := N₀ + 8 with hNdef
  have hN := hN₀ N (by omega)
  obtain ⟨D, hD⟩ := exists_mul_pow_lt (8 * q) (q * N) (Nat.mul_pos hq (by omega))
  refine ⟨D, fun {V G} hG => ?_⟩
  by_contra hdeg
  simp only [Degenerate, not_forall, not_exists, not_and, not_le] at hdeg
  obtain ⟨S, hS, hdeg⟩ := hdeg
  obtain ⟨ω, hω⟩ := exists_alon_choice (T := S) (Λ := Λ) (N := N) (D := D)
    (fun a b => G.Adj a b) (fun a => by
      have h := (hdeg a a.2).le
      have : {u ∈ (S : Set V) | G.Adj a u} =
          ((univ.filter fun b : S => G.Adj a b).image Subtype.val : Finset V) := by
        ext u; simp [and_comm]
      rw [this, Set.ncard_coe_finset, card_image_of_injective _ Subtype.val_injective] at h
      exact h) (hD D le_rfl).le
  set B : Finset S := {v | (ω v).2 = 0}
  set A : Finset S := {a | ∃ s, ∀ b : S, G.Adj a b → ω b ≠ (s, 0)}
  set K : Finset S := (univ \ B) \ A
  have hSpos : 0 < Fintype.card S := by simpa using hS
  have hNB : 8 * #B ≤ N * #B := Nat.mul_le_mul_right _ (by omega)
  have hK : Fintype.card S ≤ #K + #B + #A := by
    have h1 := le_card_sdiff B (univ : Finset S)
    have h2 := le_card_sdiff A (univ \ B)
    rw [card_univ] at h1
    change _ ≤ #K at h2
    omega
  have hK0 : #K ≠ 0 := by omega
  refine not_choosable_of_blocked (G := G) (d := d) (B.image Subtype.val)
    (κ := K) (Γ := Λ) (fun k => {k.1.1}) ?_ ?_
    (fun v => if h : v ∈ S then (ω ⟨v, h⟩).1.1 else range d) ?_ (fun _ γ _ => γ.1) ?_ ?_ ?_ hG
  · rintro ⟨k, hk⟩ z hz hzB
    rw [mem_singleton] at hz
    subst hz
    obtain ⟨b, hb, hbk⟩ := mem_image.1 hzB
    rw [Subtype.val_injective hbk] at hb
    exact (mem_sdiff.1 (mem_sdiff.1 hk).1).2 hb
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ z hz hz'
    rw [mem_singleton] at hz hz'
    exact Subtype.ext (Subtype.ext (hz.symm.trans hz'))
  · intro v
    split_ifs with h
    · exact (mem_powersetCard.1 (ω ⟨v, h⟩).1.2).2
    · simp
  · intro k γ v _
    exact (mem_powersetCard.1 γ.2).2.ge
  · rintro ⟨a, ha⟩ f hf
    have hgood : ∀ s : Λ, ∃ b : S, G.Adj a b ∧ ω b = (s, 0) := by
      have := (mem_sdiff.1 ha).2
      simp only [A, mem_filter, mem_univ, true_and, not_exists, not_forall, not_not] at this
      exact fun s => by simpa using this s
    set Y : Finset ℕ := (B.filter fun b : S => G.Adj a b).image fun b : S => f b
    have hY : d ≤ #(range (2 * d - 1) ∩ Y) := by
      by_contra! hlt
      have hc := card_sdiff_add_card_inter (range (2 * d - 1)) Y
      rw [card_range] at hc
      obtain ⟨s, hs, hsd⟩ := exists_subset_card_eq (by omega : d ≤ #(range (2 * d - 1) \ Y))
      obtain ⟨b, hab, hb⟩ := hgood ⟨s, mem_powersetCard.2 ⟨hs.trans sdiff_subset, hsd⟩⟩
      have hbB : b ∈ B := by simp [B, hb]
      have := hf b (mem_image_of_mem _ hbB)
      rw [dite_eq_left b.2, Subtype.coe_eta, hb] at this
      exact (mem_sdiff.1 (hs this)).2 (mem_image.2 ⟨b, mem_filter.2 ⟨hbB, hab⟩, rfl⟩)
    obtain ⟨s, hs, hsd⟩ := exists_subset_card_eq hY
    refine ⟨⟨s, mem_powersetCard.2 ⟨hs.trans inter_subset_left, hsd⟩⟩, fun g hg hgZ => ?_⟩
    have h1 := (mem_inter.1 (hs (hgZ a.1 (mem_singleton_self _)))).2
    obtain ⟨b, hb, hbg⟩ := mem_image.1 h1
    obtain ⟨hbB, hab⟩ := mem_filter.1 hb
    exact g.valid hab (by rw [← hbg, hg b (mem_image_of_mem _ hbB)])
  · rw [card_image_of_injective _ Subtype.val_injective]
    simp only [Fintype.card_coe]
    have hNK : N * #B ≤ 4 * #K := by omega
    exact count_aux hNK hK0 hd hN

/-- The maps from `Fin k` into `S` whose values are pairwise adjacent. -/
noncomputable def cliqueMaps (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Finset (Fin k → V) := by
  classical
  exact (Fintype.piFinset fun _ => S).filter fun x => ∀ i j, i ≠ j → G.Adj (x i) (x j)

lemma mem_cliqueMaps {G : SimpleGraph V} {S : Finset V} {k : ℕ} {x : Fin k → V} :
    x ∈ cliqueMaps G S k ↔ (∀ i, x i ∈ S) ∧ ∀ i j, i ≠ j → G.Adj (x i) (x j) := by
  simp [cliqueMaps]

/-- A degenerate graph has only linearly many cliques of a given size. -/
lemma card_cliqueMaps_le {G : SimpleGraph V} {D : ℕ} (hG : Degenerate G D) (S : Finset V)
    {k : ℕ} (hk : 0 < k) : #(cliqueMaps G S k) ≤ #S * (D + 1) ^ k := by
  classical
  induction hn : #S generalizing S with
  | zero =>
    rw [card_eq_zero] at hn
    subst hn
    rw [zero_mul, Nat.le_zero, card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx => by simpa using (mem_cliqueMaps.1 hx).1 ⟨0, hk⟩
  | succ n ih =>
    obtain ⟨v, hvS, hv⟩ := hG S (card_pos.1 (by omega))
    have h1 := ih (S.erase v) (by rw [card_erase_of_mem hvS]; omega)
    have h2 : cliqueMaps G S k ⊆ cliqueMaps G (S.erase v) k ∪
        Fintype.piFinset fun _ => insert v (S.filter fun u => G.Adj v u) := by
      intro x hx
      rw [mem_cliqueMaps] at hx
      rw [mem_union, mem_cliqueMaps, Fintype.mem_piFinset]
      by_cases h : ∃ i, x i = v
      · obtain ⟨i, rfl⟩ := h
        refine Or.inr fun j => ?_
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact mem_insert_of_mem (mem_filter.2 ⟨hx.1 j, hx.2 i j hij⟩)
      · exact Or.inl ⟨fun i => mem_erase.2 ⟨fun hi => h ⟨i, hi⟩, hx.1 i⟩, hx.2⟩
    have h3 : #(insert v (S.filter fun u => G.Adj v u)) ≤ D + 1 := by
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      rw [← Set.ncard_coe_finset]
      simpa using hv
    calc _ ≤ _ := card_le_card h2
      _ ≤ _ := card_union_le _ _
      _ ≤ n * (D + 1) ^ k + (D + 1) ^ k := by
        refine Nat.add_le_add h1 ?_
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left h3 k
      _ = _ := by ring

end ListColourUniversal
