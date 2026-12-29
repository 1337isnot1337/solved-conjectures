import Conjectures.HouWangSharedNeighbors.Upper
import Conjectures.HouWangSharedNeighbors.Constructions

/-!
# Hou and Wang's expanded trees with shared minimum-degree neighbours

Let `T` be a tree with colour classes `A` and its complement, `|A| ≤ |V(T) \ A|`. Let the minimum
degree `k` over `A` be odd and at least three, and let some vertex outside `A` have two neighbours
in `A` of degree `k`. Let `b + 2` be the least degree of such a vertex, `q = |A| - 1`,
`l = (k - 1) / 2` and `c = C(q, 2) - ⌊q (b - 1) / 2⌋`. For `r ≥ 4` and all large `n` we determine
the largest `r`-uniform families on `n` points without a copy of the expansion `T^(r)`.

* `extremizers`: they are exactly the copies of Family 2 if `1 ≤ b` and `c < l`, and exactly the
  copies of Family 1 otherwise.
* `turan_number`: the exact number.

No published theorem is assumed. The stability of the vertex set `W`, the covering bounds, the
count of pairs, the bound on edges of graphs with bounded degree and matching number, and the
minimum number of triangles in the core graph are all proved in the submodules.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

noncomputable section

/-- `f_H(N)` for the core graph `H = H₁` (`second = false`) or `H₂` (`second = true`) on `h`
vertices: the sum of `C(N - h, r - |I|)` over the nonempty vertex sets `I` with `|I| ≤ r` that
induce a graph without isolated vertices. -/
def offSize (r k : ℕ) (second : Bool) (N : ℕ) : ℕ :=
  let h := if second then 2 * k else 2 * k - 1
  ∑ I ∈ (univ : Finset (Finset (Fin h))).filter (fun I =>
      I.Nonempty ∧ (∀ i ∈ I, ∃ j ∈ I, Core k second i.val j.val) ∧ I.card ≤ r),
    (N - h).choose (r - I.card)

lemma offSize_eq (r l N : ℕ) (second : Bool) :
    offSize r (2 * l + 1) second N = fCore r l second (N - coreCard l second) := by
  unfold offSize fCore
  have key : ∀ h h', h = h' → (∑ I ∈ (univ : Finset (Finset (Fin h))).filter (fun I =>
      I.Nonempty ∧ (∀ i ∈ I, ∃ j ∈ I, Core (2 * l + 1) second i.val j.val) ∧ I.card ≤ r),
      (N - h).choose (r - I.card)) = tsum r (N - h') (coreGr (2 * l + 1) second h') univ := by
    rintro h _ rfl
    refine sum_congr ?_ fun _ _ => rfl
    ext I
    rw [traces, mem_filter, mem_filter, ← and_assoc (b := ∀ i ∈ I, _)]
    simp only [mem_univ, mem_powerset, subset_univ, true_and]
    rfl
  exact key _ _ (coreCard_eq l second).symm

/-- The hypotheses on the tree in the form used in the proof. -/
lemma tree_facts {m k b : ℕ} (hk : 3 ≤ k) (ho : Odd k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m)) (ht : T.IsTree)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k)
    (hb : IsLeast {u : ℕ | ∃ y, Shared T A k y ∧ T.degree y = u} (b + 2)) :
    ∃ l, k = 2 * l + 1 ∧ 1 ≤ l ∧ TreeData T A l b ∧ (∀ x ∈ A, 2 * l + 1 ≤ (nb T x).card) ∧
      ∀ y x₁ x₂, x₁ ∈ A → x₂ ∈ A → x₁ ≠ x₂ → T.Adj x₁ y → T.Adj x₂ y →
        (nb T x₁).card = 2 * l + 1 → (nb T x₂).card = 2 * l + 1 → b + 2 ≤ (nb T y).card := by
  obtain ⟨l, rfl⟩ := ho
  have hdeg : ∀ x, T.degree x = (nb T x).card := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; rw [SimpleGraph.mem_neighborFinset, mem_nb]
  simp only [hdeg, Shared] at hd hb
  refine ⟨l, rfl, by omega, ⟨ht.isAcyclic, hp, hd.1, ?_⟩, fun x hx => hd.2 ⟨x, hx, rfl⟩, ?_⟩
  · obtain ⟨y, ⟨-, h⟩, hy⟩ := hb.1
    obtain ⟨x₁, h1, x₂, h2, hne⟩ := one_lt_card.mp h
    obtain ⟨a1, a2, a3⟩ := mem_filter.mp h1
    obtain ⟨b1, b2, b3⟩ := mem_filter.mp h2
    exact ⟨x₁, a1, x₂, b1, y, hne, a2, b2, a3, b3, hy⟩
  · intro y x₁ x₂ h1 h2 hne a1 a2 d1 d2
    refine hb.2 ⟨y, ⟨(hp _ _ a1).mp h1, one_lt_card.mpr ⟨x₁, ?_, x₂, ?_, hne⟩⟩, rfl⟩
    exacts [mem_filter.mpr ⟨h1, a1, d1⟩, mem_filter.mpr ⟨h2, a2, d2⟩]

/-- The classification together with the size of the extremal families. -/
theorem classification (r m k b : ℕ) (hr : 4 ≤ r) (hk : 3 ≤ k) (ho : Odd k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m)) (ht : T.IsTree)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k)
    (hb : IsLeast {u : ℕ | ∃ y, Shared T A k y ∧ T.degree y = u} (b + 2)) :
    let q := A.card - 1
    let c := q.choose 2 - q * (b - 1) / 2
    let second := decide (1 ≤ b ∧ c < (k - 1) / 2)
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (∃ F : Family n, Construction r q k b second F) ∧
      ∀ F : Family n, ((Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        Construction r q k b second F) ∧ (Construction r q k b second F →
          F.card + (if second then c * (n - q - 2 * k).choose (r - 2) else 0) =
            n.choose r - (n - q).choose r + offSize r k second (n - q)) := by
  obtain ⟨l, rfl, hl, hT, hmin, hsh⟩ := tree_facts hk ho T A ht hp hd hb
  intro q c
  have hA : A.card = q + 1 := by
    obtain ⟨x, hx, -⟩ := hT.min
    have := card_pos.mpr ⟨x, hx⟩; omega
  have hbq := hT.b_lt hA
  have hfree : ∀ {n : ℕ} {s : Bool} {F : Family n}, (s = true → 1 ≤ b) →
      Construction r q (2 * l + 1) b s F → Free T r F := fun hs hF =>
    construction_free hl hT.acyc hp hmin hsh hA hs hF
  obtain ⟨n₁, hup⟩ := upper hr hl hT hA
  obtain ⟨x₀, hcmp⟩ := compare hr hl
  rw [show (2 * l + 1 - 1) / 2 = l by omega]
  refine ⟨n₁ + x₀ + q + (4 * l + 2) + 1, fun n hn => ?_⟩
  obtain ⟨F₁, hF₁⟩ := exists_construction (r := r) (l := l) (n := n) (by omega) hbq false
  obtain ⟨F₂, hF₂⟩ := exists_construction (r := r) (l := l) (n := n) (by omega) hbq true
  have hcmp := hcmp (n - q - (4 * l + 2)) (by omega) c
  rw [show n - q - (4 * l + 2) + 1 = n - q - (4 * l + 1) by omega] at hcmp
  have hcard : ∀ {s : Bool} {F : Family n}, Construction r q (2 * l + 1) b s F →
      F.card + (if s then c * (n - q - (4 * l + 2)).choose (r - 2) else 0) =
      n.choose r - (n - q).choose r + fCore r l s (n - q - coreCard l s) :=
    fun hF => construction_card (by omega) hF
  have c1 : ∀ {F : Family n}, Construction r q (2 * l + 1) b false F → F.card =
      n.choose r - (n - q).choose r + fCore r l false (n - q - (4 * l + 1)) :=
    fun hF => by simpa [coreCard] using hcard hF
  have c2 : ∀ {F : Family n}, Construction r q (2 * l + 1) b true F →
      F.card + c * (n - q - (4 * l + 2)).choose (r - 2) =
      n.choose r - (n - q).choose r + fCore r l true (n - q - (4 * l + 2)) :=
    fun hF => by simpa [coreCard] using hcard hF
  -- every family at least as large as both constructions is one of them
  have hup' : ∀ F : Family n, Free T r F → F₁.card ≤ F.card → (1 ≤ b → F₂.card ≤ F.card) →
      Construction r q (2 * l + 1) b false F ∨
        (1 ≤ b ∧ Construction r q (2 * l + 1) b true F) := by
    intro F hF h1 h2
    refine hup n (by omega) F hF (by rw [← c1 hF₁]; exact h1) fun hb1 => ?_
    rw [← c2 hF₂]; exact Nat.add_le_add_right (h2 hb1) _
  have e1 := c1 hF₁
  have e2 := c2 hF₂
  -- the winning construction is the larger one
  have hwin : ∀ s, s = decide (1 ≤ b ∧ c < l) → ∀ F : Family n,
      ((Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        Construction r q (2 * l + 1) b s F) := by
    intro s hs
    have hs1 : s = true → 1 ≤ b := fun h => (of_decide_eq_true (hs ▸ h)).1
    have hright : ∀ F : Family n, Free T r F →
        F₁.card ≤ F.card → (1 ≤ b → F₂.card ≤ F.card) → Construction r q (2 * l + 1) b s F := by
      intro F hF h1 h2
      rcases hup' F hF h1 h2 with h | ⟨hb1, h⟩ <;> by_cases hc : 1 ≤ b ∧ c < l
      · have h3 := c1 h
        have h4 := h2 hc.1
        have h5 := hcmp.2 hc.2
        omega
      · rw [hs, decide_eq_false hc]; exact h
      · rw [hs, decide_eq_true hc]; exact h
      · have h3 := c2 h
        have h5 := hcmp.1 (by by_contra h'; exact hc ⟨hb1, by omega⟩)
        omega
    have hmax : ∀ F : Family n, Construction r q (2 * l + 1) b s F →
        F₁.card ≤ F.card ∧ (1 ≤ b → F₂.card ≤ F.card) := by
      intro F hF
      by_cases hc : 1 ≤ b ∧ c < l
      · rw [hs, decide_eq_true hc] at hF
        have h3 := c2 hF
        have h5 := hcmp.2 hc.2
        exact ⟨by omega, fun _ => by omega⟩
      · rw [hs, decide_eq_false hc] at hF
        have h3 := c1 hF
        refine ⟨by omega, fun hb1 => ?_⟩
        have h5 := hcmp.1 (by by_contra h'; exact hc ⟨hb1, by omega⟩)
        omega
    have hsize : ∀ F G : Family n, Construction r q (2 * l + 1) b s F →
        Construction r q (2 * l + 1) b s G → F.card = G.card := by
      intro F G hF hG
      have h1 := hcard hF
      have h2 := hcard hG
      omega
    intro F
    constructor
    · rintro ⟨hF, hall⟩
      exact hright F hF (hall _ (hfree (by simp) hF₁)) fun hb1 => hall _ (hfree (fun _ => hb1) hF₂)
    · intro hF
      refine ⟨hfree hs1 hF, fun G hG => ?_⟩
      by_contra hcon; push Not at hcon
      obtain ⟨h1, h2⟩ := hmax F hF
      have := hsize F G hF (hright G hG (by omega) fun hb1 => by have := h2 hb1; omega)
      omega
  refine ⟨?_, fun F => ⟨hwin _ rfl F, fun hF => ?_⟩⟩
  · cases decide (1 ≤ b ∧ c < l)
    exacts [⟨F₁, hF₁⟩, ⟨F₂, hF₂⟩]
  · rw [offSize_eq, show 2 * (2 * l + 1) = 4 * l + 2 by ring]
    exact hcard hF

/-- **All extremal families.** The largest families on `n` points without the expanded tree are
the copies of Family 2 if `1 ≤ b` and `c < (k - 1) / 2`, and the copies of Family 1 otherwise. -/
theorem extremizers (r m k b : ℕ) (hr : 4 ≤ r) (hk : 3 ≤ k) (ho : Odd k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m))
    (ht : T.IsTree) (_ha : 2 * A.card ≤ m)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k)
    (hb : IsLeast {u : ℕ | ∃ y, Shared T A k y ∧ T.degree y = u} (b + 2)) :
    let q := A.card - 1
    let c := q.choose 2 - q * (b - 1) / 2
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        Construction r q k b (decide (1 ≤ b ∧ c < (k - 1) / 2)) F := by
  obtain ⟨N, h⟩ := classification r m k b hr hk ho T A ht hp hd hb
  exact ⟨N, fun n hn F => ((h n hn).2 F).1⟩

/-- **The Turán number of the expanded tree.** With `D(n) = C(n, r) - C(n - q, r)`, it is
`D(n) + f_{H₂}(n - q) - c C(n - q - 2k, r - 2)` if `1 ≤ b` and `c < (k - 1) / 2`, and
`D(n) + f_{H₁}(n - q)` otherwise. -/
theorem turan_number (r m k b : ℕ) (hr : 4 ≤ r) (hk : 3 ≤ k) (ho : Odd k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m))
    (ht : T.IsTree) (_ha : 2 * A.card ≤ m)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k)
    (hb : IsLeast {u : ℕ | ∃ y, Shared T A k y ∧ T.degree y = u} (b + 2)) :
    let q := A.card - 1
    let c := q.choose 2 - q * (b - 1) / 2
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest {s : ℕ | ∃ F : Family n, Free T r F ∧ F.card = s}
        (if 1 ≤ b ∧ c < (k - 1) / 2 then
          n.choose r - (n - q).choose r + offSize r k true (n - q) -
            c * (n - q - 2 * k).choose (r - 2)
        else n.choose r - (n - q).choose r + offSize r k false (n - q)) := by
  obtain ⟨N, h⟩ := classification r m k b hr hk ho T A ht hp hd hb
  intro q c
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨F, hF⟩, h⟩ := h n hn
  obtain ⟨h1, h2⟩ := (h F).1.mpr hF
  have h3 : F.card + (if decide (1 ≤ b ∧ c < (k - 1) / 2) then
      c * (n - q - 2 * k).choose (r - 2) else 0) = n.choose r - (n - q).choose r +
        offSize r k (decide (1 ≤ b ∧ c < (k - 1) / 2)) (n - q) := (h F).2 hF
  have key : (if 1 ≤ b ∧ c < (k - 1) / 2 then
      n.choose r - (n - q).choose r + offSize r k true (n - q) -
        c * (n - q - 2 * k).choose (r - 2)
      else n.choose r - (n - q).choose r + offSize r k false (n - q)) = F.card := by
    split_ifs with hc
    · rw [decide_eq_true hc, ite_eq_left rfl] at h3
      exact (Nat.eq_sub_of_add_eq h3).symm
    · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true] at h3
      exact h3.symm
  rw [key]
  exact ⟨⟨F, h1, rfl⟩, fun s ⟨G, hG, hs⟩ => hs ▸ h2 G hG⟩

/-- The parameter `b` is at most `q - 1`. -/
theorem parameter_bound (m k b : ℕ) (hk : 3 ≤ k) (ho : Odd k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m)) (ht : T.IsTree)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k)
    (hb : IsLeast {u : ℕ | ∃ y, Shared T A k y ∧ T.degree y = u} (b + 2)) :
    b + 1 ≤ A.card - 1 := by
  obtain ⟨l, -, -, hT, -⟩ := tree_facts hk ho T A ht hp hd hb
  obtain ⟨x, hx, -⟩ := hT.min
  exact hT.b_lt (by have := card_pos.mpr ⟨x, hx⟩; omega)

/-- The number of excluded pairs is `⌈q (q - b) / 2⌉`. -/
theorem excluded_pairs {q b : ℕ} (hb : 1 ≤ b) (hbq : b ≤ q) :
    q.choose 2 - q * (b - 1) / 2 = (q * (q - b) + 1) / 2 := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = b + 1 + d := ⟨q - (b + 1), by omega⟩
  rw [Nat.choose_two_right, show b + 1 + d - 1 = b + d by omega, show b + 1 - 1 = b by omega,
    show b + 1 + d - (b + 1) = d by omega, mul_add]
  have h := Nat.even_mul_succ_self (b + d)
  rw [show (b + d) * (b + d).succ = (b + 1 + d) * b + (b + 1 + d) * d by
    rw [Nat.succ_eq_add_one]; ring] at h
  obtain ⟨t, ht⟩ := h
  omega

end

end HouWangSharedNeighbors
