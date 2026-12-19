import Conjectures.DaviesKangOccupancy.Basic

/-!
# Davies–Kang occupancy: perturbation identities

Second differences of the bound, adding an edge, merging twins.
-/

open Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V]

theorem sN_lin (G : SimpleGraph V) (x h : V → ℝ) (t : ℝ) (w : V) :
    sN G (fun v => x v + t * h v) w = sN G x w + t * sN G h w := by
  rw [sN, sN, sN, sum_add_distrib, mul_sum]

/-- second difference of a Möbius term. -/
theorem mobius_second_diff {x h u d t : ℝ} (hu : 0 < u) (h1 : 0 < u + t * d) (h2 : 0 < u - t * d) :
    (x + t * h) / (u + t * d) + (x + (-t) * h) / (u + (-t) * d) - 2 * (x / u) =
      2 * t ^ 2 * (d * (x * d - h * u)) / (u * (u ^ 2 - t ^ 2 * d ^ 2)) := by
  have h4 : u ^ 2 - t ^ 2 * d ^ 2 = (u + t * d) * (u - t * d) := by ring
  rw [h4, show u + (-t) * d = u - t * d by ring, show x + (-t) * h = x - t * h by ring]
  rw [div_add_div _ _ h1.ne' h2.ne', ← mul_div_assoc, div_sub_div _ _ (by positivity) hu.ne',
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- second difference of the bound along a direction `h`. -/
theorem bnd_second_diff (G : SimpleGraph V) (x h : V → ℝ) (t : ℝ)
    (hu : ∀ w, 0 < 1 + sN G x w)
    (h1 : ∀ w, 0 < 1 + sN G x w + t * sN G h w) (h2 : ∀ w, 0 < 1 + sN G x w - t * sN G h w) :
    bnd G (fun v => x v + t * h v) + bnd G (fun v => x v + (-t) * h v) - 2 * bnd G x =
      ∑ w, 2 * t ^ 2 * (sN G h w * (x w * sN G h w - h w * (1 + sN G x w))) /
        ((1 + sN G x w) * ((1 + sN G x w) ^ 2 - t ^ 2 * sN G h w ^ 2)) := by
  rw [bnd, bnd, bnd, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [sN_lin, sN_lin, ← add_assoc, ← add_assoc]
  exact mobius_second_diff (hu w) (h1 w) (h2 w)

/-! ### two insertions -/

theorem S_two_insert (G : SimpleGraph V) (x : V → ℝ) (f : Finset V → ℝ) {i k : V}
    (hik : ¬ G.Adj i k) (hik' : i ≠ k) :
    S G x (fun I => i ∈ I ∧ k ∈ I) f = x i * x k * Eik G x i k f := by
  have e0 : S G x (fun I => i ∈ I ∧ k ∈ I) f = S G x (fun I => k ∈ I ∧ i ∈ I) f :=
    S_congr (fun _ _ => and_comm) (fun _ _ _ => rfl)
  rw [e0, S_insert G x (fun I => k ∈ I) f i]
  have e1 : S G x (fun J => Disjoint J (nb G i) ∧ k ∈ insert i J) (fun J => f (insert i J)) =
      S G x (fun J => Disjoint J (nb G i) ∧ k ∈ J) (fun J => f (insert i J)) := by
    apply S_congr (fun J _ => ?_) (fun _ _ _ => rfl)
    rw [mem_insert]
    constructor
    · rintro ⟨h1, h | h⟩
      · exact absurd h.symm hik'
      · exact ⟨h1, h⟩
    · rintro ⟨h1, h⟩; exact ⟨h1, Or.inr h⟩
  rw [e1, S_insert G x (fun J => Disjoint J (nb G i)) (fun J => f (insert i J)) k]
  have hki : k ∉ nb G i := by
    rw [mem_nb]; rintro (h | h)
    · exact hik' h.symm
    · exact hik h
  have e2 : S G x (fun J => Disjoint J (nb G k) ∧ Disjoint (insert k J) (nb G i))
      (fun J => f (insert i (insert k J))) = Eik G x i k f := by
    rw [Eik]
    apply S_congr (fun J _ => ?_) (fun _ _ _ => rfl)
    rw [disjoint_insert_left]
    tauto
  rw [e2]
  ring

/-! ### adding an edge -/

/-- `G` with the extra edge `ik`. -/
def addEdge (G : SimpleGraph V) (i k : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ ((a = i ∧ b = k) ∨ (a = k ∧ b = i)))
  symm := ⟨by
    intro a b h
    rcases h with h | ⟨hne, h⟩
    · exact Or.inl h.symm
    · refine Or.inr ⟨hne.symm, ?_⟩
      tauto⟩
  loopless := by
    refine ⟨fun a h => ?_⟩
    rcases h with h | ⟨hne, _⟩
    · exact G.irrefl h
    · exact hne rfl

theorem indep_addEdge {G : SimpleGraph V} {i k : V} (hik : i ≠ k) (I : Finset V) :
    Indep (addEdge G i k) I ↔ Indep G I ∧ ¬ (i ∈ I ∧ k ∈ I) := by
  constructor
  · intro h
    refine ⟨fun a ha b hb hab => h a ha b hb (Or.inl hab), ?_⟩
    rintro ⟨hi, hk⟩
    exact h i hi k hk (Or.inr ⟨hik, Or.inl ⟨rfl, rfl⟩⟩)
  · rintro ⟨h, hn⟩ a ha b hb hab
    rcases hab with hab | ⟨_, hab⟩
    · exact h a ha b hb hab
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn ⟨ha, hb⟩
      · exact hn ⟨hb, ha⟩

theorem S_addEdge (G : SimpleGraph V) (x : V → ℝ) (f : Finset V → ℝ) {i k : V}
    (hik : ¬ G.Adj i k) (hik' : i ≠ k) :
    S (addEdge G i k) x (fun _ => True) f =
      S G x (fun _ => True) f - x i * x k * Eik G x i k f := by
  rw [← S_two_insert G x f hik hik', S_split G x (fun _ => True) f (fun I => i ∈ I ∧ k ∈ I)]
  have : S (addEdge G i k) x (fun _ => True) f =
      S G x (fun I => True ∧ ¬ (i ∈ I ∧ k ∈ I)) f := by
    rw [S_def, S_def]
    apply sum_congr rfl
    intro I _
    by_cases h1 : Indep G I <;> by_cases h2 : (i ∈ I ∧ k ∈ I) <;>
      simp [indep_addEdge hik' I, h1, h2]
  rw [this]
  have : S G x (fun I => True ∧ i ∈ I ∧ k ∈ I) f = S G x (fun I => i ∈ I ∧ k ∈ I) f :=
    S_congr (fun _ _ => by simp) (fun _ _ _ => rfl)
  rw [this]
  ring

theorem nb_addEdge_i {G : SimpleGraph V} {i k : V} (hik' : i ≠ k) :
    nb (addEdge G i k) i = insert k (nb G i) := by
  ext u
  simp only [mem_insert, mem_nb]
  change (u = i ∨ (G.Adj i u ∨ (i ≠ u ∧ ((i = i ∧ u = k) ∨ (i = k ∧ u = i))))) ↔ _
  constructor
  · rintro (h | h | ⟨_, ⟨_, rfl⟩ | ⟨h, _⟩⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl rfl
    · exact absurd h hik'
  · rintro (rfl | h | h)
    · exact Or.inr (Or.inr ⟨hik', Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem nb_addEdge_k {G : SimpleGraph V} {i k : V} (hik' : i ≠ k) :
    nb (addEdge G i k) k = insert i (nb G k) := by
  ext u
  simp only [mem_insert, mem_nb]
  change (u = k ∨ (G.Adj k u ∨ (k ≠ u ∧ ((k = i ∧ u = k) ∨ (k = k ∧ u = i))))) ↔ _
  constructor
  · rintro (h | h | ⟨_, ⟨h, _⟩ | ⟨_, rfl⟩⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h.symm hik'
    · exact Or.inl rfl
  · rintro (rfl | h | h)
    · exact Or.inr (Or.inr ⟨hik'.symm, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem nb_addEdge_other {G : SimpleGraph V} {i k w : V} (hwi : w ≠ i) (hwk : w ≠ k) :
    nb (addEdge G i k) w = nb G w := by
  ext u
  simp only [mem_nb]
  change (u = w ∨ (G.Adj w u ∨ (w ≠ u ∧ ((w = i ∧ u = k) ∨ (w = k ∧ u = i))))) ↔ _
  constructor
  · rintro (h | h | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hwi
    · exact absurd h hwk
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem bnd_addEdge (G : SimpleGraph V) (x : V → ℝ) {i k : V} (hik : ¬ G.Adj i k)
    (hik' : i ≠ k) :
    bnd (addEdge G i k) x = bnd G x - x i * (1 / (1 + sN G x i) - 1 / (1 + sN G x i + x k)) -
      x k * (1 / (1 + sN G x k) - 1 / (1 + sN G x k + x i)) := by
  have hki : k ∉ nb G i := by
    rw [mem_nb]; rintro (h | h)
    · exact hik' h.symm
    · exact hik h
  have hik2 : i ∉ nb G k := by
    rw [mem_nb]; rintro (h | h)
    · exact hik' h
    · exact hik h.symm
  have si : sN (addEdge G i k) x i = sN G x i + x k := by
    rw [sN, nb_addEdge_i hik', sum_insert hki, sN]; ring
  have sk : sN (addEdge G i k) x k = sN G x k + x i := by
    rw [sN, nb_addEdge_k hik', sum_insert hik2, sN]; ring
  have so : ∀ w, w ≠ i → w ≠ k → sN (addEdge G i k) x w = sN G x w := by
    intro w h1 h2; rw [sN, sN, nb_addEdge_other h1 h2]
  rw [bnd, bnd]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  have hk : k ∈ univ.erase i := mem_erase.2 ⟨hik'.symm, mem_univ k⟩
  rw [← sum_erase_add _ _ hk, ← sum_erase_add _ _ hk]
  have : ∑ w ∈ (univ.erase i).erase k, x w / (1 + sN (addEdge G i k) x w) =
      ∑ w ∈ (univ.erase i).erase k, x w / (1 + sN G x w) := by
    apply sum_congr rfl
    intro w hw
    simp only [mem_erase] at hw
    rw [so w hw.2.1 hw.1]
  rw [this, si, sk]
  ring

/-! ### merging twins -/

theorem S_twin (G : SimpleGraph V) (x : V → ℝ) {i j : V} (hij : G.Adj i j)
    (hnb : nb G i = nb G j) (φ : ℕ → ℝ) :
    S G (Function.update (Function.update x i (x i + x j)) j 0) (fun _ => True)
        (fun I => φ I.card) = S G x (fun _ => True) (fun I => φ I.card) := by
  have hne : i ≠ j := G.ne_of_adj hij
  have hQ : IsCliqueF G {i, j} := by
    intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hij
    · exact hij.symm
    · exact absurd rfl huv
  rw [S_clique_perturb G x _ _ {i, j} hQ (fun u hu => by
    simp only [mem_insert, mem_singleton, not_or] at hu
    rw [Function.update_of_ne hu.2, Function.update_of_ne hu.1]) (fun _ => True)]
  rw [sum_pair hne]
  have hxi : Function.update (Function.update x i (x i + x j)) j 0 i = x i + x j := by
    rw [Function.update_of_ne hne, Function.update_self]
  have hxj : Function.update (Function.update x i (x i + x j)) j 0 j = 0 := by
    rw [Function.update_self]
  rw [hxi, hxj]
  have e : S G x (fun J => Disjoint J (nb G i) ∧ True) (fun J => φ (insert i J).card) =
      S G x (fun J => Disjoint J (nb G j) ∧ True) (fun J => φ (insert j J).card) := by
    rw [hnb]
    apply S_congr (fun _ _ => Iff.rfl)
    intro J _ hJ
    have hi : i ∉ J := fun h => disjoint_left.1 hJ.1 h (hnb ▸ self_mem_nb G i)
    have hj : j ∉ J := fun h => disjoint_left.1 hJ.1 h (self_mem_nb G j)
    rw [card_insert_of_notMem hi, card_insert_of_notMem hj]
  rw [e]
  ring

theorem sN_twin (G : SimpleGraph V) (x : V → ℝ) {i j : V} (hij : G.Adj i j)
    (hnb : nb G i = nb G j) (w : V) :
    sN G (Function.update (Function.update x i (x i + x j)) j 0) w = sN G x w := by
  have hne : i ≠ j := G.ne_of_adj hij
  have hiff : i ∈ nb G w ↔ j ∈ nb G w := by
    rw [mem_nb_comm, mem_nb_comm (v := w), hnb]
  have key : ∀ u, Function.update (Function.update x i (x i + x j)) j 0 u =
      x u + (if u = i then x j else 0) - (if u = j then x j else 0) := by
    intro u
    by_cases hu : u = j
    · subst hu; simp [Function.update_self, hne.symm]
    · by_cases hu' : u = i
      · subst hu'; simp [Function.update_of_ne hu, Function.update_self, hu]
      · simp [Function.update_of_ne hu, Function.update_of_ne hu', hu, hu']
  rw [sN, sN, sum_congr rfl (fun u _ => key u), sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', sum_ite_eq']
  by_cases h : i ∈ nb G w
  · simp [h, hiff.1 h]
  · simp [h, mt hiff.2 h]

theorem bnd_twin (G : SimpleGraph V) (x : V → ℝ) {i j : V} (hij : G.Adj i j)
    (hnb : nb G i = nb G j) :
    bnd G (Function.update (Function.update x i (x i + x j)) j 0) = bnd G x := by
  have hne : i ≠ j := G.ne_of_adj hij
  rw [bnd, bnd]
  simp_rw [sN_twin G x hij hnb]
  have key : ∀ u, Function.update (Function.update x i (x i + x j)) j 0 u =
      x u + (if u = i then x j else 0) - (if u = j then x j else 0) := by
    intro u
    by_cases hu : u = j
    · subst hu; simp [Function.update_self, hne.symm]
    · by_cases hu' : u = i
      · subst hu'; simp [Function.update_of_ne hu, Function.update_self, hu]
      · simp [Function.update_of_ne hu, Function.update_of_ne hu', hu, hu']
  have hs : sN G x i = sN G x j := by rw [sN, sN, hnb]
  have key2 : ∀ w, Function.update (Function.update x i (x i + x j)) j 0 w / (1 + sN G x w) =
      x w / (1 + sN G x w) + (if w = i then x j / (1 + sN G x i) else 0) -
        (if w = j then x j / (1 + sN G x j) else 0) := by
    intro w
    rw [key w]
    by_cases h1 : w = i
    · subst h1; simp [hne]; ring
    · by_cases h2 : w = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sum_congr rfl (fun w _ => key2 w), sum_sub_distrib, sum_add_distrib, sum_ite_eq',
    sum_ite_eq', hs]
  simp

end DaviesKangOccupancy
