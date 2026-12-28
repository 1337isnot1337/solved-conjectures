import Conjectures.CodegreeRigidity.Basic
import Mathlib.Data.Finset.Sym

/-!
# Extensions and complete graphs in the generic rigidity matroid

The facts (F1), (F2), (F3) of the written proof, and the rank of a complete graph.
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges from `v` to the vertices of `N`. -/
def star (v : V) (N : Finset V) : Set (Sym2 V) := (fun u => s(v, u)) '' (N : Set V)

/-- All pairs (and loops) with both ends in `S`. -/
def clq (S : Finset V) : Set (Sym2 V) := {e | ∀ x ∈ e, x ∈ S}

/-- No edge of `E` contains `v`. -/
def Avoids (v : V) (E : Set (Sym2 V)) : Prop := ∀ e ∈ E, v ∉ e

@[simp] theorem mem_clq {S : Finset V} {u v : V} : s(u, v) ∈ clq S ↔ u ∈ S ∧ v ∈ S := by
  simp [clq]

theorem mem_star {v u : V} {N : Finset V} (h : u ∈ N) : s(v, u) ∈ star v N := ⟨u, h, rfl⟩

theorem star_mono (v : V) {N M : Finset V} (h : N ⊆ M) : star v N ⊆ star v M :=
  Set.image_mono (by exact_mod_cast h)

theorem clq_mono {S T : Finset V} (h : S ⊆ T) : clq S ⊆ clq T := fun _ he x hx => h (he x hx)

theorem avoids_clq {v : V} {S : Finset V} (h : v ∉ S) : Avoids v (clq S) :=
  fun _ he hv => h (he v hv)

theorem Avoids.mono {v : V} {E F : Set (Sym2 V)} (h : Avoids v F) (hE : E ⊆ F) : Avoids v E :=
  fun e he => h e (hE he)

theorem Avoids.union {v : V} {E F : Set (Sym2 V)} (h : Avoids v E) (h' : Avoids v F) :
    Avoids v (E ∪ F) := fun e he => he.elim (h e) (h' e)

/-! ## Adding vectors that are independent under a projection -/

theorem finrank_sup_of_proj {W U ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup U] [Module ℝ U] [Fintype ι] (π : W →ₗ[ℝ] U) (L : Submodule ℝ W)
    (hL : L ≤ LinearMap.ker π) (x : ι → W) (hx : LinearIndependent ℝ (fun i => π (x i))) :
    finrank ℝ ↥(L ⊔ span ℝ (Set.range x)) = finrank ℝ L + Fintype.card ι := by
  have hx' : LinearIndependent ℝ x := LinearIndependent.of_comp π hx
  have hinf : L ⊓ span ℝ (Set.range x) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy'
    have h0 : ∑ i, c i • π (x i) = 0 := by
      have := LinearMap.mem_ker.1 (hL hy)
      simpa using this
    have hc := Fintype.linearIndependent_iff.1 hx c h0
    simp [hc]
  have h := Submodule.finrank_sup_add_finrank_inf_eq L (span ℝ (Set.range x))
  rw [hinf, finrank_bot, add_zero, finrank_span_eq_card hx'] at h
  exact h

/-- The part of a vector at the vertex `v`. -/
def atv (d : ℕ) (v : V) : (V × Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun w := fun i => w (v, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem atv_rowFun (p : Cfg d V) {v u : V} (h : v ≠ u) : atv d v (rowFun p v u) = p v - p u := by
  ext i
  simp [atv, rowFun, h]

theorem atv_rowFun_ne (p : Cfg d V) {v a b : V} (ha : v ≠ a) (hb : v ≠ b) :
    atv d v (rowFun p a b) = 0 := by
  ext i
  simp [atv, rowFun, ha, hb]

theorem Avoids.le_ker {v : V} {E : Set (Sym2 V)} (h : Avoids v E) (p : Cfg d V) :
    rs p E ≤ LinearMap.ker (atv d v) := by
  rw [rs_le]
  intro e he
  have := h e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff, not_or] at this
    exact atv_rowFun_ne p this.1 this.2

theorem rs_star (p : Cfg d V) (v : V) (N : Finset V) :
    rs p (star v N) = span ℝ (Set.range fun u : N => rowFun p v u) := by
  rw [rs, star, Set.image_image]
  congr 1
  ext w
  simp

/-- If the differences are independent, a star adds its size to the rank. -/
theorem rk_star_of_indep {p : Cfg d V} {v : V} {E : Set (Sym2 V)} (hE : Avoids v E)
    {N : Finset V} (hv : v ∉ N) (hN : LinearIndependent ℝ (fun u : N => p v - p u)) :
    rk p (E ∪ star v N) = rk p E + N.card := by
  rw [rk, rs_union, rs_star, finrank_sup_of_proj (atv d v) _ (hE.le_ker p), Fintype.card_coe]
  · rfl
  · convert hN using 2 with u
    exact atv_rowFun p (fun h => hv (h ▸ u.2))

theorem linearIndependent_single {ι : Type*} [Fintype ι] (e : ι → Fin d)
    (he : Function.Injective e) :
    LinearIndependent ℝ (fun u : ι => (Pi.single (e u) 1 : Fin d → ℝ)) :=
  (Pi.linearIndependent_single_one (Fin d) ℝ).comp e he

theorem exists_inj {ι : Type*} [Fintype ι] (h : Fintype.card ι ≤ d) :
    ∃ e : ι → Fin d, Function.Injective e := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin d) (by simpa using h)
  exact ⟨e, e.injective⟩

theorem gen_indep {p : Cfg d V} (hp : IsGen p) {v : V} {N : Finset V} (hv : v ∉ N)
    (hN : N.card ≤ d) : LinearIndependent ℝ (fun u : N => p v - p u) := by
  obtain ⟨e, he⟩ := exists_inj (ι := N) (d := d) (by simpa using hN)
  let q : V × Fin d → ℝ := fun x =>
    if h : x.1 ∈ N then - (Pi.single (e ⟨x.1, h⟩) 1 : Fin d → ℝ) x.2 else 0
  have h1 := linearIndependent_generic
    (fun (u : N) (k : Fin d) => (MvPolynomial.X (v, k) - MvPolynomial.X (u.1, k) :
      MvPolynomial (V × Fin d) ℚ)) q _ hp (by
        convert linearIndependent_single e he using 1
        funext u k
        simp [q, hv])
  convert h1 using 1
  funext u k
  simp

/-- (F1), the 0-extension. -/
theorem rk_star {p : Cfg d V} (hp : IsGen p) {v : V} {E : Set (Sym2 V)} (hE : Avoids v E)
    {N : Finset V} (hv : v ∉ N) (hN : N.card ≤ d) :
    rk p (E ∪ star v N) = rk p E + N.card :=
  rk_star_of_indep hE hv (gen_indep hp hv hN)

theorem rk_star_min {p : Cfg d V} (hp : IsGen p) {v : V} {E : Set (Sym2 V)} (hE : Avoids v E)
    {N : Finset V} (hv : v ∉ N) :
    rk p E + min N.card d ≤ rk p (E ∪ star v N) := by
  obtain ⟨M, hM, hc⟩ := Finset.exists_subset_card_eq (min_le_left N.card d)
  rw [← hc, ← rk_star hp hE (fun h => hv (hM h)) (hc.trans_le (min_le_right _ _))]
  exact rk_mono p (Set.union_subset_union_right _ (star_mono v hM))

theorem rk_star_le (p : Cfg d V) (v : V) (E : Set (Sym2 V)) (N : Finset V) :
    rk p (E ∪ star v N) ≤ rk p E + N.card := by
  rw [rk, rs_union]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  rw [rs_star]
  exact (finrank_range_le_card _).trans (by simp)

theorem rk_insert_of_notMem {p : Cfg d V} {E : Set (Sym2 V)} {e : Sym2 V}
    (h : row p e ∉ rs p E) : rk p (E ∪ {e}) = rk p E + 1 := by
  have h1 : rs p E < rs p (E ∪ {e}) :=
    lt_of_le_of_ne (rs_mono p Set.subset_union_left)
      fun h' => h (h' ▸ row_mem (Set.mem_union_right _ rfl))
  have h2 := Submodule.finrank_lt_finrank_of_lt h1
  have h3 : rk p (E ∪ {e}) ≤ rk p E + 1 := by
    rw [rk, rs_union]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    rw [rs, Set.image_singleton]
    exact (finrank_span_le_card _).trans (by simp)
  exact le_antisymm h3 h2

/-- (F2), the 1-extension. -/
theorem rk_star_ext {p : Cfg d V} (hp : IsGen p) {v : V} {E : Set (Sym2 V)} (hE : Avoids v E)
    {N : Finset V} (hv : v ∉ N) (hN : N.card = d + 1) {a b : V} (ha : a ∈ N) (hb : b ∈ N)
    (hab : a ≠ b) (hl : row p s(a, b) ∉ rs p E) :
    rk p E + (d + 1) ≤ rk p (E ∪ star v N) := by
  have hva : v ≠ a := fun h => hv (h ▸ ha)
  have hvb : v ≠ b := fun h => hv (h ▸ hb)
  set q : Cfg d V := Function.update p v ((1 / 2 : ℝ) • (p a + p b)) with hq
  have hqv : q v = (1 / 2 : ℝ) • (p a + p b) := by simp [hq]
  have hqu : ∀ u, u ≠ v → q u = p u := fun u hu => by simp [hq, hu]
  have hrow : ∀ e : Sym2 V, v ∉ e → row q e = row p e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mem_iff, not_or] at he
      ext z
      simp [rowFun, hqu x (Ne.symm he.1), hqu y (Ne.symm he.2)]
  have hvab : v ∉ s(a, b) := by simp [hva, hvb]
  have hE' : Avoids v (E ∪ {s(a, b)}) := by
    rintro e (he | he)
    · exact hE e he
    · rw [Set.mem_singleton_iff.1 he]; exact hvab
  have hrs : rs q (E ∪ {s(a, b)}) = rs p (E ∪ {s(a, b)}) := by
    unfold rs
    congr 1
    exact Set.image_congr fun e he => hrow e (hE' e he)
  -- independence of the new rows at the special position
  have hNe : (N.erase b).card = d := by rw [Finset.card_erase_of_mem hb, hN]; rfl
  obtain ⟨e, he⟩ := exists_inj (ι := ↥(N.erase b)) (d := d) (by rw [Fintype.card_coe, hNe])
  have ha' : a ∈ N.erase b := Finset.mem_erase.2 ⟨hab, ha⟩
  let z : V × Fin d → ℝ := fun x =>
    if h : x.1 ∈ N.erase b then - (Pi.single (e ⟨x.1, h⟩) 1 : Fin d → ℝ) x.2 else
      (Pi.single (e ⟨a, ha'⟩) 1 : Fin d → ℝ) x.2
  have hind : LinearIndependent ℝ (fun u : ↥(N.erase b) => q v - q u) := by
    have h1 := linearIndependent_generic
      (fun (u : ↥(N.erase b)) (k : Fin d) => (MvPolynomial.C (1 / 2 : ℚ) *
        (MvPolynomial.X (a, k) + MvPolynomial.X (b, k)) - MvPolynomial.X (u.1, k) :
        MvPolynomial (V × Fin d) ℚ)) z _ hp (by
          convert linearIndependent_single e he using 1
          funext u k
          have hu := u.2
          simp only [z, map_sub, map_mul, map_add, MvPolynomial.aeval_X, ha', hu, dite_true,
            Finset.notMem_erase, dite_false]
          ring)
    convert h1 using 1
    funext u k
    have hu : u.1 ≠ v := fun h => hv (h ▸ Finset.mem_of_mem_erase u.2)
    simp [hqv, hqu _ hu, mul_add]
  have h1 := rk_star_of_indep hE' (fun h => hv (Finset.mem_of_mem_erase h)) hind
  have h2 : rk q (E ∪ {s(a, b)}) = rk p E + 1 := by
    rw [rk, hrs]; exact rk_insert_of_notMem hl
  have h3 : rs q (E ∪ {s(a, b)} ∪ star v (N.erase b)) ≤ rs q (E ∪ star v N) := by
    rw [rs_le]
    rintro f ((hf | hf) | hf)
    · exact row_mem (Or.inl hf)
    · rw [Set.mem_singleton_iff.1 hf]
      have : row q s(a, b) = (2 : ℝ) • (row q s(v, a) + row q s(v, b)) := by
        ext x
        simp only [row_mk, rowFun, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hqv,
          hqu a (Ne.symm hva), hqu b (Ne.symm hvb)]
        ring
      rw [this]
      exact smul_mem _ _ (add_mem (row_mem (Or.inr (mem_star ha))) (row_mem (Or.inr (mem_star hb))))
    · exact row_mem (Or.inr (star_mono v (Finset.erase_subset _ _) hf))
  have h4 : rk q (E ∪ star v N) ≤ rk p (E ∪ star v N) := rk_le_gen hp q _
  have h5 := Submodule.finrank_mono h3
  unfold rk at *
  omega

/-! ## Complete graphs -/

theorem stress_identity {ι : Type*} (T : Finset ι) (l a b : ι → ℝ) (h0 : ∑ x ∈ T, l x = 0)
    (h1 : ∑ x ∈ T, l x * a x = 0) :
    ∑ x ∈ T, ∑ y ∈ T, l x * l y * ((a x - a y) * (b x - b y)) = 0 := by
  have e : ∀ x ∈ T, ∑ y ∈ T, l x * l y * ((a x - a y) * (b x - b y)) =
      l x * a x * b x * ∑ y ∈ T, l y - l x * a x * ∑ y ∈ T, l y * b y
        - l x * b x * ∑ y ∈ T, l y * a y + l x * ∑ y ∈ T, l y * a y * b y := by
    intro x _
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl e]
  simp only [h0, h1, mul_zero, zero_sub, sub_zero, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, zero_mul, neg_zero, add_zero]

/-- Two vertices that are joined to the same `d` pairwise adjacent vertices are linked. -/
theorem link_of_base {p : Cfg d V} (hp : IsGen p) {S : Finset V} (hS : S.card = d) {v w : V}
    (hv : v ∉ S) (hw : w ∉ S) (hvw : v ≠ w) :
    row p s(v, w) ∈ rs p (clq S ∪ star v S ∪ star w S) := by
  have hwS : v ∉ insert w S := by simp [hvw, hv]
  -- an affine dependence of the `d + 2` points
  have hdep : ¬ LinearIndependent ℝ (fun u : ↥(insert w S) => p v - p u) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hw] at this
    simp [hS] at this
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc, i, hi⟩ := hdep
  let l0 : V → ℝ := fun u => if h : u ∈ insert w S then c ⟨u, h⟩ else 0
  have hl0 : ∑ u ∈ insert w S, l0 u • (p v - p u) = 0 := by
    rw [← hc, ← Finset.sum_coe_sort (insert w S)]
    exact Finset.sum_congr rfl fun u _ => by simp only [l0, u.2, dite_true]
  have hl0i : l0 i.1 ≠ 0 := by simpa only [l0, i.2, dite_true] using hi
  have hwne : l0 w ≠ 0 := by
    intro h0
    rw [Finset.sum_insert hw, h0, zero_smul, zero_add, ← Finset.sum_coe_sort S] at hl0
    have := Fintype.linearIndependent_iff.1 (gen_indep hp hv hS.le) (fun u => l0 u) hl0
    rcases Finset.mem_insert.1 i.2 with h | h
    · exact hl0i (by rw [h]; exact h0)
    · exact hl0i (this ⟨i, h⟩)
  have hsne : ∑ u ∈ insert w S, l0 u ≠ 0 := by
    intro h0
    have h1 : ∑ u ∈ S, l0 u • (p w - p u) = 0 := by
      have h2 : ∑ u ∈ insert w S, l0 u • (p w - p u) = 0 := by
        have : ∑ u ∈ insert w S, l0 u • (p w - p u) =
            ∑ u ∈ insert w S, l0 u • (p v - p u) + (∑ u ∈ insert w S, l0 u) • (p w - p v) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by rw [← smul_add]; congr 1; abel
        rw [this, hl0, h0, zero_smul, add_zero]
      rw [Finset.sum_insert hw, sub_self, smul_zero, zero_add] at h2
      exact h2
    rw [← Finset.sum_coe_sort S] at h1
    have h3 := Fintype.linearIndependent_iff.1 (gen_indep hp hw hS.le) (fun u => l0 u) h1
    apply hwne
    rw [Finset.sum_insert hw, Finset.sum_eq_zero fun u hu => h3 ⟨u, hu⟩, add_zero] at h0
    exact h0
  set T := insert v (insert w S)
  let l : V → ℝ := fun u => if u = v then - ∑ u ∈ insert w S, l0 u else l0 u
  have hlv : l v = - ∑ u ∈ insert w S, l0 u := by simp [l]
  have hlu : ∀ u ∈ insert w S, l u = l0 u := fun u hu => by
    have : u ≠ v := fun h => hwS (h ▸ hu)
    simp [l, this]
  have e0 : ∑ u ∈ T, l u = 0 := by
    rw [Finset.sum_insert hwS, hlv, Finset.sum_congr rfl hlu]; ring
  have e1 : ∀ k, ∑ u ∈ T, l u * p u k = 0 := by
    intro k
    have := congrFun hl0 k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, Pi.zero_apply] at this
    have h2 : ∑ u ∈ insert w S, l u * p u k = ∑ u ∈ insert w S, l0 u * p u k :=
      Finset.sum_congr rfl fun u hu => by rw [hlu u hu]
    rw [Finset.sum_insert hwS, hlv, h2]
    linarith
  unfold rs
  rw [mem_span_iff_dot]
  intro m hm
  have hz : ∀ x ∈ T, ∀ y ∈ T, ¬ (x = v ∧ y = w) → ¬ (x = w ∧ y = v) →
      rowFun p x y ⬝ᵥ m = 0 := by
    have hm' : ∀ x y, s(x, y) ∈ clq S ∪ star v S ∪ star w S → rowFun p x y ⬝ᵥ m = 0 :=
      fun x y h => hm _ ⟨_, h, rfl⟩
    have hsw : ∀ x y, rowFun p x y = rowFun p y x := fun x y => by
      rw [← row_mk, ← row_mk, Sym2.eq_swap]
    have hself : ∀ x, rowFun p x x ⬝ᵥ m = 0 := fun x => by rw [rowFun_self, zero_dotProduct]
    intro x hx y hy h1 h2
    simp only [T, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact hself _
    · exact absurd ⟨rfl, rfl⟩ h1
    · exact hm' _ _ (Or.inl (Or.inr (mem_star hy)))
    · exact absurd ⟨rfl, rfl⟩ h2
    · exact hself _
    · exact hm' _ _ (Or.inr (mem_star hy))
    · rw [hsw]; exact hm' _ _ (Or.inl (Or.inr (mem_star hx)))
    · rw [hsw]; exact hm' _ _ (Or.inr (mem_star hx))
    · exact hm' _ _ (Or.inl (Or.inl (by simp [hx, hy])))
  have hsum : ∑ x ∈ T, ∑ y ∈ T, l x * l y * (rowFun p x y ⬝ᵥ m) = 0 := by
    have : ∀ x y, l x * l y * (rowFun p x y ⬝ᵥ m) =
        ∑ k, l x * l y * ((p x k - p y k) * (m (x, k) - m (y, k))) := by
      intro x y
      rw [rowFun_dot, dotProduct, Finset.mul_sum]
      rfl
    simp only [this]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ =>
      stress_identity T l (fun x => p x k) (fun x => m (x, k)) e0 (e1 k)
  have hvT : v ∈ T := by simp [T]
  have hwT : w ∈ T := by simp [T]
  have hsum2 : ∑ x ∈ T, ∑ y ∈ T, l x * l y * (rowFun p x y ⬝ᵥ m) =
      l v * l w * (rowFun p v w ⬝ᵥ m) + l w * l v * (rowFun p w v ⬝ᵥ m) := by
    rw [← Finset.add_sum_erase _ _ hvT,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hvw.symm, hwT⟩)]
    rw [Finset.sum_eq_single_of_mem w hwT, Finset.sum_eq_single_of_mem v hvT,
      Finset.sum_eq_zero, add_zero]
    · intro x hx
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_erase] at hx
      rw [hz x hx.2.2 y hy (fun h => hx.2.1 h.1) (fun h => hx.1 h.1), mul_zero]
    · intro y hy hne
      rw [hz w hwT y hy (fun h => hvw h.1.symm) (fun h => hne h.2), mul_zero]
    · intro y hy hne
      rw [hz v hvT y hy (fun h => hne h.2) (fun h => hvw h.1), mul_zero]
  have hswap : rowFun p w v = rowFun p v w := by rw [← row_mk, ← row_mk, Sym2.eq_swap]
  rw [hsum, hswap] at hsum2
  have hne : l v * l w ≠ 0 := by
    rw [hlv, hlu w (Finset.mem_insert_self _ _)]
    exact mul_ne_zero (neg_ne_zero.2 hsne) hwne
  rw [row_mk]
  have : 2 * (l v * l w) * (rowFun p v w ⬝ᵥ m) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hne)
  · exact h

/-- (F3) for spans: a vertex joined to `d` vertices of a clique is linked to the whole clique. -/
theorem link_clique {p : Cfg d V} (hp : IsGen p) {E : Set (Sym2 V)} {K N : Finset V}
    (hK : clq K ⊆ {e | row p e ∈ rs p E}) (hNK : N ⊆ K) (hN : d ≤ N.card) {v : V} (hv : v ∉ K)
    (hs : ∀ u ∈ N, row p s(v, u) ∈ rs p E) {w : V} (hw : w ∈ K) : row p s(v, w) ∈ rs p E := by
  obtain ⟨S, hSN, hS⟩ := Finset.exists_subset_card_eq hN
  by_cases hwS : w ∈ S
  · exact hs w (hSN hwS)
  have h := link_of_base hp hS (v := v) (w := w) (fun h => hv (hNK (hSN h))) hwS
    (fun h => hv (h ▸ hw))
  refine (rs_le.2 ?_) h
  rintro e ((he | he) | he)
  · exact hK (clq_mono (hSN.trans hNK) he)
  · obtain ⟨u, hu, rfl⟩ := he
    exact hs u (hSN (by exact_mod_cast hu))
  · obtain ⟨u, hu, rfl⟩ := he
    exact hK (mem_clq.2 ⟨hw, hNK (hSN (by exact_mod_cast hu))⟩)

theorem rs_clq_insert (p : Cfg d V) (v : V) (S : Finset V) :
    rs p (clq (insert v S)) = rs p (clq S ∪ star v S) := by
  apply le_antisymm
  · rw [rs_le]
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_clq, Finset.mem_insert, Finset.mem_insert] at he
      obtain ⟨rfl | hx, rfl | hy⟩ := he
      · rw [row_mk, rowFun_self]; exact zero_mem _
      · exact row_mem (Or.inr (mem_star hy))
      · rw [Sym2.eq_swap]; exact row_mem (Or.inr (mem_star hx))
      · exact row_mem (Or.inl (mem_clq.2 ⟨hx, hy⟩))
  · refine rs_mono p (Set.union_subset (clq_mono (Finset.subset_insert _ _)) ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact mem_clq.2 ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (by exact_mod_cast hu)⟩

/-- The rank of a complete graph on `n` vertices in dimension `d`. -/
def R (d n : ℕ) : ℕ := ∑ i ∈ Finset.range n, min i d

theorem R_succ (d n : ℕ) : R d (n + 1) = R d n + min n d := Finset.sum_range_succ _ _

theorem R_small {d n : ℕ} (h : n ≤ d + 1) : 2 * R d n = n * (n - 1) := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [R_succ, mul_add, ih (by omega), min_eq_left (by omega)]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring

theorem R_large {d n : ℕ} (h : d ≤ n) : 2 * R d n + d * (d + 1) = 2 * d * n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [R_small (by omega)]
    cases d with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring
  | succ n hn ih => rw [R_succ, min_eq_right hn]; linarith

theorem R_dim_succ (d n : ℕ) : R (d + 1) (n + 1) = R d n + n := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [R_succ, ih, R_succ d n]
    rcases le_total n d with h | h
    · rw [min_eq_left h, min_eq_left (by omega)]
    · rw [min_eq_right h, min_eq_right (by omega)]; ring

theorem rk_clq {p : Cfg d V} (hp : IsGen p) (S : Finset V) : rk p (clq S) = R d S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have : clq (∅ : Finset V) = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y => simp
    rw [this, rk, rs, Set.image_empty, span_empty, finrank_bot]
    rfl
  | insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, R_succ, ← ih, rk, rs_clq_insert]
    apply le_antisymm
    · rcases le_total S.card d with h | h
      · rw [min_eq_left h]; exact rk_star_le p v _ S
      · rw [min_eq_right h]
        obtain ⟨N, hN, hc⟩ := Finset.exists_subset_card_eq h
        have : rs p (clq S ∪ star v S) ≤ rs p (clq S ∪ star v N) := by
          rw [rs_le]
          rintro e (he | ⟨u, hu, rfl⟩)
          · exact row_mem (Or.inl he)
          · exact link_clique hp (fun e he => row_mem (Or.inl he)) hN hc.ge hv
              (fun u hu => row_mem (Or.inr (mem_star hu))) (by exact_mod_cast hu)
        refine (Submodule.finrank_mono this).trans ?_
        exact (rk_star_le p v _ N).trans_eq (by rw [hc])
    · exact rk_star_min hp (avoids_clq hv) hv

theorem rk_le_R (p : Cfg d V) {E : Set (Sym2 V)} {S : Finset V} (h : E ⊆ clq S) :
    rk p E ≤ R d S.card := by
  obtain ⟨g, hg⟩ := exists_isGen d V
  rw [← rk_clq hg]
  exact (rk_mono p h).trans (rk_le_gen hg p _)

/-! ## Rigid graphs -/

theorem clq_univ : clq (Finset.univ : Finset V) = Set.univ := by
  ext e; simp [clq]

theorem infRigid_iff_mem (G : SimpleGraph V) (p : Cfg d V) :
    InfRigid G p ↔ ∀ u v, row p s(u, v) ∈ rs p G.edgeSet := by
  constructor
  · intro h u v
    unfold rs
    rw [mem_span_iff_dot]
    intro m hm
    rw [row_mk, rowFun_dot]
    refine h (fun u i => m (u, i)) (fun a b hab => ?_) u v
    have := hm _ ⟨s(a, b), hab, rfl⟩
    rwa [row_mk, rowFun_dot] at this
  · intro h m hm u v
    have h1 := h u v
    unfold rs at h1
    rw [mem_span_iff_dot] at h1
    have := h1 (fun x => m x.1 x.2) ?_
    · rwa [row_mk, rowFun_dot] at this
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ a b => rw [row_mk, rowFun_dot]; exact hm a b he

theorem infRigid_iff_rk (G : SimpleGraph V) {p : Cfg d V} (hp : IsGen p) :
    InfRigid G p ↔ rk p G.edgeSet = R d (Fintype.card V) := by
  rw [infRigid_iff_mem, ← Finset.card_univ, ← rk_clq hp, clq_univ]
  constructor
  · intro h
    refine le_antisymm (rk_mono p (Set.subset_univ _)) (Submodule.finrank_mono ?_)
    rw [rs_le]
    intro e _
    induction e using Sym2.ind with
    | _ a b => exact h a b
  · intro h u v
    rw [rs_eq_of_rk (Set.subset_univ _) h.ge]
    exact row_mem (Set.mem_univ _)

/-- Rigidity can be tested at one generic configuration, by the rank. -/
theorem isRigid_iff_rk (G : SimpleGraph V) {p : Cfg d V} (hp : IsGen p) :
    IsRigid d G ↔ rk p G.edgeSet = R d (Fintype.card V) := by
  constructor
  · exact fun h => (infRigid_iff_rk G hp).1 (h p hp)
  · intro h q hq
    rw [infRigid_iff_rk G hq, rk_gen_eq hq hp, h]

end CodegreeRigidity
