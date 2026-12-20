import Conjectures.UnavoidableBranching
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Lower bound for dense unavoidable hypergraphs

Count colourings that give each vertex of an edge a prescribed colour.
The resulting partite family has enough edges for the conditional
embedding argument, with a loss depending only on the uniformity.
-/

namespace UnavoidablePartite
open Finset UnavoidablePruning UnavoidableBranching
open scoped Classical
noncomputable section

variable {Ω : Type*} {r n e : ℕ} {H : Finset (Finset Ω)} {c : ℝ}

def edge (x : Fin r → Ω) := univ.image x

private theorem color_count [Fintype Ω] (a : Finset Ω) (π : a ≃ Fin r) :
    Fintype.card (Ω → Fin r) ≤ r^r *
      (univ.filter fun f : Ω → Fin r => ∀ i, f (π.symm i) = i).card := by
  let C := univ.filter fun f : Ω → Fin r => ∀ i, f (π.symm i) = i
  let fix (f : Ω → Fin r) (z : Ω) := if h : z ∈ a then π ⟨z,h⟩ else f z
  have hc (f : Ω → Fin r) : fix f ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    simp [fix,(π.symm i).property]
  let code (f : Ω → Fin r) : (Fin r → Fin r) × C :=
    (fun i => f (π.symm i),⟨fix f,hc f⟩)
  have hinj : Function.Injective code := by
    intro f g h
    funext z
    by_cases hz : z ∈ a
    · have ht := congrFun (congrArg Prod.fst h) (π ⟨z,hz⟩)
      simpa [code] using ht
    have ht := congrFun (congrArg Subtype.val (congrArg Prod.snd h)) z
    simpa [code,fix,hz] using ht
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_prod,Fintype.card_fun (α := Fin r),Fintype.card_fin,Fintype.card_coe] at h
  exact h

/-- Every simple r-uniform family admits a partite subfamily, written
as tuples, retaining at least one out of every r^r edges. -/
theorem extract [Fintype Ω] (hr : 0 < r) (hu : ∀ a ∈ H, a.card = r) :
    ∃ S : Finset (Fin r → Ω), H.card ≤ r^r*S.card ∧ Partite S ∧ ∀ x ∈ S, edge x ∈ H := by
  let π (a : H) : a.val ≃ Fin r := Finset.equivFinOfCardEq (hu _ a.property)
  let tuple (a : H) (i : Fin r) := ((π a).symm i).val
  have he (a : H) : edge (tuple a) = a.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact ((π a).symm i).property
    intro hz
    exact mem_image.mpr ⟨π a ⟨z,hz⟩,mem_univ _,by simp [tuple]⟩
  have hi : Function.Injective tuple := by
    intro a b hab
    exact Subtype.ext ((he a).symm.trans ((congrArg edge hab).trans (he b)))
  let ok (f : Ω → Fin r) (a : H) := ∀ i, f (tuple a i) = i
  let G (f : Ω → Fin r) := univ.filter (ok f)
  let C (a : H) := univ.filter (fun f => ok f a)
  let M := Fintype.card (Ω → Fin r)
  have hne : (univ : Finset (Ω → Fin r)).Nonempty := ⟨fun _ => ⟨0,hr⟩,mem_univ _⟩
  have hm : 0 < M := by simpa [M] using card_pos.mpr hne
  obtain ⟨f,_,hf⟩ := exists_max_image univ (fun g => (G g).card) hne
  have heq : ∑ a, (C a).card = ∑ g, (G g).card := by
    simp only [C,G,card_filter]
    exact sum_comm
  have hs : H.card ≤ r^r * (G f).card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      M * H.card = ∑ _a : H, M := by simp [mul_comm]
      _ ≤ ∑ a, r^r * (C a).card := sum_le_sum fun a _ => color_count a.val (π a)
      _ = r^r * ∑ g, (G g).card := by rw [← mul_sum,heq]
      _ ≤ r^r * ∑ _g : Ω → Fin r, (G f).card :=
        Nat.mul_le_mul_left _ (sum_le_sum hf)
      _ = M * (r^r * (G f).card) := by rw [sum_const,card_univ,smul_eq_mul,mul_left_comm]
  refine ⟨(G f).image tuple,?_,?_,?_⟩
  · rwa [card_image_of_injective _ hi]
  · intro x hx y hy i j h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ((mem_filter.mp ha).2 i).symm.trans ((congrArg f h).trans ((mem_filter.mp hb).2 j))
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  rw [he]
  exact a.property

/-- A path gives an edge of the host. Equality of two path labels
holds precisely for two occurrences of the same nonroot node. -/
def Contains (H : Finset (Finset Ω)) (r : ℕ) (ms : List ℕ) : Prop :=
  ∃ f : Leaf ms ↪ Finset Ω, ∃ v : Leaf ms → Fin r → Ω,
    (∀ p, f p ∈ H ∧ f p = edge (v p)) ∧
    ∀ i j : Fin r, ∀ p q, v p i = v q j ↔ i = j ∧ same ms (i.val+1) p q

private theorem contains_of_order {S : Finset (Fin r → Ω)} {ms : List ℕ}
    (hp : Partite S) (he : ∀ x ∈ S, edge x ∈ H)
    (π : Equiv.Perm (Fin r)) (g : Leaf ms ↪ (Fin r → Ω)) (hg : ∀ p, g p ∈ S)
    (h : ∀ i j : Fin r, ∀ p q, g p (π i) = g q (π j) ↔
      i = j ∧ same ms (i.val+1) p q) : Contains H r ms := by
  have hinj : Function.Injective (fun p => edge (g p)) := by
    intro p q h'
    apply g.injective
    funext i
    have hm : g p i ∈ edge (g q) := by
      rw [← (show edge (g p) = edge (g q) from h')]
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    have hi := hp _ (hg q) _ (hg p) j i hj
    subst j
    exact hj.symm
  refine ⟨⟨_,hinj⟩,fun p i => g p (π i),fun p => ⟨he _ (hg p),?_⟩,h⟩
  change edge (g p) = _
  ext z
  constructor
  · intro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨π.symm j,mem_univ _,by simp⟩
  intro hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (mem_univ (π j))

def density (r n e : ℕ) :=
  min 1 (((r:ℝ)*Real.log n - Real.log e) / Real.log n)

def error (r : ℕ) (c : ℝ) := (r:ℝ)*Real.log r + max 0 (-Real.log c)

theorem error_nonneg (r : ℕ) (c : ℝ) : 0 ≤ error r c :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (le_max_left _ _)

private theorem density_pos (hr : 2 ≤ r) (hn : 1 < n) (he : 0 < e) (hu : e ≤ n.choose r) :
    0 < density r n e := by
  have hl := Nat.choose_lt_pow (n := n) (by omega) hr
  have hs := Real.log_lt_log (Nat.cast_pos.mpr he : (0:ℝ) < e)
    (show (e:ℝ) < (n:ℝ)^r by exact_mod_cast hu.trans_lt hl)
  rw [Real.log_pow] at hs
  exact lt_min zero_lt_one (div_pos (sub_pos.mpr hs)
    (Real.log_pos (by exact_mod_cast hn)))

private theorem density_range (hr : 2 ≤ r) (hn : 1 < n) (hc : 0 < c)
    (he : c * (n:ℝ)^(r-1) ≤ e) :
    Real.log e ≤ ((r:ℝ)-density r n e)*Real.log n ∧
    (r:ℝ)*Real.log n - Real.log e ≤ density r n e * Real.log n + max 0 (-Real.log c) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  have h := Real.log_le_log (mul_pos hc (pow_pos hp (r-1))) he
  rw [Real.log_mul hc.ne' (pow_pos hp _).ne',Real.log_pow,
    Nat.cast_sub (by omega),Nat.cast_one] at h
  unfold density
  constructor
  · have h₁ := (le_div_iff₀ hl).mp
      (min_le_right 1 (((r:ℝ)*Real.log n - Real.log e) / Real.log n))
    linarith
  rcases le_total 1 (((r:ℝ)*Real.log n - Real.log e) / Real.log n) with h'|h'
  · rw [min_eq_left h']
    linarith [le_max_right (0:ℝ) (-Real.log c)]
  rw [min_eq_right h',div_mul_cancel₀ _ hl.ne']
  exact le_add_of_nonneg_right (le_max_left _ _)

private theorem density_cost {M : ℕ} (hr : 2 ≤ r) (hn : 1 < n) (hc : 0 < c)
    (he : c * (n:ℝ)^(r-1) ≤ e) (he' : 0 < e) (hm : 0 < M) (hs : e ≤ r^r * M) :
    Real.log ((n:ℝ)^r / M) ≤ density r n e * Real.log n + error r c := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have h := Real.log_le_log (Nat.cast_pos.mpr he' : (0:ℝ) < e)
    (show (e:ℝ) ≤ (r:ℝ)^r * M by exact_mod_cast hs)
  rw [Real.log_mul (pow_pos hr' _).ne' hm'.ne',Real.log_pow] at h
  rw [Real.log_div (pow_pos hn' _).ne' hm'.ne',Real.log_pow,error]
  linarith only [h,(density_range hr hn hc he).2]

def target (r n e : ℕ) :=
  min ((e:ℝ)^((r:ℝ)/((r:ℝ)-1)) / (n:ℝ)^((r:ℝ)-1+1/((r:ℝ)-1)))
    ((e:ℝ)^((1:ℝ)/r))

private theorem compare_powers {x y a z : ℝ} (hx : 1 < x) (hy : 0 < y)
    (ha : 1 < a) (hz : Real.log y ≤ (a-z)*Real.log x) :
    min (y^(a/(a-1)) / x^(a-1+1/(a-1))) (y^(1/a)) ≤
      x^min (1-z/a) (2-a*z/(a-1)) := by
  have hp := zero_lt_one.trans hx
  have h₁ := zero_lt_one.trans ha
  have h₂ := sub_pos.mpr ha
  rcases le_total (1-z/a) (2-a*z/(a-1)) with h|h
  · rw [min_eq_left h]
    apply le_trans (min_le_right _ _)
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hp _),
      Real.log_rpow hy,Real.log_rpow hp]
    field_simp
    linarith only [hz]
  rw [min_eq_right h]
  apply le_trans (min_le_left _ _)
  rw [← Real.log_le_log_iff (div_pos (Real.rpow_pos_of_pos hy _)
    (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hp _),
    Real.log_div (Real.rpow_pos_of_pos hy _).ne' (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hy,Real.log_rpow hp,Real.log_rpow hp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hz h₁.le]

/-- The same tree works for every n-vertex host with at least e edges.
The order and labelling of its vertices may depend on the host. -/
theorem every_host [Fintype Ω] (hr : 2 ≤ r) (hn : 1 < n) (hc : 0 < c)
    (he : c * (n:ℝ)^(r-1) ≤ e) (hu : e ≤ n.choose r) (hΩ : Fintype.card Ω = n)
    (hH : e ≤ H.card) (hU : ∀ a ∈ H, a.card = r) :
    Contains H r (retained r n (density r n e) (error r c)) := by
  subst n
  have hn' : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr (by omega)
  have he' : 0 < e := Nat.cast_pos.mp ((mul_pos hc (pow_pos hn' _)).trans_le he)
  obtain ⟨S,hs,hp,hx⟩ := extract (by omega : 0 < r) hU
  have hsize := hH.trans hs
  have hm : 0 < S.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hsize
    omega
  have ht := density_cost hr hn hc he he' hm hsize
  obtain ⟨π,g,hg,h⟩ := embedded_tree hr (by omega) (card_pos.mp hm) hp
    (density_pos hr hn he' hu) (min_le_left _ _) (error_nonneg r c) ht
  exact contains_of_order hp hx π g hg h

/-- Dense lower bound in terms of the original edge count. The constant
depends only on r and the prescribed lower density c. The edge embedding
in Contains uses a different host edge for every leaf. -/
theorem tree_lower_bound (hr : 2 ≤ r) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n e : ℕ, 1 < n → c * (n:ℝ)^(r-1) ≤ e → e ≤ n.choose r →
      ∃ ms : List ℕ, ms.length = r ∧ K * target r n e ≤ (Fintype.card (Leaf ms):ℝ) ∧
        ∀ (V : Type*) [Fintype V], Fintype.card V = n → ∀ H : Finset (Finset V),
          e ≤ H.card → (∀ a ∈ H, a.card = r) → Contains H r ms := by
  let K := (factor r (error r c)/4)^r
  have hk : 0 < K := pow_pos (div_pos (factor_pos _ _) (by norm_num)) _
  refine ⟨K,hk,?_⟩
  intro n e hn he hu
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have he' := (mul_pos hc (pow_pos (zero_lt_one.trans hn') _)).trans_le he
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  refine ⟨retained r n (density r n e) (error r c),?_,?_,?_⟩
  · rw [retained,List.length_map,pattern,length_levels]
  · have h := compare_powers hn' he' hr' (density_range hr hn hc he).1
    exact (mul_le_mul_of_nonneg_left h hk.le).trans
      (path_count (by omega) hr (density_pos hr hn (Nat.cast_pos.mp he') hu) _)
  intro V _ hV H hH hU
  exact every_host hr hn hc he hu hV hH hU

private theorem edge_mem {A : Type} (g : Fin r → A) (i : Fin r) {a : A} (h : g i = a) :
    a ∈ edge g := mem_image.mpr ⟨i,mem_univ _,h⟩

private theorem edge_card {A : Type} {g : Fin r → A} (h : Function.Injective g) :
    (edge g).card = r := by rw [edge,card_image_of_injective _ h,card_univ,Fintype.card_fin]

private theorem map_edge {A B : Type} (g : Fin r → A) (u : A ↪ B) :
    (edge g).map u = edge (fun i => u (g i)) := by
  ext y
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_map.mpr ⟨g i,mem_image_of_mem _ (mem_univ i),rfl⟩

/-- Use any one realization of the tree to name its vertices. The
shared-prefix equivalence makes the induced map to every other
realization well-defined and injective. -/
theorem vertex_model {ms : List ℕ} {T : Finset (Finset (Fin n))} (hT : Contains T r ms) :
    ∃ (A : Type) (_ : Fintype A) (H : Finset (Finset A)),
      (∀ a : A, ∃ E ∈ H, a ∈ E) ∧ (∀ E ∈ H, E.card = r) ∧
      H.card = Fintype.card (Leaf ms) ∧
      ∀ S : Finset (Finset (Fin n)), Contains S r ms →
        ∃ u : A ↪ Fin n, ∀ E ∈ H, E.map u ∈ S := by
  obtain ⟨f,v,hf,hv⟩ := hT
  let label (z : Leaf ms × Fin r) := v z.1 z.2
  let A := univ.image label
  let g (p : Leaf ms) (i : Fin r) : A :=
    ⟨v p i,mem_image.mpr ⟨(p,i),mem_univ _,rfl⟩⟩
  let H := univ.image (fun p => edge (g p))
  let val : A ↪ Fin n := Function.Embedding.subtype _
  have hmap (p : Leaf ms) : (edge (g p)).map val = f p := by
    rw [map_edge,(hf p).2]
    rfl
  have hinj : Function.Injective (fun p => edge (g p)) := by
    intro p q h
    exact f.injective ((hmap p).symm.trans ((congrArg (Finset.map val) h).trans (hmap q)))
  have rep (a : A) : ∃ z, label z = a.val := by
    obtain ⟨z,_,h⟩ := mem_image.mp a.property
    exact ⟨z,h⟩
  choose repr hr using rep
  refine ⟨A,inferInstance,H,?_,?_,?_,?_⟩
  · intro a
    exact ⟨edge (g (repr a).1),mem_image_of_mem _ (mem_univ _),
      edge_mem _ (repr a).2 (Subtype.ext (hr a))⟩
  · intro E hE
    obtain ⟨p,_,rfl⟩ := mem_image.mp hE
    have hi : Function.Injective (g p) := fun i j h => ((hv i j p p).mp
      (congrArg Subtype.val h)).1
    exact edge_card hi
  · unfold H
    rw [card_image_of_injective _ hinj,card_univ]
  intro S hS
  obtain ⟨f',w,hf',hw⟩ := hS
  let u (a : A) := w (repr a).1 (repr a).2
  have hu : Function.Injective u := by
    intro a b h
    have he := (hw _ _ _ _).mp h
    have hv' : label (repr a) = label (repr b) := (hv _ _ _ _).mpr he
    exact Subtype.ext ((hr a).symm.trans (hv'.trans (hr b)))
  have ho (p : Leaf ms) (i : Fin r) : u (g p i) = w p i :=
    (hw _ _ _ _).mpr ((hv _ _ _ _).mp (hr (g p i)))
  refine ⟨⟨u,hu⟩,?_⟩
  intro E hE
  obtain ⟨p,_,rfl⟩ := mem_image.mp hE
  rw [map_edge]
  change edge (fun i => u (g p i)) ∈ S
  simp_rw [ho]
  rw [← (hf' p).2]
  exact (hf' p).1

/-- The dense lower bound, with one finite r-uniform hypergraph for
all hosts with exactly e edges. Its vertices are all incident to edges. -/
theorem lower_bound (hr : 2 ≤ r) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n e : ℕ, 1 < n → c * (n:ℝ)^(r-1) ≤ e → e ≤ n.choose r →
      ∃ (A : Type) (_ : Fintype A) (H : Finset (Finset A)),
        (∀ a : A, ∃ E ∈ H, a ∈ E) ∧ (∀ E ∈ H, E.card = r) ∧
        K * target r n e ≤ (H.card:ℝ) ∧
        ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
          ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S := by
  obtain ⟨K,hK,h⟩ := tree_lower_bound hr hc
  refine ⟨K,hK,?_⟩
  intro n e hn he hu
  obtain ⟨ms,_,hl,hall⟩ := h n e hn he hu
  let T := (univ : Finset (Fin n)).powersetCard r
  have ht : Contains T r ms := hall (Fin n) (Fintype.card_fin _) T
    (by simpa [T,card_powersetCard] using hu) (fun _ ha => (mem_powersetCard.mp ha).2)
  obtain ⟨A,hA,H,hv,hr',hcard,hcopy⟩ := vertex_model ht
  refine ⟨A,hA,H,hv,hr',?_,?_⟩
  · rw [hcard]
    exact hl
  intro S hS hsize
  exact hcopy S (hall (Fin n) (Fintype.card_fin _) S hsize.ge hS)

end
end UnavoidablePartite
