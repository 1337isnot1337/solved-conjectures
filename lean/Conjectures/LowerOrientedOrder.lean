import Conjectures.LowerOrientedSource

/-! Ordered Hamilton paths and the orientation with all chords pointing backwards. -/
namespace LowerOriented

open Prove2MeOrientedGPSpectrum OGPSol Finset

variable {V : Type*} {G : SimpleGraph V} {a b : V} {d : V → ℕ}

def PathOrder (G : SimpleGraph V) (d : V → ℕ) : Prop :=
  Function.Injective d ∧ ∀ x, 0 < d x → ∃ y, d y + 1 = d x ∧ G.Adj y x

def direct (G : SimpleGraph V) (d : V → ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ (d y = d x + 1 ∨ d y + 1 < d x)

variable [Fintype V]

/-- A single block for the path argument in the general spectrum proof. -/
def partition (p : PathOrder G d) : PD G univ where
  blk := fun _ => 0
  pos := d
  blk_le := fun _ _ => Nat.zero_le _
  inj := fun _ _ _ _ _ e => p.1 e
  pred := by
    intro x _ pos
    obtain ⟨y,h,e⟩ := p.2 x pos
    exact ⟨y,mem_univ _,rfl,h,e⟩
  endpt := fun _ _ _ _ _ _ => le_rfl

theorem direct_eq (p : PathOrder G d) : direct G d = lowE (partition p) := by
  funext x y
  simp [direct,lowE,partition]

theorem orient (p : PathOrder G d) : Orientation G (direct G d) := by
  classical
  rw [direct_eq p]
  exact lowE_orient _

theorem attains (p : PathOrder G d) (ab : a ≠ b) : gp (direct G d) = 2 := by
  classical
  rw [direct_eq p]
  apply le_antisymm
  · unfold gp
    apply csSup_le
    · exact ⟨0,∅,fun _ hx => by simp at hx,rfl⟩
    · rintro _ ⟨S,hS,rfl⟩
      simpa [partition] using block_card_le (partition p) hS 0
  · have pair : IsGP (lowE (partition p)) {a,b} := by
      intro u hu v hv w hw uv uw vw
      simp only [mem_insert,mem_singleton] at hu hv hw
      grind
    simpa [ab] using lower_bound pair

/-- A path order gives the usual permutation of all vertices. -/
theorem enumerate (p : PathOrder G d) :
    ∃ f : V ≃ Fin (Fintype.card V), ∀ x, (f x).val = d x := by
  classical
  have bound (x) : d x < Fintype.card V := by
    have get (i : Fin (d x+1)) : ∃ y, d y = i.val := by
      obtain ⟨y,_,e⟩ := down (partition p) (d x-i.val) x i.val
        (by change d x = _; omega)
      exact ⟨y,e⟩
    choose v hv using get
    have inj : Function.Injective v := fun i j eq =>
      Fin.ext ((hv i).symm.trans ((congrArg d eq).trans (hv j)))
    have h := Fintype.card_le_of_injective v inj
    rw [Fintype.card_fin] at h
    omega
  let f := fun x => (⟨d x,bound x⟩ : Fin (Fintype.card V))
  have bij := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun _ _ eq => p.1 (congrArg Fin.val eq),by simp⟩
  exact ⟨Equiv.ofBijective f bij,fun _ => rfl⟩

/-- An ordered Hamilton path lists every vertex once, with adjacent
consecutive entries. -/
def Hamilton (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ x y, (f y).val = (f x).val+1 → G.Adj x y

theorem path_iff : PathOrder G d ↔
    ∃ f : V ≃ Fin (Fintype.card V), Hamilton G f ∧ ∀ x, (f x).val = d x := by
  constructor
  · intro p
    obtain ⟨f,hf⟩ := enumerate p
    refine ⟨f,?_,hf⟩
    intro x y h
    rw [hf,hf] at h
    obtain ⟨z,e,adj⟩ := p.2 y (by omega)
    have : z = x := p.1 (by omega)
    exact this ▸ adj
  · rintro ⟨f,h,hf⟩
    constructor
    · intro x y eq
      exact f.injective (Fin.ext (by rw [hf,hf,eq]))
    · intro x pos
      have small := (f x).isLt
      rw [hf] at small
      obtain ⟨y,e⟩ := f.surjective ⟨d x - 1,by omega⟩
      have eq : d y + 1 = d x := by
        rw [← hf y,e]
        exact Nat.sub_add_cancel pos
      exact ⟨y,eq,h y x (by rw [hf,hf,eq])⟩

/-- For any source, its shortest directed distances recover the exact order. -/
theorem recover (p : PathOrder G d) (s : Source (direct G d) a) (x : V) :
    WN (direct G d) a x (d x) ∧ ∀ l, WN (direct G d) a x l → d x ≤ l := by
  classical
  have start : d a = 0 := by
    by_contra h
    obtain ⟨y,e,adj⟩ := p.2 a (Nat.pos_of_ne_zero h)
    exact s y ⟨adj,.inl e.symm⟩
  rw [direct_eq p]
  constructor
  · exact forward (partition p) _ _ _ rfl (by change d x = d a + d x; simp [start])
  · intro l u
    have := (low_bound (partition p) u).2 rfl
    change d x ≤ d a + l at this
    simpa only [start,Nat.zero_add] using this

end LowerOriented
