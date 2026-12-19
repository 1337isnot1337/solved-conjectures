import Conjectures.Asides.Xkcd2529Moment

/-! # Reflections and a quarter-turn of square-lattice walks -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical

def flipX (p : Point) : Point := (-p.1,p.2)
def flipY (p : Point) : Point := (p.1,-p.2)
def cw (p : Point) : Point := (p.2,-p.1)

structure Symmetry (f : Point → Point) : Prop where
  zero : f origin = origin
  adj : ∀ {p q}, Adj p q → Adj (f p) (f q)
  inj : Function.Injective f

theorem flipX_sym : Symmetry flipX := by
  refine ⟨rfl,?_,?_⟩
  · intro p q h
    simp only [flipX,Adj] at *
    omega
  · intro p q h
    simpa [flipX,Prod.ext_iff] using h

theorem flipY_sym : Symmetry flipY := by
  refine ⟨rfl,?_,?_⟩
  · intro p q h
    simp only [flipY,Adj] at *
    omega
  · intro p q h
    simpa [flipY,Prod.ext_iff] using h

theorem cw_sym : Symmetry cw := by
  refine ⟨rfl,?_,?_⟩
  · intro p q h
    simp only [cw,Adj] at *
    omega
  · intro p q h
    simpa [cw,Prod.ext_iff,and_comm] using h

variable {w a b : Path} {f : Point → Point} {i : ℕ}

@[simp] theorem len_map (f : Point → Point) (w : Path) : len (w.map f) = len w := by
  simp [len]

theorem Symmetry.walk (hf : Symmetry f) (hw : Valid w) : Valid (w.map f) := by
  rw [Valid,len_map,saw_iff]
  refine ⟨by rw [List.length_map,hw.walk.1],?_,?_,hw.walk.2.2.map hf.inj⟩
  · exact (List.isChain_map _).mpr (hw.walk.chain.imp fun _ _ h => hf.adj h)
  · simp [hw.walk.last,hf.zero]

theorem Symmetry.inject (hf : Symmetry f) : Function.Injective (List.map f) :=
  List.map_injective_iff.mpr hf.inj

theorem tip_map (hw : Valid w) (f : Point → Point) : tip (w.map f) = f (tip w) := by
  cases w with
  | nil => have := hw.walk.1; simp at this
  | cons => rfl

theorem pos_map (hw : Valid w) (f : Point → Point) (i : ℕ) :
    pos (w.map f) i = f (pos w i) := by
  rw [pos,len_map,site,List.getElem?_map,List.getElem?_eq_getElem (hw.index i),
    pos,site_eq (hw.index i)]
  rfl

theorem Arch.flip (h : Arch w) : Arch (w.map flipX) := by
  refine ⟨flipX_sym.walk h.1,?_,?_⟩
  · intro p hp he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact h.2.1 x hx (fun e => he (e ▸ flipX_sym.zero))
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    rw [tip_map h.1]
    exact h.2.2 x hx

theorem Atom.flip (h : Atom w) : Atom (w.map flipX) := by
  have e : renew (w.map flipX) = renew w := by
    have he (j : ℕ) : y (w.map flipX) j = y w j := by rw [y,pos_map h.1.1]; rfl
    ext i
    rw [mem_renew,mem_renew,len_map]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨g,k,l⟩
      simp only [he,len_map] at g k l
      exact ⟨g,k,l⟩
    · rintro ⟨g,k,l⟩
      constructor
      · rwa [len_map]
      · simp only [he]; exact k
      · simp only [he,len_map]; exact l
  exact ⟨h.1.flip,by rw [len_map]; exact h.2.1,by rw [e]; exact h.2.2⟩

theorem sum_reflect (n : ℕ) (F : Path → ℝ) :
    ∑ a ∈ atoms n, F (a.map flipX) = ∑ a ∈ atoms n, F a := by
  have h (a : Path) (ha : a ∈ atoms n) : a.map flipX ∈ atoms n := by
    rw [mem_atoms,len_map]
    exact ⟨(mem_atoms.mp ha).1.flip,(mem_atoms.mp ha).2⟩
  have e (a : Path) : (a.map flipX).map flipX = a := by
    simp [List.map_map,Function.comp_def,flipX]
  exact sum_bij' (fun a _ => a.map flipX) (fun a _ => a.map flipX) h h
    (fun a _ => e a) (fun a _ => e a) (fun _ _ => rfl)

end MarbleWalk.Bridges
