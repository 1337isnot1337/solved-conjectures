import Conjectures.CompoundTraceOracleBatch

/-! Row-major integer request packets. Two unary headers give the order
and the entry width. Each entry occupies exactly that many bits, low bit
first. Counters record matrix accesses and list operations. -/

namespace CompoundTrace.RandomTape.Encoding

structure Frame where
  bits : List Bool
  cells : ℕ
  work : ℕ

/-- Work counts one cell access and one shift-and-emit step per bit. -/
def word : ℕ → ℕ → Frame
  | 0, _ => ⟨[],1,1⟩
  | b+1, x =>
    let t := word b (x/2)
    ⟨decide (x%2 = 1) :: t.bits,t.cells,t.work+1⟩

/-- Count one join and both traversals of the first list, for append and length. -/
def join (a b : Frame) : Frame :=
  ⟨a.bits ++ b.bits,a.cells+b.cells,a.work+b.work+2*a.bits.length+1⟩

def pack : (n : ℕ) → (Fin n → Frame) → Frame
  | 0, _ => ⟨[],0,0⟩
  | n+1, f => join (f 0) (pack n fun i => f i.succ)

/-- Writing a header traverses the run of ones twice, once to construct
it and once to prepend it to the rest of the packet. -/
def header (n : ℕ) (a : Frame) : Frame :=
  ⟨List.replicate n true ++ false :: a.bits,a.cells,a.work+2*n+1⟩

def encode (n b : ℕ) (M : Fin n → Fin n → ℕ) :=
  header n (header b (pack n fun i => pack n fun j => word b (M i j)))

def Shape (a : Frame) (l c w : ℕ) :=
  a.bits.length = l ∧ a.cells = c ∧ a.work = w

theorem word_shape (b x : ℕ) : Shape (word b x) b 1 (b+1) := by
  induction b generalizing x with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ b ih =>
    obtain ⟨hl,hc,hw⟩ := ih (x/2)
    simp [Shape,word,hl,hc,hw]

theorem pack_shape {n l c w : ℕ} {f : Fin n → Frame} (h : ∀ i, Shape (f i) l c w) :
    Shape (pack n f) (n*l) (n*c) (n*(w+2*l+1)) := by
  induction n with
  | zero => simp [pack,Shape]
  | succ n ih =>
    obtain ⟨ha,hb,hd⟩ := h 0
    obtain ⟨hl,hc,hw⟩ := ih (f:=fun i => f i.succ) fun i => h i.succ
    simp only [Shape,pack,join,List.length_append,ha,hb,hd,hl,hc,hw,Nat.succ_mul]
    omega

theorem encode_shape (n b : ℕ) (M : Fin n → Fin n → ℕ) :
    Shape (encode n b M) (packet n b) (n*n) (5*(n*n)*b+2*(n*n)+3*n+2*b+2) := by
  obtain ⟨hl,hc,hw⟩ := pack_shape (n:=n) fun i =>
    pack_shape (n:=n) fun j => word_shape b (M i j)
  unfold Shape encode
  simp only [header,List.length_append,List.length_replicate,List.length_cons,hl,hc,hw,packet]
  constructor
  · ring
  constructor <;> ring

theorem work_le {n b : ℕ} (M : Fin n → Fin n → ℕ) (hb : 0 < b) :
    (encode n b M).work ≤ 7 * packet n b := by
  rw [(encode_shape n b M).2.2]
  unfold packet
  have h : n*n ≤ n*n*b := Nat.le_mul_of_pos_right _ hb
  rw [mul_assoc 5]
  omega

def readHeader : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false :: bs => (0,bs)
  | true :: bs =>
    let (n,t) := readHeader bs
    (n+1,t)

theorem read_header (n : ℕ) (a : Frame) :
    readHeader (header n a).bits = (n,a.bits) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold header at *
    simp only [List.replicate_succ,List.cons_append,readHeader,ih]

def readWord : List Bool → ℕ
  | [] => 0
  | digit :: bs => (if digit then 1 else 0) + 2 * readWord bs

theorem read_word {x b : ℕ} (h : x < 2^b) : readWord (word b x).bits = x := by
  induction b generalizing x with
  | zero => rw [pow_zero] at h; have : x = 0 := by omega
            subst x; rfl
  | succ b ih =>
    rw [pow_succ] at h
    have hd : x/2 < 2^b := by omega
    simp only [word,readWord,ih hd,decide_eq_true_eq]
    split <;> omega

def segment (l i : ℕ) (bs : List Bool) := (bs.drop (i*l)).take l

theorem segment_pack {n l : ℕ} {f : Fin n → Frame} (h : ∀ i, (f i).bits.length = l)
    (i : Fin n) : segment l i.val (pack n f).bits = (f i).bits := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,segment,zero_mul,List.drop_zero,pack,join]
      exact List.take_left' (h 0)
    simp only [Fin.val_succ,segment,Nat.succ_mul,pack,join]
    rw [add_comm (j.val*l),← List.drop_drop,List.drop_left' (h 0)]
    exact ih (f:=fun k => f k.succ) (fun k => h k.succ) j

def decode (bs : List Bool) (i j : ℕ) :=
  let (n,rest) := readHeader bs
  let (b,data) := readHeader rest
  readWord (segment b j (segment (n*b) i data))

theorem roundtrip {n b : ℕ} {M : Fin n → Fin n → ℕ}
    (h : ∀ i j, (M i j).size ≤ b) (i j : Fin n) :
    decode (encode n b M).bits i.val j.val = M i j := by
  simp only [decode,encode,read_header]
  have hr (u : Fin n) :
      (pack n fun v => word b (M u v)).bits.length = n*b :=
    (pack_shape (n:=n) fun v => word_shape b (M u v)).1
  rw [segment_pack hr,segment_pack (fun v => (word_shape b (M i v)).1)]
  exact read_word (Nat.size_le.mp (h i j))

end CompoundTrace.RandomTape.Encoding
