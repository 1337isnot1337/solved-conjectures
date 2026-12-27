import WildPair

/-!
Executable replay of the function in WildPair.excludesSix.
The table bytes come from exchanges.cpp --tables. This executable does not
assert a theorem about the bytes.
-/

open WildPair

def word (data : ByteArray) (i : Nat) : Nat :=
  (data.get! i).toNat + 256 * (data.get! (i+1)).toNat

def table (data : ByteArray) (base n : Nat) : Table where
  a u := (data.get! (base + u)).toNat.testBit 0
  b u := (data.get! (base + u)).toNat.testBit 1
  mask u v :=
    let hi := max u v
    let lo := min u v
    if hi == lo then 0 else word data (base + n + hi*(hi-1) + 2*lo)

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected one binary table file"
  let data ← IO.FS.readBinFile file
  let mut pos := 0
  for n in [2098, 3113, 3429, 2826, 4460, 2462, 3854, 2751, 1850, 820, 4452] do
    let stop := pos + 2 + n + n*(n-1)
    unless stop ≤ data.size && word data pos == n do
      throw <| IO.userError s!"missing table for {n} stars"
    let p := table data (pos+2) n
    if search p n then throw <| IO.userError s!"unexpected six among {n} stars"
    IO.println s!"{n} stars, no compatible six"
    pos := stop
  unless pos == data.size do throw <| IO.userError "trailing table data"
