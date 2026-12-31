import WildSectorSearch

/-! # Origin triples specified by a pair of orthogonal orthomorphisms -/

namespace WildExchange.Sectors.Rows
open Cyclic Pairs

structure Compatible (b c : Row) : Prop where
  first : Function.Injective b
  next : Function.Injective c
  diff : Function.Injective (fun i => b i-i)
  last : Function.Injective (fun i => c i-i)
  cross : Function.Injective (fun i => c i-b i)

def point (b c : Row) (t : Block) : Vector3 := (t,b t,c t)
def origins (b c : Row) := Set.range (point b c)

end WildExchange.Sectors.Rows
