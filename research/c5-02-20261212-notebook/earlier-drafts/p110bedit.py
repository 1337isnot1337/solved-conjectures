from pathlib import Path
p="results/shifted-lonely-runner-counterexamples/"
def edit(name,a,b):
 path=Path(name)
 s=path.read_text()
 assert s.count(a)==1,(name,a,s.count(a))
 path.write_text(s.replace(a,b))
edit(p+"README.md","[Five speeds](FIVE.md) ·","[Five speeds](FIVE.md) · [Six-speed shifts](SIX-PHASES.md) ·")
edit(p+"README.md","**New cases.**","""**Optimal shifts at $(2,3,4,5,6,8)$.** Blanco, Criado and Santos proved that the minimum for this tuple is $2/15$. The [contact proof](SIX-PHASES.md) gives all shifts attaining it, parametrized by a segment times a triangle up to the natural symmetries. Their example takes $a=20$, $b=175$ and $c=-20$ after translating the time origin. [Scope and source check](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655647509) · [Exact cross-check](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655950790).

**New cases.**""")
edit(p+"README.md","earlier work of Blanco, Criado and Santos, and found","earlier work of Blanco, Criado and Santos, classified the shifts at their six-speed example, and found")
edit("README.md","beat $1/6$. Lean verifies","beat $1/6$. We also classify the [optimal shifts at $(2,3,4,5,6,8)$]("+p+"SIX-PHASES.md). Lean verifies")
edit("CONTENTS.md","The [two new configurations]","The [six-speed shift theorem]("+p+"SIX-PHASES.md) describes every optimal shift at $(2,3,4,5,6,8)$. The [two new configurations]")
edit("HISTORY.md","[Two exact configurations]","The [six-speed contact argument]("+p+"SIX-PHASES.md) gives every optimal shift for their example of value $2/15$. [Two exact configurations]")
edit("docs/lean-status.md","uses an integer verifier, both without Lean. The [81-","uses an integer verifier, both without Lean. The [six-speed shift argument](../"+p+"SIX-PHASES.md) is written only. The [81-")
edit("docs/verification.md","Check the examples of the general theorem with Python. Reproduce the five-speed","The [six-speed shift proof](../"+p+"SIX-PHASES.md) uses only the known value for the individual tuple, two contact cycles and interval arithmetic. Check the examples of the general theorem with Python. Reproduce the five-speed")
edit("site/search-aliases.json",'"Blanco Criado Santos five speeds 15/94"','"Blanco Criado Santos five speeds 15/94",\n    "six speeds 2/15 optimal shifts"')
