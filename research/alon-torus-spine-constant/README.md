# Alon's question on cycle-killing vertex sets in the torus

**Question.** Let $`C_m^{\square d}`$ be the discrete torus on $`\mathbb Z_m^d`$, with an edge between points that differ by $`\pm1`$ in one coordinate, and let $`S_1(m,d)`$ be the least number of vertices that meet every cycle winding around the torus. Noga Alon asked in *Economical elimination of cycles in the torus* whether $`S_1(m,d)`$ is at most an absolute constant times $`m^{d-1}`$. The vertex problem goes back to Bollobás, Kindler, Leader and O'Donnell.

**Known before.** $`m^{d-1}\le S_1(m,d)\le c\,(\log d)\,m^{d-1}`$ for $`d\ge2`$. The upper bound is due to Alon (2009). The lower bound stated there is about $`\frac32m^{d-1}`$.

**Result.** No such constant exists. For all $`m\ge3`$ and $`d\ge1`$,

```math
S_1(m,d)\ \ge\ \frac{\log(2d+1)}{4+(10d+2)\frac{\log(2d+1)}m}\ m^{d-1},
```

so $`S_1(m,d)\ge\frac15\log(2d+1)\,m^{d-1}`$ once $`m\ge(10d+2)\log(2d+1)`$. Slicing extends this to $`S_1(m,d)\ge c'\log(\min(m,d))\,m^{d-1}`$ for all $`m\ge3`$ and $`d\ge2`$. With Alon's upper bound, the order is exactly $`(\log d)\,m^{d-1}`$ whenever $`m\ge d^\varepsilon`$, for each fixed $`\varepsilon>0`$.

**Scope.** The best constant is not determined. For $`m`$ below every fixed power of $`d`$ the order is not determined either.

**Idea.** Without the spine, the torus lifts to a set $`D\subset\mathbb Z^d`$ that is disjoint from its translates by $`m\mathbb Z^d`$. If $`D`$ had few neighbours, Plünnecke's inequality would give a subset $`X`$ that stays small after adding $`m`$ steps $`\pm e_i`$. But $`m`$ equal steps move $`X`$ to $`2d`$ further disjoint translates. So $`D`$ has at least $`\frac{\log(2d+1)}m|D|`$ neighbours. A vertex of the spine can be a neighbour of many lifted pieces at once. Averaging $`D`$ with a product of geometric distributions and taking level sets above $`\frac12`$ leaves at most two pieces near each point.

- [Proof](PROOF.md)
- [Sources and prior work](SOURCES.md)
- [Numerical test](test.py) of the inequalities on small examples

**Status.** Written proof with two independent internal reviews. Not formalized in Lean. Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3429
