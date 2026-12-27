# Alon's question on cycle-killing vertex sets in the torus

**Question.** Let $`C_m^{\square d}`$ be the discrete torus on $`\mathbb Z_m^d`$, with an edge between points that differ by $`\pm1`$ in one coordinate, and let $`S_1(m,d)`$ be the least number of vertices that meet every cycle winding around the torus. Noga Alon asked in *Economical elimination of cycles in the torus* whether $`S_1(m,d)`$ is at most an absolute constant times $`m^{d-1}`$. The vertex problem goes back to Bollobás, Kindler, Leader and O'Donnell.

**Known before.** $`m^{d-1}\le S_1(m,d)\le c\,(\log d)\,m^{d-1}`$. The upper bound is due to Alon (2009). The lower bound stated there is about $`\frac32m^{d-1}`$.

**Result.** No such constant exists. For every $`d\ge2`$,

```math
\liminf_{m\to\infty}\frac{S_1(m,d)}{m^{d-1}}\ \ge\ \tfrac12\log(2d+1).
```

With Alon's upper bound, the order of $`S_1(m,d)`$ is exactly $`(\log d)\,m^{d-1}`$ for each $`d\ge2`$ and all $`m\ge m_0(d)`$.

**Scope.** The proof gives no explicit $`m_0(d)`$. It does not determine $`S_1(m,d)`$ when $`m`$ is small compared with $`d`$, and it does not determine the best constant.

**Idea.** Without the spine, the torus lifts to a set $`D\subset\mathbb Z^d`$ that is disjoint from its translates by $`m\mathbb Z^d`$. If $`D`$ had few neighbours, Plünnecke's inequality would give a subset $`X`$ that stays small after adding $`m`$ steps $`\pm e_i`$. But $`m`$ equal steps move $`X`$ to $`2d`$ disjoint translates. So $`D`$ has at least $`\frac{\log(2d+1)}m|D|`$ neighbours. A vertex of the spine can be a neighbour of many lifted pieces at once. A limit argument for sets of finite perimeter shows that this saves nothing as $`m\to\infty`$.

- [Proof](PROOF.md)
- [Sources and prior work](SOURCES.md)

**Status.** Written proof, author-checked. Independent review is pending. Not formalized in Lean. Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3429
