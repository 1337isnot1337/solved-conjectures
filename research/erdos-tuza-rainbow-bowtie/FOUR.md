# Every vertex needs at least five rainbow palettes

This is a partial result for <https://github.com/1337isnot1337/solved-conjectures/issues/1809>, the six-edge bowtie in [Erdős 811](https://www.erdosproblems.com/811). Let each vertex of a complete graph have exactly $`d>0`$ neighbors in each of six colors. A palette at $`v`$ is the set of three distinct colors of a rainbow triangle through $`v`$. Complementary palettes at one vertex give a rainbow bowtie, since the two triangles cannot share an edge. We assume throughout that there is no such bowtie anywhere.

**Theorem.** At every vertex there are at least five palettes. In particular the four triples in the first row of the [local restriction](https://github.com/1337isnot1337/solved-conjectures/blob/2805ccc83747ecac9cd91e952e228d01b5c01e7b/research/erdos-tuza-rainbow-bowtie/README.md) cannot be the entire list.

## A forest of absent pairs

Fix $`v`$ and denote its neighbors in color $`a`$ by $`V_a`$. For distinct colors $`a,b`$ let $`W_{ab}`$ count rainbow triangles through $`v`$ using both colors. Of these, $`Z_{ab}`$ have both colors incident to $`v`$, and $`Y_{ab}`$ have $`a`$ incident to $`v`$ and $`b`$ on the opposite edge. Write $`e_b(U)`$ for the number of edges of color $`b`$ within $`U`$.

Counting all edges of color $`b`$ at vertices in $`V_a`$ gives $`d^2`$. These consist of internal edges counted twice, edges of color $`b`$ to $`V_b`$, and $`Y_{ab}`$ further edges. Add the corresponding equality with $`a,b`$ reversed. Exactly $`d^2-Z_{ab}`$ edges between the two cells have color $`a`$ or $`b`$. Hence

```math
2e_b(V_a)+2e_a(V_b)=d^2+2Z_{ab}-W_{ab}.
```

Summing over any simple cycle of $`r`$ colors, the left side is at most $`rd(d-1)`$ by the total number of edges in the cells. So the sum of $`W_{ab}`$ around the cycle is at least $`rd`$. In particular the pairs with $`W_{ab}\lt d`$ form a forest.

## The four even triples

We first rule out a vertex $`v`$ all of whose palettes are of the form

```math
\{a_i,b_j,c_{i+j}\},\qquad i,j\in\{0,1\},
```

with subscripts added modulo two. Write $`A_i=V_{a_i}`$ and $`A=A_0\cup A_1`$, and similarly for $`B,C`$. Each edge between $`A_0`$ and $`A_1`$ has one of the two $`a`$ colors. An edge from $`A_i`$ to $`B_j`$ has color $`c_{i+j}`$, called its default, or else the label $`a_i`$ or $`b_j`$ of one endpoint. Call the latter two cases defects, directed out of the endpoint whose label they use. Use the same convention for every pair of different groups.

For $`x\in A`$ let $`T_x`$ count outgoing defects and $`L_x`$ count all incident defects. Define $`M_x=L_x+T_x`$ and use the analogous definitions on $`B,C`$. The $`2d`$ vertices in $`A`$ have $`4d^2`$ incidences of $`a`$ colors. They spend $`2d`$ at $`v`$, another $`2d^2`$ on the edges between $`A_0,A_1`$, and at least $`d^2`$ inside these cells by the identity above for the absent pair $`a_0,a_1`$. The remaining incidences are exactly the outgoing defects. Thus each group sends at most $`d^2-2d`$ defects. In particular

```math
\sum_{x\in A} M_x\le 4(d^2-2d)
```

since outgoing defects count twice and the other two groups supply all incoming defects. Averaging, take $`x\in A_0,y\in A_1`$ with $`M_x+M_y<4d`$. By exchanging the $`a`$ labels and simultaneously exchanging the $`b`$ labels if necessary, suppose $`xy`$ has color $`a_0`$.

We need two consequences of this choice.

1. **There is a common default neighbor of $`x,y`$ in each of $`B,C`$.** Let $`\ell_B(x)`$ count defects from $`x`$ to $`B`$ in either direction. Incoming defects from $`B_j`$ use color $`b_j`$. They displace at least as many default edges from $`x`$ to $`C_j`$, since these $`d`$ default positions alone could fill the $`b_j`$ degree. So $`\ell_B(x)\le T_x+\ell_C(x)`$, hence $`2\ell_B(x)\le M_x`$. The same bound holds at $`y`$, using $`C_{1+j}`$ in place of $`C_j`$. Thus $`\ell_B(x)+\ell_B(y)<2d=|B|`$. Interchange $`B,C`$ for the other assertion.
2. **We have $`L_x<2d`$.** Otherwise $`L_y<2d`$, so the defaults at $`y`$ give both even palettes containing $`a_1`$ through $`v`$. Indeed the $`4d`$ positions split into two blocks of $`2d`$ according to the palette they would give. If $`yz`$ is a default to $`z\in B_j`$ and $`xz`$ an incoming defect at $`x`$, the triangle $`xyz`$ uses $`a_0,b_j,c_{1+j}`$. Its complement $`a_1,b_{1+j},c_j`$ occurs at $`y`$, a contradiction. The same argument works for $`z\in C`$. Hence all $`4d-L_y`$ defaults at $`y`$ meet defaults at $`x`$ or outgoing defects at $`x`$. This gives $`L_x\le L_y+T_x`$, so $`2L_x\le M_x+M_y<4d`$, as claimed.

By the first assertion, $`x`$ has the palettes $`\{a_0,c_0,c_1\}`$ and $`\{a_0,b_0,b_1\}`$. Because $`xv`$ uses $`a_0`$, there must be some $`u\in A_1`$ for which $`xu`$ has color $`a_1`$. No default neighbor of $`x`$ can be a default neighbor of $`u`$. It would give a palette complementary to one of the preceding two at $`x`$. Nor can a default neighbor of $`x`$ send an incoming defect to $`u`$, by the argument of the second assertion with $`x`$ in place of $`y`$. Indeed $`L_x<2d`$ gives both even palettes containing $`a_0`$ at $`x`$. Thus $`u`$ must send its own color $`a_1`$ to all $`4d-L_x>2d`$ default neighbors of $`x`$. Its degree in that color is only $`d`$, a contradiction.

To finish, a vertex with at most four palettes must realize the size-four row of the local restriction cited above. In the notation of that row set $`(a_0,a_1)=(0,5)`$, $`(b_0,b_1)=(1,4)`$ and $`(c_0,c_1)=(2,3)`$. This gives precisely the four even triples just excluded.

## Scope and review

This argument eliminates one possibility for the **entire** list of palettes. A vertex whose heavy palettes are the four even triples may still have additional lighter ones. The question whether all sufficiently large balanced six-colorings have a rainbow bowtie remains open.

The balance convention and question come from [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7), also discussed in the [six-edge classification](https://github.com/6l5uar/erdos-811/blob/ded387a96ee321762f722434760ebe228e4675a5/paper/erdos811.tex#L940-L945). The earlier local restriction uses a finite check. The additional argument here is by hand.

Two independent internal AI readers on 27 December 2026 checked the mathematical argument through the degree contradiction, assuming the earlier local restriction. The reviewed text has SHA-256 `62657bdc7cb7d2a1bcfc1a552a19ad20d0076376ebc5e30d68a28799b406d8de`. Both checked the cell counts, parity-preserving relabeling, displacement of defaults, complementary palettes and final degree obstruction. Neither found a gap. The explicit translation of the earlier row above and this record were added after review. No external refereeing or Lean verification.

Cinna Davis and OpenAI Codex, 27 December 2026.
