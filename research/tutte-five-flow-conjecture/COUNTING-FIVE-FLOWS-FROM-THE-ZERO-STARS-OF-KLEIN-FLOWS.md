# Counting five-flows from the zero stars of Klein flows

Let $G$ be a finite connected loopless cubic multigraph on $n$ vertices. Let $F_H(q)$ count nowhere-zero flows on $H$ in an abelian group of order $q$, with a reference direction on each edge. For a flow $b$ on $G$ in the Klein four-group, allow zero edge values. Write $Z(b)$ for the vertices with all three incident currents zero, and $t(b)$ for the number with all three nonzero. At each other vertex the two occupied edges have the same nonzero color. The handshaking lemma on the occupied subgraph makes $t(b)$ even.

The existing Klein-flow expansion gives the following signed sum for the original graph. The handshaking lemma and even graph order let us put its sign on the zero stars. The alternative Fourier proof below isolates the all-zero coefficient, which gives the vertex contractions in (6). [Earlier simplex proof, branching polynomial and leading-residue tests](FOURIER-LOOPS.md).

```math
             2^n F_G(5)=
             \sum_b (-3)^{|Z(b)|}5^{t(b)/2}.
\tag{1}
```

In particular one can recover the exact count from a bounded range of branching in the occupied subgraphs. If $k$ is the least positive integer with $5^k>3^{n/2-1}$, it suffices to include $t(b)\le 2(k-1)$. At fixed precision $5^j$, the components containing a branch vertex have at most $2(j-1)$ branch vertices in total after suppressing degree-two paths. Any number of disjoint circuit components may still occur. This is a bound on the supports that enter the arithmetic test. The number of possible embeddings of those supports in $G$ can grow with $n$.

## The local Fourier calculation

Write $K=\mathbb F_5^\times$ and put $T(a,b,c)=1$ if the three outward currents sum to zero, and $T(a,b,c)=0$ otherwise. There are twelve allowed triples, obtained by scaling $(1,1,3)$ and choosing the position of the exceptional entry. Choose a multiplicative character $\chi$ with $\chi(3)=i$. Expand $T$ in the inverse character basis. Its coefficient at $(j,k,l)$ is zero unless $j+k+l=0$ modulo four. In the latter case it equals $3/16$ times

```math
                   \frac{i^j+i^k+i^l}{3}.
\tag{2}
```

The opposite outward currents on an edge identify opposite indices, and supply the edge factor $4(-1)^j$. Extracting the constant factor $4^{3n/2}(3/16)^n$ leaves a factor $(3/2)^n$ and one sign for each odd edge.

Let $O$ consist of the odd-index edges and $D$ of the index-two edges. Each component of $O$ is a circuit. Away from $O$, the occupied vertices have two $D$ edges. Mark a vertex of $O$ if its third edge lies in $D$. At an unmarked vertex the two odd indices at its ends are opposite and the coefficient in (2) is $1/3$. At a marked vertex the two odd indices agree and the coefficient is $(-1+2i)/3$ or its conjugate. Following a circuit of $O$, the choice of odd index reverses at exactly its marks once the edge identifications are included. Thus the circuit must have an even number of marks. There are two initial choices. Conjugate factors alternate at its marks and contribute $5$ for every pair of marks after extracting one factor $1/3$ at each occupied site.

At a site on $D$ only, the factor in (2) is $-1/3$. There are $|O|$ sites on $O$, counting a two-edge circuit with its two vertices. The odd-edge signs and the signs from $D$-only sites therefore contribute one minus sign per occupied site. If $J=O\cup D$ occupies $v$ sites and has $t$ trivalent sites, each choice of the sets $O,D$ contributes

```math
               (3/2)^n (-1/3)^v 5^{t/2}\,2^{c(O)},
\tag{3}
```

where $c(O)$ counts the circuits of $O$.

Group (3) by $J$. Designate one nonzero Klein color for $D$. On each circuit of $O$, alternate the other two colors at marks and keep the color unchanged at unmarked degree-two sites. This gives all Klein flows of support $J$, each once. An isolated circuit component of $J$ can either be wholly in $D$, or wholly in $O$ with two choices of color. Since $n$ is even, multiplying (3) by $2^n$ gives precisely (1).

## Every contraction of vertices in the same sum

Introduce a separate variable for each zero star and write

```math
     B_G(\boldsymbol x)=
        \sum_b 5^{t(b)/2}\prod_{v\in Z(b)}x_v .
\tag{4}
```

In the character expansion, changing one variable from $-3$ to $x_v$ multiplies only the all-zero index at that vertex by $x_v/(-3)$. Its original Fourier coefficient was $3/16$. On the physical current variables the new gate is consequently $T-(x_v+3)/16$. Contracting all edges now gives

```math
  B_G(\boldsymbol x)=2^n
     \sum_{a\in K^{E(G)}}\prod_{v\in V(G)}
     \left(\mathbf{1}_{\mathop{\mathrm{div}}a(v)=0}
                       -\frac{x_v+3}{16}\right).
\tag{5}
```

Take a mixed derivative in the vertices of $U$ and set all variables to $-3$. For nonempty $U$, write $G/U$ for the graph that identifies **all** its vertices in $U$ to one vertex, retaining all edges and loops. Conservation away from $U$ automatically gives conservation at the merged vertex. For empty $U$ take $G/U=G$. Hence

```math
 16^{|U|}\!\sum_{b:\,U\subseteq Z(b)}
        (-3)^{|Z(b)|-|U|}5^{t(b)/2}
      =(-1)^{|U|}2^n F_{G/U}(5).
\tag{6}
```

In particular every signed derivative has its prescribed sign. The single-vertex derivative equals $-2^n F_G(5)/16$ at **each** vertex. If $G$ admits no five-flow but has a flow whose sole zero is an edge $uv$, the univariate polynomial $B_G(x,\ldots,x)$ has a root of multiplicity exactly two at $-3$. In fact (5) sets its value and all its first derivatives to zero. Its second derivative there is a positive multiple of the sum of $`F_{G/\{s,t\}}(5)`$ over distinct pairs. For the pair $u,v$, putting any nonzero value on the private zero gives an admissible flow on the identification, so the sum is positive.

## Recovering the count from low branching

The nonzero Klein flows have orbits of order three under cyclic permutation of the nonzero colors. The zero-flow term in (1) is divisible by three as well. Global nonzero scalar multiplication gives free orbits of order four on nowhere-zero five-flows. Thus $F_G(5)/12$ is an integer.

The space of $\mathbb F_5$ circulations has dimension $n/2+1$. On a graph with a bridge the sought count vanishes. Otherwise expose a first edge, with four nonzero choices. Its value is nonconstant on the circulation space, so every resulting affine space has dimension $n/2$. While an edge coordinate still varies, connectedness gives a vertex incident both with a fixed coordinate and a varying coordinate. If a fixed value is zero the branch contributes no full flow. Otherwise conservation forbids two distinct values for that varying coordinate, namely zero and the value that would make the other edge zero. Each of its at most three choices reduces the affine dimension by one. This proves

```math
              0\le F_G(5)/12\le 3^{n/2-1}.
\tag{7}
```

For the precision $5^k$ above, discard all terms of (1) with $t(b)\ge 2k$. Divide the resulting residue by $12\cdot 2^n$ modulo $5^k$. Its least nonnegative representative equals the original integer $F_G(5)/12$ by (7). The retained trivalent count is at most $(n-2)\log(3)/\log(5)$. Suppressing the degree-two sites leaves cubic multigraphs on this many trivalent sites, together with free circuit components. For example, modulo five only unions of vertex-disjoint circuits and the empty support enter. Each such union $J$ contributes $3^{c(J)}(-3)^{n-|V(J)|}$ to (1).

For a bridgeless cubic graph with no three-edge-coloring, the circuit term alone always vanishes modulo five. Indeed the flow polynomial has integer coefficients, and Agol and Krushkal proved that its value at zero is divisible by five on every such graph. [Agol and Krushkal, Theorem 1.2](https://escholarship.org/content/qt0c4490dh/qt0c4490dh_noSplash_76077c81df7d6c3a7aa68d2668898a3f.pdf)

At the next precision let $W_0$ be the full integer sum of the circuit terms just described. Let $W_2$ sum over one theta subdivision and any disjoint circuits, with weight $6\cdot 3^c(-3)^{n-v}$ when there are $c$ additional circuits and $v$ occupied sites. A component with two trivalent sites suppresses either to three parallel edges or to two looped vertices joined by a bridge. Only the first has a nowhere-zero Klein flow, with six choices. Thus every snark satisfies

```math
          2^n F_G(5)/5\equiv W_0/5+W_2\pmod 5.
```

A nonzero residue proves the existence of a five-flow on the original snark using only its circuits and theta subdivisions. The Petersen graph has 240 nowhere-zero five-flows, as in the earlier computation of its branching polynomial, and passes this second test. A counterexample would have to cancel the contributions at both precisions and at every later one through (7).

## A connected-support test at any single vertex

Assume $n\ge4$. For $U$ empty or a singleton, take the occupied supports $J$ whose occupied sites are precisely $V(G)\setminus U$, with $J$ connected on those sites. Let $C_U$ be the following integer, where $t(J)$ counts its degree-three vertices.

```math
          C_U=\sum_J (-1)^{t(J)/2}\frac{F_J(4)}{3}.
\tag{8}
```

Both the full vertex set and any one puncture provide a test for the original graph.

```math
      2^n F_G(5)/3\equiv C_{\varnothing}
                \equiv -C_{\{v\}}\pmod{3}
          \qquad(v\in V(G)).
\tag{9}
```

Indeed each occupied component has at least one edge and its nonzero color rotations make its count divisible by three. Divide (6) by three before reducing modulo three. An additional zero star kills a term with a nonempty support, and two or more occupied components do likewise. The empty support vanishes at this precision since $n-|U|\ge3$. Finally $5\equiv -1$ and $16\equiv1$ modulo three. Thus a nonzero value in (8), computed using only connected supports on any chosen puncture, proves that the prescribed original graph admits a nowhere-zero five-flow. A vanishing residue leaves the higher-precision test. A uniform argument excluding simultaneous cancellation for minimum counterexamples remains open.

The [exact verifier](verify_klein_zero_star_transform.py) compares the weighted Klein sums with an independent edge-subset inclusion–exclusion for the original graph and its contractions. It also checks the finite precision recovery and the connected-support residues.
