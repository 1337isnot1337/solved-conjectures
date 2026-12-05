# The entire five-flow section with light matching edges

Let $`G`$ be a connected simple cubic graph, $`F`$ a spanning 2-factor and $`M=E(G)\setminus F`$. Fix a set $`U\subseteq M`$ of $`k`$ edges. Prescribe any residue modulo five on each of them, allowing zero. Require magnitude one on $`M\setminus U`$ and allow every nonzero residue on every edge of $`F`$. The following cut test is necessary and sufficient for an ordinary conserved flow with these restrictions. A prescription nonzero on $`U`$ gives a nowhere-zero five-flow whenever it passes.

For $`k\ge1`$, every failed choice of the integer lifts below, after their parity and total-balance tests, has a witness on a **physical bond of width at most $`7k-2`$ separating two endpoints of $`U`$**. In a smallest five-flow counterexample, one finite contraction minor with extra labels therefore decides all the $`5^k`$ boundary prescriptions and all factor parities at these same marked edges. Its size depends only on $`k`$. This test allows the magnitudes on the factor to change at every vertex. [The complementary test with prescribed factor magnitudes](A-FOUR-REGULAR-CORE-FOR-ORDINARY-FIVE-FLOW-SIGNS.md).

## Lifting to unit capacities

Give each circuit of $`F`$ a cyclic orientation. Use representatives $`y_e\in\{1,2,3,4\}`$ on its edges and let $`\partial`$ mean outgoing minus incoming. At a marked endpoint $`v`$, let $`j_v\in\{0,\pm1,\pm2\}`$ be the outward prescribed matching current. Write $`r_v`$ for the integer difference of the outgoing and incoming factor currents there. Its allowed values are
```math
 r_v\in
 \begin{cases}
 \{-j_v\},& |j_v|\le1,
 \\ \{-j_v,\ 3\,\mathrm{sgn}(j_v)\},& |j_v|=2 .
 \end{cases}                                                           \tag{LM1}
```
These are all the integers in $`[-3,3]`$ congruent to $`-j_v`$ modulo five. Call the second choice at a magnitude-two endpoint a carry. At every vertex outside the marked endpoints put $`r_v=0`$ as *terminal demand*: the actual factor difference there equals the negative light matching current, with no carry. Require $`\sum_v r_v=0`$. The unknown light matching currents cancel in pairs in this sum.

Choose centers $`c_e\in\{2,3\}`$ on the factor edges. The center changes between the two edges at a vertex exactly when that vertex is unmarked or its marked demand $`r_v`$ is odd. This determines the centers on a circuit up to exchanging two and three. The number of requested changes on each circuit must be even. If it is even on every circuit, choose one reference center pattern; all the others are given by independent circuit signs. This prescription follows because $`1,3`$ have center two, $`2,4`$ have center three, and each admissible factor current is its corresponding center plus or minus one.

On $`H=G-U`$ seek a signed unit current on each edge with divergence $`b=r-\partial c`$, extending $`c`$ by zero on the light matching edges. On the factor it is $`y-c`$, and on a light edge it is its physical matching current. At a marked site the required equality gives exactly (LM1). At any other site it gives literal integer conservation. Conversely adding the centers restores the physical currents and the chosen marked residues. This correspondence is bijective for the fixed $`r,c`$. An initial choice of edge orientations is only a reference for signed values.

Each $`b(v)`$ has the parity of $`\deg_H(v)`$, by the required center changes. A unit solution exists exactly when real signed currents with magnitudes at most one and this divergence exist. For example, replacing each signed unknown by $`2x-1`$ gives the incidence matrix of an ordinary directed network with capacities $`0\le x\le1`$. The resulting demands are integral by that parity. Integral network flow gives an integral solution, so every original unknown is in $`\{-1,1\}`$.

Subtract the fractional reference current $`5/2-c_e`$ on each factor edge and zero on the light matching edges. Its divergence is $`-\partial c`$, since the constant $`5/2`$ circulates on each factor circuit. The remaining demand is just $`r`$. The two available directed capacities at a light edge are both one. Along a factor edge they are $`1+(2c_e-5)/2`$ forward and $`1-(2c_e-5)/2`$ backward. These strictly positive half-integers lie between one half and three halves. The prescribed edges in $`U`$ have zero residual capacity.

## Which physical cuts can matter

For each shore $`S`$, orient its boundary out of $`S`$. For a factor circuit $`C`$ put
```math
 I_C(S)=\sum_{e\in C\cap\delta S}\epsilon_S(e)(2c^0_e-5),
 \qquad \epsilon_S(e)=
 \begin{cases}1&\text{if the circuit orientation leaves } S,
              \\ -1&\text{if it enters } S .
 \end{cases}
```
Here $`c^0`$ is the reference pattern for the chosen $`r`$. With phase $`t_C\in\{1,-1\}`$ on each circuit, the pair of directed capacity inequalities for $`S`$ is exactly
```math
 \left|r(S)-\frac12\sum_C t_C I_C(S)\right|
                           \le |\delta_H(S)|.                            \tag{LM2}
```
Integral transshipment after the center shift proves that this test on all shores suffices. For a fixed $`r`$, *every* phase choice works if and only if $`|r(S)|+\tfrac12\sum_C |I_C(S)|\le|\delta_H(S)|`$ on every shore. Each phase may use different underlying light signs.

To reduce a failure to a bond, select a violating outgoing cut and one of its connected violating components in $`G`$. Its complementary components have opposite excesses summing to the same positive violation, using incoming capacities on those complementary shores. At least one violates, and its complement is connected. This produces a bond in $`G`$ even when $`H`$ is disconnected. Since the total demand is zero and every capacity is nonnegative, this bond separates demand sites.

Write $`f,\ell,t`$ for the numbers of crossing factor, light matching and marked matching edges. The outgoing residual capacity is at least $`f/2+\ell`$. The number $`f`$ is even because $`F`$ is a union of circuits. For a violating bond, choosing the outgoing side with positive demand, integrality gives
```math
       f+2\ell\le2r(S)-2\le\sum_v |r_v|-2,\qquad
       f+\ell+t\le 7k-2.                                               \tag{LM3}
```
Here each of at most $`2k`$ marked endpoints contributes at most three in absolute value. In fact one can subtract from the latter bound the number of odd circuits of $`F`$: each needs at least one even-demand marked vertex, since the other sites all request a center change. Such a vertex contributes at most two.

If all carries are zero, the demand is supplied by the oriented marked edges themselves. Write $`m_e`$ for the marked magnitudes. Internal marked pairs cancel. Thus (LM3) bounds the physical width by $`\sum_{e\in U\cap\delta S}(1+2m_e)-2\le5t-2\le5k-2`$. In particular the width is controlled by the marked edges crossing the witness. At $`k=0`$ all phases are feasible precisely when every factor circuit is even. On an even factor choose its alternating centers; the residual demand is then identically zero, giving a flow by the integral argument above.

Suppose the marked magnitudes $`m_e\in\{0,1,2\}`$ are fixed and no carries are used. The circuit parity test and reference centers depend only on these magnitudes. Once parity holds, every simultaneous choice of marked directions and circuit phases extends if and only if every shore satisfies
```math
       \sum_{e\in U\cap\delta S}m_e+\frac12\sum_C |I_C(S)|
                            \le |\delta_H(S)|.                           \tag{LM4}
```
Indeed, internal marked pairs cancel. At this shore the crossing marked edges can independently maximize $`r(S)`$, and the circuit phases can independently attain the opposite extreme for the signed sum in (LM2). This proves necessity. The triangle inequality proves sufficiency for every direction and phase, allowing the interior flow to depend on the choice. By (LM3), testing (LM4) on physical terminal-separating bonds of width at most $`5k-2`$ suffices when $`k\ge1`$.

## A bounded minor for every prescription and phase

Suppose $`G`$ is an order-minimum bridgeless cubic graph without a five-flow. Put $`T=V(U)`$, $`w=7k-2`$. The rooted-bond theorem supplies a list of at most $`N=(2k-1)B_w`$ bonds and a contraction minor of order at most $`1+wN`$ retaining *every* bond of width at most $`w`$ separating two sites of $`T`$, with its crossing edges and terminal shores. Enlarge the retained edge set by the physical edges of $`U`$ before contracting connected components if their identities are also needed. This costs at most $`k`$ more bags. The width bound and that theorem refer to the original graph. [Listing and retaining all small terminal bonds](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md).

Here are sufficient extra labels to use that same minor for the full test. Record the factor or matching status of each crossing edge, its orientation, its factor-circuit label when applicable, and the marked edges with their owners. On each circuit touching any marked endpoint or retained factor edge, keep its cyclic order of distinguished vertices (marked endpoints and ends of retained factor edges), and the parity of the number of ordinary steps between consecutive distinguished vertices. Retain which distinguished vertices are consecutive across a particular labelled edge. These data have size bounded in terms of $`k,w,N`$: at most $`2k+2wN`$ distinguished vertex occurrences are needed before deduplication. Record also whether any untouched factor circuit has odd length. Such an odd circuit forbids the entire section. An untouched even circuit admits both phases and contributes to none of the retained inequalities.

Given a prescription, enumerate its allowed demands in (LM1) and test total balance and circuit parity from these labels. Propagate one reference center per relevant circuit and form (LM2) from the listed bond boundary and the terminal shore. The phase variables range only over the relevant circuits. A failure anywhere would give one of the very same listed bonds by (LM3). Thus the finite data decide the exact set of attainable prescriptions on $`U`$, including punctures with zero residue. A successful test lifts by integral flow on the original graph. This bounds the size of the decision problem for a specified set of $`k`$ exceptional matching edges; the contraction bags themselves may be arbitrarily large.

## A cyclic obstruction for separated edges

For the no-carry test assume that endpoints of distinct edges of $`U`$ have graph distance at least nine. Every violating bond has a cycle on each shore. In fact a tree shore of order $`a`$ has physical width $`a+2`$, so (LM3) in the no-carry case gives $`a\le5t-4`$. For $`t\ge2`$ the $`t`$ endpoints of crossing marked edges on this shore are mutually at distance at least nine. In the tree each has a path to another such endpoint with at least nine edges. Their disjoint radius-four balls therefore occupy at least $`5t`$ vertices. For $`t=1`$ the bound leaves only a single vertex. At a singleton marked vertex the two factor residual capacities in the outgoing direction sum to $`2+(c_{\rm out}-c_{\rm in})`$. When $`|j_v|=2`$ the centers agree, giving two; when $`|j_v|\le1`$ that sum is at least one. The same is true in the incoming direction. This excludes a singleton violation.

Consequently, at cyclic edge connectivity at least $`5k-1`$ under this separation hypothesis, **every no-carry prescription satisfying circuit parity extends for every phase**. At smaller connectivity a failed choice gives a cyclic bond crossed by $`t`$ marked edges of width at most $`5t-2`$.

There is also a sufficient condition **independent of the number of marked edges**. Let $`h(G)=\min_S|\delta_G(S)|/\min(|S|,|V(G)\setminus S|)`$ over nonempty proper shores. Suppose $`G`$ is cyclically four-edge-connected and endpoints on distinct marked edges are at distance at least $`2m+1`$, for an integer $`m\ge4`$. Then
```math
      (m+1)h(G)\ge 5
      \quad\Longrightarrow\quad
      \text{every parity-admissible no-carry prescription extends in every phase}.   \tag{LM5}
```
Indeed a violating bond with $`t=1`$ would be cyclic of width at most three, and the width inequality excludes $`t=0`$. For $`t\ge2`$, each connected shore contains $`t`$ endpoints of distinct crossing edges. Around each take a radius-$`m`$ ball in the induced shore. A path in that shore to another such endpoint gives at least $`m+1`$ vertices in each ball. The balls are disjoint by the original graph distances. Both shores therefore have order at least $`(m+1)t`$, so $`h(G)\le (5t-2)/((m+1)t)<5/(m+1)`$. The same proof replaces five by $`1+2\max_{e\in U}m_e`$ if $`U`$ is nonempty. This controls all simultaneous marked directions, with no restriction on the order of the factor circuits.

If there is exactly one magnitude-two endpoint on each odd factor circuit, none on the even ones, and all other matching currents are light, (LM1) and parity force zero carries. More generally the no-carry parity condition for a nowhere-zero prescription says that the magnitude-two edges form a join of the odd circuits in the quotient obtained by contracting $`F`$. A spanning tree of that quotient contains such a join. In particular (LM5) gives a five-flow whenever one such join can be chosen with the required separation. The argument does not guarantee this choice in every bridgeless graph.

The replay compares direct modular flows with integral orientations on all 9,288 marked prescriptions on three prisms. Of the 3,192 attainable prescriptions, 1,174 require a carry. On the triangular prism, prescribing two spokes outward with value two on one triangle forces its third light spoke to be one. Their total is five. The replay also checks (LM4) on 278,880 choices of a compatible magnitude pattern and a shore up to complementation. Exactly 186 of the 672 compatible patterns extend for every choice of directions and phases. [Exact verifier](verify_light_matching_sections.py).
