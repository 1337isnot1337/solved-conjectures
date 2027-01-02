# A compatible third puncture on a physical path

Suppose a simple graph has no nowhere-zero ternary flow but has two flows with sole zeros at distinct edges $`e,g`$. For **every** choice of these witnesses at incident edges there is a third witness with zeros on a nonempty proper subset of one simple path. The union of all three zero sets is a forest, and their coordinatewise product is already a conserved ternary flow. In a quintic graph the three witnesses therefore have no ordinary vertex with three different minority incidences. The third witness depends on the given pair and may have several zeros.

The same result holds for disjoint edges if at least one of the two marked blocks in the [sum and difference of the witnesses](SWITCHING-TWO-PUNCTURE-FLOWS-ON-THEIR-COMMON-EDGES.md#two-private-zeros-force-two-rigid-physical-blocks) remains connected after deleting the marks. This includes every incident pair in any simple three-flow-critical graph, in particular in a hypothetical four-edge-connected vertex-minimum counterexample. In the remaining disjoint case the earlier theorem supplies its two physical bonds and strong immersion of $`K_4`$.

## Two complementary sets of holes

Fix reference directions and compute modulo three. Call the full sum and difference supports red and blue. Each marked block contains both marks; the current ratios between them are opposite singletons on the two blocks, even allowing every flow within each block. For incident marks the block forcing equal outward currents cannot have them as a two-edge bond. Choose such a nonseries block for red. For disjoint marks choose either nonseries block if available. All other blocks of each color keep their old currents.

In the red block with both marks deleted, take a shortest path among paths joining the ends of either marked edge. Call its length $`d`$, its endpoints the ends of $`e`$, and its circuit with $`e`$ the circuit $`C`$. At least one endpoint of $`g`$ lies outside $`C`$. Otherwise the subpath between its two endpoints would be a shorter candidate, since the simple graph has no parallel marks. For incident marks it is the other, unshared endpoint that lies outside.

Normalize the red and blue currents $`r,b`$ so that $`r_e=-b_e`$ and $`r_g=b_g`$. Then $`f=r+b`$ and $`j=r-b`$ are the given private witnesses up to reversal and their order. Indeed the two colors came from their half-sum and half-difference. Interchanging the colors or negating either one only permutes or reverses the recovered witnesses. Take the signed unit circuit $`c`$ on $`C`$ with $`c_e=r_e`$. Define the two subsets of the path by

```math
 X=\{i\in C-e:r_i=-c_i\},\qquad Y=\{i\in C-e:r_i=c_i\}.          \tag{CFP1}
```

The flows $`h_+=f+c`$ and $`h_-=f-c`$ have zero sets exactly $`X`$ and $`Y`$ respectively. Each is nonzero on both marks. In particular both sets are nonempty, since an empty one would give a full flow. For either set, adjoining $`e,g`$ still gives a forest. Adjoining $`e`$ retains a proper subset of $`C`$ and $`g`$ has an endpoint outside it.

Write $`\mathbf{1}_e`$ for the coordinate unit vector at the reference edge. Pointwise multiplication gives the two explicit identities

```math
 f j h_+=r+c-b,\qquad
 f j h_-=(r-c-b)-c_e\mathbf{1}_e.                                    \tag{CFP2}
```

Indeed on ordinary red edges $`fj=1`$ and on ordinary blue edges $`fj=-1`$. At both marks the product is zero. The two preceding formulas agree there because $`r_e-c_e-b_e=c_e`$, $`r_e+c_e-b_e=0`$ and $`r_g=b_g`$. Thus the plus choice has zero common charge in the [four-layer calculation](NONLINEAR-SUPERPOSITION-OF-THREE-PUNCTURE-FLOWS.md#four-labels-and-one-forest-calculation). For the minus choice the unique forest correction is $`c_e\mathbf{1}_e`$. The smaller of the two choices has at most $`\lfloor d/2\rfloor`$ new punctures and even then any charge is confined to the two ends of $`e`$. If $`d=2`$, both new witnesses have a single zero, on different edges. For the plus choice every ordinary quintic vertex has two witnesses with the same minority incidence, by the product identity and the local divergence test in the four-layer proof. For the minus choice this holds as well outside its marked forest.

These conclusions retain both original private witnesses. In particular their common-rule forest equation can always be made solvable with a third, actually realized flow in this class.

In fact neither constructed triple can have a full repair by a common odd rule when both hole sets are nonempty and the marked union is a forest. On ordinary red edges the first two inputs agree. On ordinary blue edges the triple is $`(b,-b,b)`$. Thus at most three projective tetrahedral directions occur. On any three such directions the three coordinate projections and their product realize all four projective sign rules: any two of these four functions have a quotient taking each sign on two of the four tetrahedral directions. Their restrictions to three are therefore distinct, and restricting further still covers all rules. The three projections extend uniquely to the inputs, and the corrected product in (CFP2) is zero at $`g`$ for either choice. So passing the common-charge test alone cannot finish the proof. One must change the layer currents or construct different witnesses.

This last distinction occurs on an actual flowable graph. Keep the first two witnesses at edges $`12,14`$ of the [six-vertex complete-graph example](NONLINEAR-SUPERPOSITION-OF-THREE-PUNCTURE-FLOWS.md#a-three-way-repair-missed-by-every-two-way-test). The red triangle on vertices $`1,2,3`$ yields third witnesses with sole zeros at $`13`$ and $`23`$. Neither can complete a common-rule repair. With the very same first two inputs, the third witness in that example at $`15`$ does complete one.

## The remaining fixed-current condition

There is a physical restriction for **every** red simple circuit through $`e`$ avoiding $`g`$, whether or not it is shortest. Keep its normalization $`c_e=r_e`$. Remove the forward edges $`A=Y\cup\{e\}`$ from the full red support and let $`K`$ be the graph of the remaining red edges. The flow $`k=r-c`$ is nowhere zero on $`K`$ and on each $`i\in X`$ satisfies $`k_i=c_i`$. Every nowhere-zero ternary flow $`k'`$ on $`K`$ with these same prescribed values on $`X`$ must satisfy $`k'_g=r_g`$. Otherwise $`c+k'`$ is a full red flow: on a shared edge its value is $`2c_i\ne0`$. It keeps the value at $`e`$ and reverses that at $`g`$. This violates the red block's forced ratio, and directly restores the original graph by subtracting the old blue flow.

Consequently some backward edge $`x\in X`$ belongs to the same physical cycle-matroid block of $`K`$ as $`g`$. If none did, reversing that block would flip $`g`$ and keep every prescription. There is therefore a simple circuit through $`g,x`$ avoiding **all** forward edges of $`C`$. When $`|X|=1`$, the smaller physical graph $`K`$ already forces the ratio between its sole backward edge and $`g`$ in all its nowhere-zero flows. For larger $`X`$ the conclusion concerns their joint prescription. Forcing this prescription to admit the opposite value at $`g`$ would suffice to repair the original two witnesses.

## What separate changes in the two colors can accomplish

Keep $`f=r+b`$ and $`j=r-b`$, and allow a third witness $`h=r'+b'`$. Here $`r',b'`$ are arbitrary conserved ternary currents supported on the old red and blue edges respectively. They may vanish at old edges, including the marks. Assume the union of the three zero sets is a forest. Then the full common-rule repairs are **exactly** the nowhere-zero members of

```math
 \{\,sR+tB:R\in\{r,r'\},\ B\in\{b,b'\},\ s,t\in\{1,-1\}\,\}.       \tag{CFP3}
```

On the ordinary red edges a rule sees $`(r,r,r')`$. On the two projective sign directions of $`(r,r')`$ every odd sign rule agrees with one of the signed coordinate projections, even if only one direction occurs. The same argument applies on ordinary blue edges, where the input is $`(b,-b,b')`$. The colors have disjoint sets of ordinary directions, so choices on them are independent. Each sum in (CFP3) conserves and gives the required ordinary currents. Its extension to the forest is unique.

If each changed color has a zero on an edge belonging exclusively to that color, every full sum would have to use the original current in both colors. Those choices give only $`f,j`$ up to sign. In particular an arbitrary perturbation $`h=f+u`$ supported in red cannot repair by a common rule if $`h`$ has even one zero on an exclusive red edge. This holds for any red circulation $`u`$. The fixed-current test in the preceding section offers a way past this restriction by changing the supported graph on which the red response is sought.

For arbitrary third witnesses, realizing all four ordinary tetrahedral directions is necessary for a common rule to improve on the ternary linear span of the three inputs. Any three of the four tetrahedral vectors are linearly independent, so arbitrary prescribed signs on three or fewer directions are values of a linear form. Its linear combination of the actual flows uniquely extends those ordinary values. If all four directions occur, the four nonzero values of a linear form must sum to zero and therefore split two of each sign. Those are precisely the three coordinate projections up to sign. Thus a successful common rule with all four directions and a private zero in each input genuinely goes beyond their span.

There is a consequence for **all pairs**, including disjoint marks which are series in both colors. In a nonflowable original graph any conserved red current nonzero on all exclusive red edges must be nonzero at both marks and give the original rigid ratio there. If either mark were zero, at most one mark could forbid a choice of sign for the old blue current, so one signed sum would be full. The same holds for blue. In particular deleting either mark or both marks from either marked block leaves a nonflowable graph. To apply the argument in just the marked block, extend over every other block by its given flow.

Choose opposite deletions in the two marked blocks. They give edge-disjoint, connected nonflowable physical subgraphs. Each either has a bridge, which together with its deleted mark formed a two-edge bond of that color block, or yields a bridgeless three-flow-critical graph by contraction with loops discarded. Indeed contractions preserve bridgelessness; keep contracting edges as long as the graph remains nonflowable. A bridgeless contraction-critical graph has no two-edge bond since a private witness at one bond edge would have to vanish also at the other. Thus each bridgeless outcome is three-edge-connected, and its construction uses only the original physical edges.

The [standalone regression](verify_compatible_third_puncture.py) tests the two products and their actual zeros, the forest condition on shortest paths, all fixed-current responses on the smaller physical graphs, and existence of the asserted second circuits by independent enumeration. It also compares the full set in (CFP3) with direct testing of every full physical flow for a pair of six-vertex witnesses.
