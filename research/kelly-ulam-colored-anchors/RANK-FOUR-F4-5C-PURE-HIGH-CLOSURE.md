# The pure-high unequal 5c remainder also has exact quarter-turns and is excluded

31 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common walk corank four and rank-four discrepancy of F4:01346. All double-four cases were excluded in the preceding proof. Here all sixteen surviving high pure active unequal-leaf midpoint tuples are excluded analytically from their exact visibility and support properties. Only 88 pure-low unequal tuples remain. Arbitrary graph order and exterior. No full 5c or general reconstruction claim, independent review or priority claim.

Use [the previous paired-column and unequal moment theorem](RANK-FOUR-F4-5C-DOUBLE-FOUR-CLOSURE-AND-UNEQUAL-MOMENTS.md) and its [exact certificate](fivec-paired-column-count-filter.js), which outputs all 104 necessary tuples. Write x for the four-site leaf, y for the two-site leaf, t for its active R direction, t' for the other direction, and epsilon in {±1} for the tiny realignment coupling. Let u be the projected coordinate at the pure active R type (t nonzero, t' zero). In each of the sixteen high pure tuples the following facts are verified directly from the output (using the exact coefficient matrix):

- u sees precisely two of four distinct simple invisible roots. Its exact cross resolvent-difference row changes x and not y.
- epsilon is nonzero, and t' has support six: the pure active type has size two, while G plus the other pure type have total six.
- If G has four sites, the F_R t coefficient along t' is zero, inconsistent with epsilon. Otherwise G has two sites and the other pure type four. In that case F_R t has t' coefficient epsilon, but G/2+epsilon(b_y-alpha) is 1 or 2, where alpha is its t coefficient and b_y the tiny diagonal. (For each G=4 tuple the corresponding delta is 3 or 4.)

We show the pure high omission also has the quarter-turn geometry, using only the first two properties. By the zero y resolvent entry, cyc(u) and cyc(y) are orthogonal: all <u,A^j y> vanish by the Laurent expansion, hence so do inner products of all Krylov vectors by symmetry. Both cyclic spaces have dimension at least two by invertibility of the original cross block, so they are the two complementary invariant planes in K. Thus the unseen plane at u is exactly

    W=span(y,A y)=span(y,c_xy x-t'),

where c_xy=-epsilon is the nonzero midpoint coefficient of x in A y; the omitted coordinate lies on the pure active type and vanishes on t'. The two W eigenvectors have both nonzero y and nonzero c_xy x-t' components, since the off-diagonal coupling in this orthogonal basis is nonzero. In particular each unseen original eigenvector has all six t' sites in its support on R. The span of x and W contains both y and t' separately, a union of 12 active sites.

After literal transposition of the tiny leaf, the realigned parent is Q_x A Q_x. This permutation realignment fixes the omitted R site, preserving its actual matched card. At the omission the exact realigned resolvent discrepancy is a nonzero scalar rational multiple of x, because Q_x reflection changes only the x line and the leading adjacency coefficient is nonzero there. The signed cycle restriction of the [unequal quarter-turn proof](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md) forces all four x sites into one actual cycle of any survivor permutation P. In particular this cycle has length at least four. The card conjugator q_x is the reflection negating x, and the commuting residual B=q_x P has skew rank at most four, with its nonzero skew range containing an original unseen eigenvector at one of the two unseen simple roots (and both if its rank is four). Hence

    rank(skew P)<=2+rank(skew B)<=6.

Since the whole x leaf lies in one cycle, q_x preserves each actual cycle block; B is block diagonal in those same coordinate blocks. Its skew range is supported on the non-involutory cycles of P (q_x is identity off the x-containing cycle). Rank two or four of P with nonzero residual skew is impossible: its cycle union must contain the four x sites and the six distinct surviving t' sites of an unseen original eigenvector, but skew rank at most four has cycle union at most eight. Therefore in those two rank alternatives B must be symmetric, and rank P skew at most two.

If rank P skew were six, equality in the two rank bounds would make rank B skew four and put x and both original unseen eigenvectors in the skew range N of P. Consequently x,y,t' belong to N. Their disjoint supports total exactly twelve. The cycle-size bound forces three exact four-cycles, covering these twelve sites. The cycle containing all four x sites is precisely that leaf. Since x lies in N, it lies in its own quarter-turn plane; on this plane q_x is a single reflection, so q_x P is symmetric there, and it is symmetric also on the remaining real-eigenvalue lines on the cycle. Thus the entire residual skew range has zero coordinate restriction to x. But saturation puts all of W in that skew range, including c_xy x-t', whose x component is nonzero. Contradiction.

Only rank two remains, and B is symmetric by the earlier support argument. It is exactly one four-cycle on x and involution off it. Saturation puts x in that quarter-turn plane, so the usual fixed degree contrast and exact exterior signed correspondence hold as in the [exterior moment theorem](RANK-FOUR-F4-TINY-LEAF-EXTERIOR-MOMENTS.md). This proof applies to every active pure omission of the tuple, not just one.

The mixed G omission has the same quarter-turn geometry by section 4 of the preceding double-four/unequal theorem, regardless of its visible count. We now have both independent active directions, so the first-moment and pure-versus-mixed binary-residual arguments of section 5 there apply without any use of the original low hypothesis except to establish the very geometry just proved. They force

    F_R t=alpha t+epsilon t',
    G/2+epsilon(b_y-alpha)=0.

Every one of the sixteen high pure tuples violates one of these equations, by the explicit table properties at the beginning. For a directly reproducible check, append the following to the existing certificate in place of its final console output (after the afterDelta array has been constructed):

```js
const highPure=afterDelta.filter(t=>t.miss[t.m===4?2:4]===2);
if(highPure.length!==16)throw Error("Unexpected high pure count");
for(const t of highPure){
 const f=t.m===4,eps=-(f?t.d:t.b),coeff=f?t.y:t.z;
 const alpha=f?t.x:t.w,by=f?t.c:t.a;
 if(!eps||t.roots!==4||t.supp[f?2:4]!== (f?"10000":"01000")
       ||(f?t.G+t.M:t.H+t.G)!==6)
  throw Error("Unexpected high pure structural premise");
 if(coeff===eps && t.G/2+eps*(by-alpha)===0)
  throw Error("Unexpected surviving high geometry");
}
console.log({pureHighExcluded:highPure.length,pureLowRemain:afterDelta.length-highPure.length});
```

The structural checks and the coefficient tests were performed on the exact certificate output; all sixteen pass the stated premises and fail the simultaneous moment requirements. Only the 88 pure-low unequal tuples remain, all with the realigned invariant active plane and scalar rank-two discrepancy pencil. Those cases still require further work.

Audit: The high pure unseen plane includes the actual coupled vector c_xy x-t', not just a pure y and R guess. It is identified by the zero y resolvent entry and nonzero invisible cross coupling, and its full R support six is the crucial output-derived property. Saturation uses both unseen original eigenvectors at rank six; the rank-four upper bound counts actual non-involutory sites without assuming outside fixed. The scalar-row restriction does not separate different rational poles. The final moment application uses only proved quarter-turns at both active types, not an unjustified extension of the low hypothesis.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank routes and [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), whose distinct-response claim remains abstract-only locally; possible overlap/priority uncertain. No independent review. Retain on research.
