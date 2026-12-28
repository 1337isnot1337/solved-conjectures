# Review of the higher sumset bounds

27 December 2026 UTC. The proof uses the classical [Plünnecke inequality](https://arxiv.org/pdf/1101.5001v4#page=5) in a finite addition graph. All estimates and constructions are written arguments. The [source comparison](SCREEN.md) identifies the published exponent gap and records the separate literature search.

## Proofs checked

* [Theorem 1 and the general upper estimate](https://github.com/1337isnot1337/solved-conjectures/blob/057e0c2857e38963c4a296a5c1c7a24e29ac9d40/research/ruzsa-higher-sumsets/PROOF.md), SHA-256 `28c784306313d6ac2c05a4e4bb2af50d1a98b57925f9a215d59201dceb9a5530`.
* [Theorem 2 at exact input sizes](https://github.com/1337isnot1337/solved-conjectures/blob/057e0c2857e38963c4a296a5c1c7a24e29ac9d40/research/ruzsa-higher-sumsets/EXACT.md), SHA-256 `fd9585bba6fa695f61d1e4e8d71c70230cc56d7ca4cdc2e6ae4f6b523ae5e0fa`.

For GitHub rendering we moved the TeX row break in (1) to the start of the next line. The [publication copy of Theorem 2](EXACT.md) has SHA-256 `48b28f088ef5e277453fde762438a3bfb632da04dec3d8ab0bee7468177aa8c0`. Comparison with the reviewed proof gives identical text after whitespace is removed. The landing page has the same display adjustment.

Two other Codex sessions independently checked both proofs, taking Plünnecke’s inequality as given. Neither reported a gap.

* One reader checked the minimum ratios, the integer order that guarantees a new point in every translate, and both reasons the projections have size at most $`d_a`$. In particular the first changed position of a projected tuple remains the first changed position in its parent even for nonconsecutive indices. The reader checked the entropy calculation for orders with $`r\nmid h`$, both bounds at the crossing of the triangular number and $`H`$, and the small-excess constructions, including $`k=3`$ and $`m=D=r=1`$.
* The other checked the ordered projections and the passage between the two forms of the bound for $`D\ge m`$. The reader verified that enough points remain for both intervals and that the bounded-$`D`$ construction includes an empty sum of gaps. The partial-sum bijection for the positive ceilings gives (2). The adjustment in (3) includes the largest possible product $`L^r`$ without coincident starts. The number of pairs consumed is bounded in terms of the orders while the number available grows uniformly in $`D/m\ge1`$.

For the second proof the first reader also checked the exact ceilings and the first crossing, the complete use of the opposing budget when multiplicities differ, the absence of triple overlaps, the quadratic reduction in the last two lengths, and the base-$`L`$ corrections including $`r=2`$. The reader checked the reserved block and the argument for the finite exceptional range.

For the construction with bounded $`m`$, the second reader checked that cancellation in a block with differing multiplicities would require the opposing representation to use all $`r`$ ordinary axes there, leaving no room even for a common copy that was cancelled. This gives exactly (8). The reader checked the degree of $`Q`$, the base-$`L`$ adjustments including zero digits, $`r=1,2`$, the behavior at $`m=1`$ and the dependence of the constants in the remaining finite range.

A third Codex session checked the landing-page statement and the two calculations below against the proofs. The landing page now repeats the full interval for $`\alpha`$ at the reader’s suggestion. This reading concerned the examples and statement only.

These were internal mathematical checks. A Lean proof was [added later](FORMALIZATION.md).

## Two checks by hand

These examples use the constructions in the proofs. They are not inputs to either argument. Intervals have integer endpoints and contain both endpoints.

### A residual gap in the interval

For $`m\ge300`$ take $`D=300`$ in [Theorem 1](PROOF.md). The parameters are $`k=10`$, $`d=90`$, $`s=18`$, $`t=11`$, $`g=12`$. Take
```math
 B=[0,9]\cup\{10,20,\ldots,90\},\qquad
 A=[0,89]\cup[102,m]\cup\{m+200j:1\le j\le11\}.
```
The two intervals contain $`m-11`$ points altogether. The first sumset of this core is $`[0,m+90]`$. The other $`11`$ starts give $`11\cdot19`$ points, for a total of $`m+300`$. Also
```math
 2B=[0,99]\cup\{100,110,\ldots,180\}.
```
The core now gives $`[0,m+180]`$ and the separated starts give $`11\cdot109`$ more points. The second increase is $`(181+1199)-300=1080`$. In particular letting $`m`$ grow makes the first ratio arbitrarily close to one with both increases fixed.

### Two exact adjustments with three starts

Use [Theorem 2, §§4–5](EXACT.md#4-prescribing-the-smaller-iterated-sumset) at $`r=2,h=3`$. There are nine axes, with lengths $`L`$ on seven axes and $`L+u,L-u`$ on the last two. There is one extra point. Before overlaps, (2) and (7) give
```math
 P(L,u)=(1+18L+36L^2-u^2)+(1+9L)+1
       =36L^2+27L+3-u^2.
```
For $`T=1\,445\,252`$, $`P(199,0)\lt T`$ and $`P(200,0)=1\,445\,403`$. The excess $`151`$ first falls by $`144`$ on taking $`u=12`$. Use coordinates $`(200,194)`$ in the block for the extra point. Exactly seven values of the second coordinate, from $`194`$ through $`200`$, give the remaining overlap. This realizes $`|2B|=T`$.

Take two starts at the same level at displacement $`(199,200)`$ in the reserved pair of axes and one start at another level. Their translates of $`2B`$ have total size $`3T-2=4\,335\,754`$ by (3). The first three axes alone give $`|3B|\ge201^3=8\,120\,601`$.
