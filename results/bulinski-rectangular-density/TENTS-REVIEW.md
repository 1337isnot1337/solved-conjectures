# Review of the new two-row density range

The [two triangular bounds](TENTS.md) prove the geometric mean for all starting sets in the two-row problem when $`k=2r`$ and $`\sigma(2rB)\le L\sigma(A)`$, where $`L=4+4/\sqrt L`$. For example the new uniform range includes ratios $`5`$ and $`17/3`$. The [previous uniform criterion](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md) ended at $`4`$. Individual cases of larger ratio were and are covered by other criteria. No claim of optimality is made for $`L`$.

## Inputs and scope

We used the definition on [page 28](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=28) and [Question 7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29) of Bulinski's 2017 paper. The source uses inclusive coordinates. The middle layer here is $`A+D`$ with $`D=rB`$ and the last increment set is $`2D`$. The proof needs only the two-step case of [Petridis's separator lemma](https://arxiv.org/pdf/1101.2532v3#page=6), as applied in [the earlier path proof](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md#1-an-inequality-for-the-points-added), and the exponent-one case of [the distribution inequality](ENDPOINT-COUNTS.md). It also uses the origin in $`B`$, both for containment and for counting just the new intermediate points.

The distinction from the previous argument is that we keep both prefix functions at a potential failed cut. If the upper starting row is short, both the starts and the intermediate points in the lower row have to arrive early. We count only ends outside the intermediate set, so that the gain from these two constraints can be used simultaneously.

The [source and priority checks](ENDPOINT-COUNTS-REVIEW.md#sources-and-bounded-priority-check) also apply here. Additional searches for the question number, two rows, rectangular density, geometric mean and the numeric cutoff turned up the project’s existing results. We did not find the improved cutoff elsewhere in this bounded search. This is a partial result. The full two-row question remains open here.

## Independent mathematical readings

Two other Codex sessions read the proof at SHA-256 `f0fe4c1d0db21c97d53c6a56f7189704c946bf3e6e0cbef633c3d4b1376a4429` on 27 December 2026 UTC. Both took the two cited bounds as inputs. These were internal written reviews.

* One reader checked the strips of the upper closure, strict inequality between the top prefix width and the least failing width, and the two height bounds at the center of the triangles. Removing starts and points outside the prefix preserves every required final sum. The reader verified the reduction to $`M(M-|U|)`$, the sign of the boundary mass, the reflected cross term, (7) and the final monotonicity calculation.
* The other checked the convention for strict prefixes between grid points, the deleted layer in the distribution estimate, the normalization by $`\alpha\beta m^2`$, and the term $`\tau h(1-b)`$ on the right of (7). The derivative bound uses $`d\le1/2`$ and $`d/\tau-v\ge1`$. The final contradiction is strict even at the endpoint of the ratio range.

Neither reader reported a gap. The readings did not establish priority and the new proof has no machine verification. The [finite checks of the input distribution inequality](ENDPOINT-COUNTS-REVIEW.md#reproducible-finite-checks) do not test this ratio theorem.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
