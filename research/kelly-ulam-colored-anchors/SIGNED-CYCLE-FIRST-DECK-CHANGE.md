# Kelly–Ulam: exact first-order deck change for paired two-lifts

**2026-12-15.** Extends the [tree-invisible twisted switch](TREE-INVISIBLE-TWISTED-SWITCHES.md) to arbitrary regular base graphs and distinguishes shortest relative twist from the first actual motif discrepancy. Direct written proof and audit; no unrestricted result, independent review, formal verification or priority claim.

## Setup

Let X be a simple d-regular base graph (not necessarily connected). Take two binary edge signings a,b and let C be the two corresponding two-lifts of X, joined by the identity perfect matching between equal base positions and equal fiber bits. Call the lifts sides 0 and 1. Thus the card C is (d+1)-regular with two equal sides. Let G_0 and G_1 add a root adjacent to one complete side or the other. This is a standard one-cell Godsil–McKay switch about all of C, so the parents share the card and adjacency and complement spectra. As in the earlier checkpoint, the common equitable quotient on the sides and the root gives equality of all tree homomorphism counts and the full one-point missing-row walk profiles.

Write h=a+b over F2 for the relative signing, and let g be the least length of a simple cycle with odd h-parity. If none exists, solve the switching potential on every base component: f(x)+f(y)=h(xy) on all edges, by choosing values on a spanning tree and checking each fundamental cycle. Swapping the sides while adding f to the fiber bit on both sides identifies the complete parents, fixing the root.

When g is finite, every induced count on at most g vertices agrees. At exactly g+1 vertices, the *entire vector* of induced-count differences is zero if and only if

    S = sum over h-odd g-cycles D of (-1)^(sum of a along D)

vanishes, counting each unoriented base cycle once. More precisely, for an unlabeled graph F on g+1 vertices the difference in induced counts is

    2 S ∑_{M ⊆ E(C_g)} (-1)^|M|
        ( [ F ≅ cone(C_g−M) ] − [ F ≅ K_1 ⊔ (C_g−M) ] ).

Here a cone adds a universal vertex, and the copy of C_g in the sum has a fixed vertex and edge set, so edge subsets are summed without dividing by a symmetry factor. In particular the ordinary wheel count for cone(C_g) changes by 2S. If a is identically zero and b has a nonzero cycle parity, then S is positive and the first differing induced order is exactly g+1.

## Proof of the formula

Subsets not containing the added vertex are the same card subsets and cancel exactly. Group the remaining subsets by their occupied base positions T. If the relative signing on X[T] is balanced (no odd relative cycle), a potential f_T exists by the spanning-tree argument. Swapping sides while adding f_T to both fiber bits is a bijection on the subsets over T, preserving the type of every induced graph containing the added vertex. In particular |T|<g causes exact cancellation, which proves the lower bound through order g.

At order g+1 a noncancelling group must use exactly g positions and one card vertex per position. The positions then form an h-odd g-cycle D. This cycle has no chord: a chord would split it into two strictly shorter cycles whose relative parities sum to one. Hence the induced base graph on T is exactly that cycle. Distinct such cycles give distinct position sets. Consider three cases.

1. **Mixed sides.** Fix the side selected at each position. No vertical match edge can appear because there is only one selected vertex per position. Horizontal edge constraints occur only between positions on the same side. Those edges form a proper subset of the cycle, hence a forest. Solve for the fiber offsets f on that forest, swap the sides at every position and send each fiber bit to itself plus f. This bijects the bit assignments for the given side pattern with those for the reversed side pattern, preserving horizontal edges and all root adjacencies under G_0→G_1. So the mixed selections contribute nothing.
2. **One side, root joined to it.** On side s, with signing a for s=0 or b for s=1, a specified horizontal edge set E(D)−M occurs exactly when the equations “endpoint bit difference = edge signing plus the missing-edge indicator” are consistent. Summing the equations around D makes this equivalent to the signing parity being |M| mod 2. The cycle equations then have exactly two assignments, one for each choice of an initial bit. Thus side 0 minus side 1 contributes 2(−1)^(a(D)+|M|) copies of the cone over D−M.
3. **One side, root not joined to it.** The same calculation applies with the other side, so the sign reverses while the new vertex is isolated.

These contributions sum to the asserted formula. For the wheel cone(C_g), no isolated-root term contributes, and among cone terms only M empty has its edge count, so the displayed indicator sum equals one. This holds also for g=3, when cone(C_g) is K4. Hence nonzero S is equivalent to a discrepancy at order g+1, not merely detection by some colored motif. Since the parent order is 4|V(X)|+1, g+1 is proper and the ordinary deck determines this wheel count.

## Cancellation can postpone the first differing order arbitrarily

Fix 4≤g<k. Use a 2-regular base consisting of two cycles of length g and one of length k. Choose the signing parities (a,b) on the three components to be respectively (0,1), (1,0), and (0,1), putting each nonzero signing on a single chosen seam edge. The least relative-odd cycle length is g, but S at g is 1−1=0. In fact the parents agree on all induced counts through k. On the two g components, choose identical parameterizations. Exchanging those components and swapping the sides gives a card automorphism preserving the pattern of horizontal lift edges and the identity matching; it compensates the changed selected side on their entire union. On the k component any root-containing subset of order at most k omits a base position there, so the previous potential argument compensates the changed side on that portion. Combine these bijections on disjoint components, fixing the root.

At order k+1, the first discrepancy is two copies of the cone over C_k. The bijection on the two g components works even when other vertices are used as well. Every choice on the k component still cancels unless it occupies all k of its columns; including the root then uses the entire k+1 vertex budget. Those selections have the single-cycle formula with positive sign, yielding the difference of two. Thus the shortest relative twist need not itself be visible in ordinary induced counts even at its expected next order, and the delay k−g is unbounded.

## Attribution and audit

The local potential argument is the usual sign relabeling of a two-lift; see [Bilu and Linial](https://arxiv.org/abs/math/0312022). The all-card switch is [Godsil and McKay (1982), §2](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf), and [Spinoza and West](https://arxiv.org/abs/1609.00284) give classical smaller-deck coincidences for long cycles. The exact aggregate signed-cycle cancellation formula concerns these paired-lift completions; no priority claim after the focused check. The proof accounts for all possible root-containing subsets at the threshold, including mixed sides, does not divide assignment counts by graph automorphisms, and explicitly treats cancellation before inferring the first separating order. Next: determine whether a connected regular base can enforce the same cancellations through an unbounded interval without the two-component compensation, and how to read a useful next-order invariant when S=0.
