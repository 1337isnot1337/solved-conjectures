# BEC prebooking with exceptional clique slots of linear core degree

**Status:** Structural partial at the Bollobás–Eldridge–Catlin threshold. Written self-audit only; no independent review, Lean certification, or priority claim.

Use the core, size, degree and clique assumptions of the [attached prebooking theorem](PREBOOKED-DIFFUSE-ATTACHMENTS.md). Denote the booked clique union by E and the remaining buffer by W, of size Q. Mark a set M of m exceptional slots in E. The three restrictions on clique-to-core edges from the attached theorem need only hold after deleting the E-to-core edges incident with M. In the average for a booked clique, retain all slots of that clique in the denominator. No other bound is imposed on the core neighborhoods of M. Either of the following reserve conditions suffices.

- **Isolated slots.** There are ms globally isolated blue vertices in W. Delete them from W and use the original effective reserve-width and buffer-load inequalities for the reduced W, with no other change.
- **Forced reserve.** Put $r=ms$ and assume $r<Q$. Define $`\mu_* =s(Q-r)/(Lw+Q-r)`$. Require the original lower bound $100\sqrt{sp\log s}$ on this width, and require

~~~math
\frac{s\max(a,b)}{Q}+\frac{sD}{Q-1}\le\frac1{16},
~~~
  where a, b and D are the original buffer degrees. In this case W need not contain isolated vertices.

## Proof

Take the same exact independent red subsets from global equitable coloring. Choose the booked bijections using the attached theorem's weighted sampling argument on the light edges alone, giving weight zero to every marked slot. The source sample in each clique is still uniform over all slots before the bijections are fixed, so the same estimate applies. Obtain the good row bound simultaneously for *every* initially unbooked red vertex and every core cluster, before requiring any red vertex to lie in the reserve.

Fix such bijections. Let F be the set of unbooked red vertices adjacent to the fixed preimages of marked slots. There are at most ms of them. Enlarge F arbitrarily to r vertices, which is possible because the residual population has size $Lw+Q$ and $r\le Q$. No unbooked red vertex outside this enlarged F can collide across a marked E-to-core edge. Conflicts within E are already excluded: each booked clique has an independent red preimage, and distinct booked cliques have no blue edges between them.

In the isolated case, place the enlarged F bijectively into the isolated slots. There can be no conflict involving the images of these vertices. The remaining red population has size $Lw+Q-r$. Sample its reserve and group its core exactly as in the attached theorem. The simultaneous good row bound remains valid for every red vertex in the new core, since all were initially unbooked. The group counts also apply to preimages of booked light neighbors, whose degrees into the reduced population are at most s. Thus the core local lemma handles the surviving light conflicts, and the final buffer local lemma has exactly the hypotheses for the reduced W. The initial equitable coloring was on the original order, so no separate degree-product hypothesis is needed for the reduced order.

In the forced case, choose the reserve as the enlarged F together with a uniform sample of $Q-r$ vertices from the remaining population. Randomly partition the complement into the same balanced groups as before. For every red vertex the expected neighbor count in group i is at most $`(1-\mu_*/s)q_i`$. The same upper-tail bound produces the independent frugal core classes; again the light row estimate was certified before selecting the enlarged F. The final buffer permutation is completely unrestricted as a bijection from the whole reserve onto W. A vertex has at most s red neighbors in the whole reserve, including the forced vertices. Using s instead of the usual improved cap T in the buffer proof yields the displayed load inequality. In both cases every placement conflict is accounted for.

## Equality examples

Let s be even, $L=s+2$, and let h be an integer asymptotic to a sufficiently large fixed multiple of $\sqrt{s}\log s$. Take $L$ full core cliques of order $w=s-h$. Let $m=\lfloor h/16\rfloor$. Book m cliques of order $s/2+1$ and m cliques of order s. Mark one slot in each smaller clique, and join it to $s/2$ distinct slots of its own core cluster; use distinct core clusters for these stars. In a separate core cluster, join all its slots by a matching to the full-size booked cliques, using at most $\lceil w/m\rceil$ slots in one booked clique. The marked slots and the matched full-size slots have degree s. The core slots have degree at most w after these attachments. The light conditions hold with bound one per booked slot per cluster; the maximum required average is at most $\lceil w/m\rceil/s$, which tends to zero.

Take the buffer to have size $Q=Lh-|E|$. In the isolated variant, use ms isolated slots and a disjoint cycle power of degree at most $s/1000$ on the remaining slots. The reduced buffer size is asymptotic to $(27/32)sh$, the reduced effective width is asymptotic to $(27/32)h$, and the buffer term with T is below $1/16$ for large s. In the forced variant, use no isolated slots: put a cycle power of degree at most $h/100$ on W, and for example a single edge from W to a core cluster not used for the stars or matching. Here a and b are one, the effective width is again asymptotic to $(27/32)h$, and the forced load is below $1/16$ for large s. Both constructions have maximum blue degree s. For any red graph of maximum degree s the product is $(s+1)^2=Ls+1$.

The linear stars exceed the earlier bound of $s/(1024\log s)$ for the specified clique-to-core interfaces. This only separates the hypotheses for those decompositions. It does not show nonpackability or rule out a different decomposition.

## Audit and sources

The key order is: fix the good light placement, then identify the entire forbidden red neighborhood of the marked preimages, then resample the core and reserve on the reduced population. A light-neighbor column count uses the same frugality bound even when the booked vertex has other marked or buffer incidences. The buffer permutation in the forced case does not remember which red vertices were forced: they need only avoid the core, and all their possible collisions inside and against W are counted. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) are the comparisons for fixed degree and, for Kim–Liu, fixed general slack. A checkable written proof of Kun’s large-order announcement has not been verified. The need for a supplied smooth core and a budget for the marked slots remains; unrestricted BEC is open here.
