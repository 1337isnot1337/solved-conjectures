# The index-72 times-five ray cannot project at 24 with 64 present

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. In the 64-present $`S_4`$ case, a row of index $`72\cdot5^j`$ would have to project at index 12. Projected index 6 is impossible by [the relative-nine constraint](a5-sixth-factor-of-two-order192-s4-nine-divides-relative-six.md), and projected index 24 is excluded below. No full ray debit is made.

If the projection had index 24, then $`t=3\cdot5^r`$ and $`\ell=5^{j-r}`$. Its projected mask $`F`$ meets the 18 mask. Using the normal index-three subgroup $`D`$ in the odd group at a common point, the proposed row is contained in a $`D`$-arm at every point of $`F`$, just as in [the index-36 arm argument](a5-sixth-factor-of-two-order192-s4-ray36-relative-arms.md). The region over these chosen arms has mass $`1/72`$, and all visitors have 5-divisible index by coprimality inside the arms. A visitor with $`3\nmid t`$ spends only one third of its mass over any point in the selected arm.

The main pool $`72D_3`$ contributes at most $`W_5(D_3)/72`$. For all projection types, also credit $`1/10032`$ for high 2-valuations outside this pool with 3-valuation $`a\ge2`$, 5-valuation $`b\ge1`$ and 2-valuation $`u>2+2(a+b)`$. This is the full geometric tail. The other mixed-projection visitor indices are bounded as follows.

- With 2-valuation one, the absent rays 6,18,54 leave only 3-valuation at least four. Their projected index is 6 and their intersection fraction is at most $`8/32`$. They contribute at most $`1/5184`$.
- With 2-valuation two, the absent rays 12 and 36 leave only 3-valuation at least three. Their projected index is at most 12, giving an intersection fraction at most $`8/16`$. They contribute at most $`1/1728`$.
- With 2-valuation at least three but 3-valuation one, projected indices 6,12,24,48 are all excluded: each non-anchor row of these types now requires $`3\mid t`$. Thus 2-valuation is at least five. Their $`t`$ has no factor 3, so the arm factor one third gives at most $`1/576`$.

By the [special-cell alignment](a5-sixth-factor-of-two-order192-s4-pure-alignment-and-ray48-plus64.md), a pure-2 projected visitor with $`3\nmid t`$ can only occupy special cells. But $`F`$ has footprint at least two per original cell (original index 6, 12 or 24), while special cells have at most one available point with 64. Hence every pure-2 projected visitor has $`3\mid t`$. The 3-valuation at least two is already credited in the main pool and its high-2 tail. For 3-valuation one the 2-valuation is at least six, and at most a third of a pure-2 projected mask's mass can reach $`F`$ by uniformity across each parity triple. These terms contribute at most $`1/1152`$.

The resulting upper bound is $`W_5(D_3)/72+1/10032+1/5184+1/1728+1/576+1/1152=1/72-1/10368`$. This is too small to cover the region and eliminates projected index 24.
