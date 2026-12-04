# Force 144 and remove the index-72 ray with 96 present

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. The last order-192 Hall case (96 present) forces 144, and consequently loses the whole index-$`72\cdot5^j`$ ray.

The [exact omission driver](check_pure_three_order192_with96_force144.js) uses [mandatory 108 and the finer-arm restrictions](a5-sixth-factor-of-two-pure-three-order192-with96-force108.md) together with the [exterior dichotomies](a5-sixth-factor-of-two-pure-three-order192-with96-exterior-modes.md). It uses the complete exterior-capacity overestimate and credits all of the global tail above 1750. In the 192-absent shapes it debits the absent 192; in the present shapes it applies the offset exterior-family debits. Omitting 144 exhausts these placements:

| Exterior after 96 | Normal | Nonnormal |
|---|---:|---:|
| Two fibers, 192 absent, a pure-three point | 1,030 | 10,490 |
| One fiber, 192 absent, a pure-three point | 1,012 | 10,031 |
| One fiber, 192 absent, all mixed with forced 864 | 174 | 1,687 |
| One remaining point after 192, either geometry | 1,105 | 45,959 |

Thus 144 occurs. The [earlier conditional first-arm argument](a5-sixth-factor-of-two-pure-three-order192-without96-lock-72.md) now applies: 18,36,72,144 fill the first arm opposite to 27 on at least 58 positions of $`X`$. It forbids the $`72\cdot5^j`$ ray, forces $`9\mid t`$ for projected index 24 except global 72, and guarantees agreement of the first arm of 108 with that of 27 on its whole mask (as their graphs agree on more than half of its 16 points). More generally the same first-arm agreement holds for every projected-index-12 row other than 36. The final case itself is still open.
