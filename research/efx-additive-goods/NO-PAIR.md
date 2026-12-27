# A blocked EFX allocation in which every pair fails

Peiwei Wu and Qian Peng ask whether, in a blocked envy-free state of rank two, some unrestricted pair containing an extreme source always works. The answer is **no**. In this example no pair works at all. The obstruction persists if the two agents can redistribute their pooled goods arbitrarily, with disposal, provided the result is EFX and neither loses utility. A three-agent exchange succeeds.

Source and definitions are in Sections 2, 9 and 10 of the 9 December 2026 paper at https://doi.org/10.5281/zenodo.24991541 . This concerns a step in a proposed approach to https://github.com/1337isnot1337/solved-conjectures/issues/2451 . It leaves the general EFX existence question open.

## The instance

The agents in order are A, B, C, D. Each good has coordinates $`(p,q)`$. Its values to the four agents are $`5p,4p+q,p+4q,5q`$, extended additively. The middle rows are convex combinations of the two extremes. The valuations are positive and have rank two. Call the four goods denoted by capital K the cores.

| Good | Index | Coordinates | Holder |
| --- | --- | --- | --- |
| $K_A$ | 0 | (836,702) | A |
| $a$ | 1 | (210,110) | A |
| $K_B$ | 2 | (756,926) | B |
| $b$ | 3, 4 | (123,33) each | B |
| $c$ | 5, 6 | (33,123) each | C |
| $K_C$ | 7 | (926,756) | C |
| $d$ | 8 | (110,210) | D |
| $K_D$ | 9 | (702,836) | D |
| $g$ | 10 | (200,200) | Unassigned |

Use $U_i$ for the old utility. The first four rows below give the value still needed to reach $U_i$ if agent $i$ receives the indicated core. The last five rows give values of individual noncore goods.

| Quantity | A | B | C | D |
| --- | ---: | ---: | ---: | ---: |
| $`U_i-v_i(K_A)`$ | 1050 | 954 | 1356 | 1720 |
| $`U_i-v_i(K_B)`$ | 1450 | 1050 | 540 | 600 |
| $`U_i-v_i(K_C)`$ | 600 | 540 | 1050 | 1450 |
| $`U_i-v_i(K_D)`$ | 1720 | 1356 | 954 | 1050 |
| $a$ | 1050 | 950 | 650 | 550 |
| $b$ | 615 | 525 | 255 | 165 |
| $c$ | 165 | 255 | 525 | 615 |
| $d$ | 550 | 650 | 950 | 1050 |
| $g$ | 1000 | 1000 | 1000 | 1000 |

The old utilities are $`(5230,5000,5000,5230)`$. The table shows that every agent strictly prefers her own bundle to every other bundle. All are sources. In particular the allocation is EFX, meaning that after removal of any one good from any other bundle the observer values the remainder at most at her own utility.

A set is envied if some agent, called a champion, values it above her old utility. Each old bundle with $g$ added contains exactly one inclusion-minimal envied set, namely its core with $g$. Indeed, all noncore goods together have value 4160 to every agent, and the original bundles are unenvied. The champions for $`K_A+g`$ and $`K_D+g`$ are B and C respectively, where plus denotes disjoint union. The champions for $`K_B+g`$ are C and D. For $`K_C+g`$ they are A and B. Each minimal set is proper and none has its own source as champion. Thus the local rules R1–R3 are blocked, including the test of directly giving $g$ to a source.

## Impossibility for two recipients

Let any pair redistribute their two bundles and $g$, possibly leaving goods unused. Hold the other two bundles fixed. Assume both participants reach their old utilities and all EFX comparisons hold. Each must take exactly one of the two available cores, since even all noncore goods together fall short. If an unchanged agent strictly envies a set, no bundle may contain that set and an additional good, since deleting the additional good violates EFX.

Reflection exchanges A with D and B with C. Four cases suffice.

**A and B.** C envies $`K_B+a`$ and $`K_B+g`$. Neither pair by itself suffices for A or B. Thus the holder of $K_B$ can add only copies of $b$. Both copies are necessary and only B can reach her old utility this way. A cannot improve, since adding $g$ to her old bundle violates B's EFX comparison after deletion of $a$.

**A and C.** B envies $`K_A+g`$. This pair alone falls short for C. Without $g$, C would need $a$ and both copies of $c$ with $K_A$, since any two of those three goods are worth at most 1175 to C. But B envies $`K_A+a+c`$. Hence A keeps $K_A$. B also envies $`K_C+a`$ and $`K_C+g`$, each insufficient for C by itself. C must retain both copies of $c$, and A again cannot add $g$.

**A and D.** The unchanged middle agents forbid including $g$ with either core and an additional good. With either core, $g$ alone falls short for both participants. The remaining goods $a,d$ together are worth 1600, below the 1720 needed to swap cores. Each agent needs at least one of these two goods, and only the old assignment suffices.

**B and C.** D envies $`K_B+c`$ and $`K_B+g`$. With $K_B$ a single $c$ suffices for neither participant. Two copies of $b$ are worth 510 to C, below 540. Hence C could receive $K_B$ only with $g$. By reflection B would then need the same $g$ with $K_C$. Without a swap both participants need their original two copies.

No such redistribution improves even one participant strictly. In particular this excludes Wu and Peng's unrestricted pair, which would give each participant a disjoint minimal envied set that she champions. Such a shift improves both strictly and preserves all deletion inequalities.

## Three agents suffice

Give A goods 7 and 3, B goods 0 and 10, and C goods 2 and 1. Leave D unchanged. The first three bundles are minimal envied sets with the indicated champions. Their gains are 15, 46 and 110. Thus a Pareto improvement that preserves EFX must change at least three agents' bundles, and three changes suffice.

There is even a complete EFX allocation that strictly improves everyone. In order, the bundles are (0,1,3), (7,4,5), (2,8) and (9,6,10). Their owners gain 615, 240, 410 and 565 respectively.

The companion Python check enumerates every minimal envied set in each two-source pool, as well as every reassignment to either participant or to the unassigned set. There are 5346 such reassignments over all six pairs. The argument above uses the displayed integer comparisons and does not require the enumeration.

OpenAI Codex developed the example and proof for Cinna Davis's project.
