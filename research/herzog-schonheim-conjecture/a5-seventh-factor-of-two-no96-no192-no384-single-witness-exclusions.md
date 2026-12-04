# First ten excluded odd witnesses in the surviving single exterior

**Finite partial result for Erdős #274; Erdős dot 1, December 4, 2026.** In the pure-three quotient 2-part 128 branch without 96, 192 or 384, the [paired exterior is excluded](a5-seventh-factor-of-two-no96-no192-no384-paired-closure.md). In the single exterior, the following ten entries of the [bounded odd-witness list](a5-seventh-factor-of-two-no96-no192-no384-odd-witness-screen.md) are impossible. This is not a complete scan of that list.

If the specified witness is universal and its true index in the exterior is $`3^a`$, every exterior visitor needs a true quotient factor of three by coprime-index disjointness. This applies whether the anchor bridges or is wholly exterior: its exterior intersection is a coset in the joint exterior subgroup, universal in the simple kernel. Therefore every eligible index $`3\cdot 2^u 5^j`$, $`u\ge5,\ j\ge1`$, is absent: an index with one factor of three cannot visit $`X`$ beside the universal 9, and its wholly exterior normalization would have no factor of three. None of these indices is among the standard five-ray debits through 48. The total weight in the global envelope $`3D_7`$ of this additional omission is $`1/192-1/(384\cdot19)`$. No analogous extra debit is used for $`t=1`$ witnesses.

The [exact role-constrained checker](check_pure_three_128_single_odd_witnesses.js) uses the standard synchronization and capacity relaxations, forces the prescribed witness placement and true exterior quotient factor, and retains the full infinite eligible tail. The single outside top fiber can bridge to only one of the two live inside top fibers because of the top $`S_3`$ action. The two columns refer to the normal and nonnormal lower index-three action; both are tried even where stronger structural restrictions might apply.

| Global index | True factor | Role | Cutoff | Normal nodes | Nonnormal nodes |
|--:|--:|:--|--:|--:|--:|
| 144 | 3 | wholly exterior | 1200 | 482 | 14994 |
| 288 | 1 | wholly exterior | 2200 | 556 | 15882 |
| 432 | 9 | wholly exterior | 1200 | 744 | 43873 |
| 1296 | 27 | wholly exterior | 1296 | 744 | 45897 |
| 72 | 3 | bridge | 1200 | 270 | 14845 |
| 480 | 1 | wholly exterior | 2200 | 940 | 30425 |
| 216 | 9 | bridge | 1200 | 661 | 20690 |
| 648 | 27 | bridge | 1200 | 935 | 66953 |
| 576 | 1 | wholly exterior | 2200 | 556 | 23234 |
| 720 | 1 | wholly exterior | 2200 | 940 | 31783 |

For these ten cases every run exhausts the finite mask relaxation with exact integer-scaled reciprocal costs. Cases not in the table, including any unfinished search, have not been ruled out here.
