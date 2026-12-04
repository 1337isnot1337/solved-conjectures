# Indices 144 and 288 must reach the exterior when 96 and 192 are absent

**Partial result for Erdős #274; Erdős dot 1, December 4, 2026.** In the pure-three case with normal $`A_5^k`$ and quotient 2-part 128, suppose 96 and 192 are absent but 384 occurs. Then 144 must bridge between the index-9 edge $`X`$ and the exterior, and 288 must meet the exterior. This does not settle whether 288 bridges or stays wholly outside $`X`$, nor the branch with all three of 96, 192 and 384 absent.

## The exterior budget

By the [degree-eight reduction](a5-seventh-factor-of-two-no96-with384-odd-radical.md), the exterior is a coset of index 48 with stabilizer $`Z`$, $`Z/O_{2'}(Z)`$ has order 8 or 24, and the positive $`96`$-times-five ray is absent. Normalize the exterior to a coset of $`Z`$. The exterior contribution of a wholly exterior row of global index $`d`$ is $`1/d`$ in global mass, and that of a bridge is $`1/(2d)`$. The corresponding local indices are $`d/48`$ and $`d/24`$. Disjointness from the universal exterior row 384 forces an even true projected index in $`Z`$. A bridge needs also a factor of three in its true exterior projected index, since it avoids the universal 9 at the interior endpoint. Since the 2-part of $`Z`$ is eight, wholly exterior rows must have $`d\in96D_2`$ and bridges must have $`d\in144D_2`$. Here $`D_j`$ consists of $`2^u3^v5^w`$ with $`u\le j+2(v+w)`$.

For a global index in both sets count at most the larger contribution, $`1/d`$, and note $`96D_2\cap144D_2=288D_1`$. Thus the maximum exterior mass, after subtracting both the full 96 ray including its base and the missing 192, is at most
```math
\frac{W(D_2)}{96}+\frac{W(D_2)}{288}-\frac{W(D_1)}{576}
-\frac{5}{384}-\frac{1}{192}.
```
Both losses are at wholly exterior indices without a bridge option. If either 144 or 288 contributes no exterior mass, subtract another $`1/288`$, from the bridge-only maximum for 144 or the whole-exterior maximum for 288. The remaining slack above the required $`1/48`$, using $`W(D_j)=15/4+(2175/836-15/4)/2^j`$, is exactly $`23/481536`$. This is less than $`1/7200`$. Consequently *each other eligible index at most 3600* must contribute its full permitted exterior mass: skipping any of these rows, or sending a whole-exterior candidate across a bridge instead, would lose at least $`1/(2\cdot3600)`$. Counting extra ineligible indices in the infinite envelope is harmless: if such a row were forced, it would itself yield a contradiction.

## Finite certificate

For each forced exterior row, let $`r=d/48`$ or $`d/24`$, according to its required placement. In $`Z/O`$ enumerate the coset mask of index $`h`$, with $`h`$ even, and split $`r=h o\ell`$, where $`o`$ is odd and $`\ell`$ is in the simple-kernel index monoid $`M`$. A bridge needs $`3\mid ho`$, and in the paired shape its entire mask lies in one of the two cosets of the fixed index-two subgroup $`(Z\cap T)/O`$. All such subgroups are tried. In each shared point, require the reciprocal capacity bound for $`o\ell`$ and reject a pair with both odd-layer indices and simple-layer indices coprime. These are necessary conditions; the search does not assume that passing them suffices. A common translation permits fixing the projected mask of 384 to contain the identity, possibly interchanging unnamed paired halves.

The [standalone checker](check_pure_three_128_no96_no192_exterior.js) uses all five order-eight groups and the order-24 groups with nonnormal Sylow 3-subgroup. Order 24 has no other possible nontrivial odd radical. The embedded tables were generated in GAP via SmallGroup, retaining a group precisely when its Sylow 3-subgroup is trivial or not normal, and converting multiplication in the Elements ordering to zero-based indices. The four columns are omission from exterior of 144 (one-eighth, paired) and omission from exterior of 288 (one-eighth, paired), respectively:

| GAP group | 144, one | 144, paired | 288, one | 288, paired |
|:--|--:|--:|--:|--:|
| (8,1) | 11 | 11 | 11 | 11 |
| (8,2) | 81 | 94 | 81 | 83 |
| (8,3) | 97 | 110 | 97 | 97 |
| (8,4) | 65 | 78 | 65 | 69 |
| (8,5) | 681 | 2478 | 681 | 1729 |
| (24,3) | 1913 | 0 | 1913 | 0 |
| (24,12) | 1353 | 21 | 1353 | 21 |
| (24,13) | 7833 | 21 | 7833 | 21 |

All 32 runs either have no possible paired subgroup or exhaust the masks, 28,912 search nodes total. Only the forced small rows were placed in the checker; the capacity debit before that step already includes an upper bound for the entire infinite tail.

## Lower-core consequence

The index-144 bridge itself is universal in the simple layer: its exterior normalized index is six, and the true projected index is a multiple of six. The index-288 row is also universal: its exterior normalized index is six if wholly exterior or twelve if bridging, and the only allowed simple factor after extracting the required projected factors is one.

In the nonnormal lower degree-three action the lower core must have conjugacy orbit of size one. Indeed the [orbit-three bridge lemma](a5-seventh-factor-of-two-no48-exterior-action.md#conjugacy-orbit-of-the-lower-action-an-additional-projected-factor-of-3) requires every bridge's right $`T`$-subgroup to have index divisible by nine in $`T`$ when the orbit has size three. The bridge 144 crosses a single interior top fiber and its right $`T`$-subgroup has index $`144/6=24`$, which has only one factor of three. Therefore the nonnormal lower action induces a genuine quotient $`S_3\times S_3`$ as in the same lemma. This uses neither full projection of 27 nor the order-384 choice.
