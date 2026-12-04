# The two-eighths exterior is excluded in the order-384 quotient

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. This closes the last order-384 case of the pure-three branch at quotient 2-part 128 when 48 is omitted. Together with the [one-quarter closure](a5-seventh-factor-of-two-order384-one-quarter-closure.md) and the [odd-radical reductions](a5-seventh-factor-of-two-no48-odd-radical.md), only order 1152 remains under omission of 48. The unrestricted conjecture remains open.

Use the established anchors 18, 27, 36, 54, 72, 81, 96 and 108, and the absent rays at 27, 36 and 54. The 54 and 108 rows are both universal. The [exact driver](check_pure_three_128_order384_two_eighths_closure.js) uses a further necessary restriction on the two top fibers of the index-9 edge. The normal odd subgroup $`O`$ maps to $`C_3`$ in their common lower $`S_3`$ action; it cannot map trivially because $`T/O`$ is a 2-group. At a fixed projected $`B`$-point in such a top fiber, the parity of the lower $`S_3`$ label is fixed. The three normal $`O`$ arms give bijectively its three lower labels of that parity. Row 27 uses one lower two-point edge in both top fibers. The full reference arms of 27 are the same as those of every higher pure power, by the affine argument; they are also the arms selected by 54 wherever it projects. Thus 54's lower masks are subsets of the 27 edge. Rows 18, 36 and 72, at their points in $`X`$, each occupy the opposite first arm. Their lower masks are subsets of the complementary edge. These restrictions hold even if a row has not yet been assigned when the 27 edge is fixed.

In this relaxation, with the full infinite reciprocal tail credited, the following omissions through global index 1450 all close:
```text
162, with no 81-ray debit yet                18665
all pure powers from 243, after forcing 162  17876
240, with the 81-ray debit                   24212
288, with the 81-ray debit                   19661
384, with the 81-ray debit                   18587
```
The second row debits the entire pure-power family $`1/162`$. Hence 162 and some pure power at least 243 occur, giving the unconditional 81-ray exclusion by the [third-arm lemma](a5-seventh-factor-of-two-no48-odd-radical.md). With the 36 and 81 rays excluded, the excess is below $`0.00434`$. It therefore also forces 144, 192 and 216, each with reciprocal greater than the excess. The remaining three exact checks force 240, 288 and 384.

Now the [one-quarter concluding argument](a5-seventh-factor-of-two-order384-one-quarter-closure.md#five-free-rows-have-just-one-possible-exterior-point) applies unchanged to the **joint** exterior. It needs only that the exterior is a single index-24 coset, that its image in $`B`$ has order 16, and that a top bridge spends half its mass and projected points there. All hold for the union of the two eighths. In particular 240 makes half of this *joint* projection 5-only, and 96, 192, 384 leave just one point in the other half. Thus 72, 144, 216 and 288 are wholly in $`X`$. Their universal first and second arms give absence of the 72- and 108-times-five rays in addition to the previously charged 36 ray. The final exact excess is $`-49/33858`$. No cap on the odd parts is imposed.
