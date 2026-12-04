# Exclude the pure-three branch through quotient 3-part 27 at 2-part 32

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal reduction for a normal $`A_5^k`$ kernel and quotient order $`32\cdot3^a5^b`$, the pure-three branch is impossible when $`a\le3`$, for all $`b,k`$. The pure-two branch at 32 is not covered.

The [first-action proof](a5-fifth-factor-of-two-first-actions.md) already handles $`a\le2`$. Take $`a=3`$. Work with $`G/L=S_3`$, $`T=L/N`$ of 2-part 16 and 3-part 9. In the residual square the index-9 part projects to an edge $`U`$, with universal $`T`$-index-3 slices. Indices 3, 6, 9, 12 and 24 occur. The $`c5^j`$ families, $`c=3,6,12,24`$, $`j\ge1`$, are all absent. For $`c=24`$ use the [one- or two-fiber mass test](a5-fourth-factor-of-two-edge-six.md) after 24, with the larger $`D_{4-r}`$ in the one-fiber normalized pool (still $`W_5<3/4`$). The residual region outside $`U`$ is one quarter or two eighths, with successive full index-2 cuts. The 3-exponent tail costs $`1/42`$; the excess is
```math
F=\frac16-\frac{5/4-725/836}{32}-\frac1{24}-\frac1{48}
  -\frac1{96}-\frac1{42}=0.0579787537\ldots .
```

## Force 18 and 27

If 18 is absent, $`F-1/18<1/36`$ forces 27 and 36. Index 36 meets $`U`$: it cannot be a singleton in the quarter (slice index 6), or touch either eighth (slice index 6 or 12). Neither 27 nor any $`9\cdot5^j`$ can leave $`U`$, since they are odd. By the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) at a point met by 36, the two full slices from 9 and 27 and the universal $`T`$-slice from 36 exclude $`9\cdot5^j`$. The mass $`1/36`$ of that family exceeds the remaining excess. Thus 18 occurs and is wholly on $`U`$ because its slice index (3 or 6) cannot enter a quarter or eighth.

Suppose 27 is absent. Then $`F-1/27<1/45`$ forces 36 and 45. If 48 occurs, it leaves one eighth or two sixteenths outside $`U`$, depending on whether it is a singleton or edge. The one- and two-fiber tests exclude $`48\cdot5^j`$ at cost $`1/192`$. This forces 54, but does not force 72 or 108. The exact checker below treats this branch separately with mandatory rows 18, 36, 45 and 54, and with 27 omitted.

If 48 is absent as well as 27, $`F-1/27-1/48=0.0001083833\ldots<1/108`$ forces 54, 72, 96 and 108. Index 96 must project to a singleton outside $`U`$: it is not divisible by 9, and an edge would have relative pure index 32, exceeding the 2-part of $`T`$. If there is one quarter, 96 occupies a subcoset of index 4 inside that quarter; a singleton 72 in the quarter would have normalized index 3, incompatible. If there are two eighths, a singleton 72 is already impossible there since its relative index is 12. Thus 72 meets $`U`$ in either case. The part of index 108 must likewise meet $`U`$ (a singleton outside would have relative index 18, and an edge entirely outside would need both eighths with relative index 36). It can touch the quarter in one endpoint, so retain only the lower bound $`3/108`$ for its mass inside $`U`$.

The [45-domain argument](a5-fourth-factor-of-two-pure-three-force-24.md) otherwise still works: 18, 54 stay wholly in $`U`$; 36 and 72 must touch $`U`$; all four have universal slices there, because the nonuniversal option for 54 would occupy the entire available projected domain of both endpoints and meet 18. Index 36 also stays wholly in $`U`$: in two eighths its edge slice index 12 is impossible; in the one quarter the same proposed edge slice would have normalized index 3, so it would meet 96 as in the index-72 singleton case. The projected 5-free mass is at least
```math
6/18+6/36+6/54+3/72+3/108=49/72>2/3.
```
This is impossible. Thus 27 is forced, and its odd anchor with 9 and 18 excludes $`9\cdot5^j`$.

## Force 36, 48 and finish

If 36 is absent, $`F-1/36-1/36`$ forces 48 and 72. The first debit is the missing $`9\cdot5^j`$ family, the second the missing part of index 36. Index 72 then meets $`U`$, with universal slice index 12 or 24 there. The [two- and three-coset obstruction](a5-fourth-factor-of-two-singleton-six.md) with 18 and 72 and the anchors 9 and 27 excludes $`18\cdot5^j`$, costing $`1/72`$, a contradiction. Thus 36 occurs. The same tests with 18 and 36 exclude $`18\cdot5^j`$ whether or not 48 occurs, because all $`18\cdot5^j`$ parts are confined to $`U`$ already after 24. Now $`F-1/36-1/72<1/48`$ forces 48. Its residual geometry excludes $`48\cdot5^j`$ as above, leaving excess
```math
F-\frac1{36}-\frac1{72}-\frac1{192}
=0.0111037537\ldots<1/72.
```
In particular 54 and 72 occur.

The [exact checker](check_pure_three_32_27.js) reuses the [recursive local packing proof](a5-quotient-at-most-four-factors-of-two.md). The outer quotient order imposes $`v_2(t)\le4`$, $`v_3(t)\le2`$ on the projected index in a $`T`$-fiber; the global pool for $`d/3=2^u3^v5^w`$ obeys $`u\le5+2(v+w)`$ and $`v\le u+w+2`$. It anchors 3,6,9,12,24,48. In the branch with 27 present it requires rows 18,27,36,54,72; in the branch with 27 absent it charges # Exclude the pure-three branch through quotient 3-part 27 at 2-part 32

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal reduction for a normal $`A_5^k`$ kernel and quotient order $`32\cdot3^a5^b`$, the pure-three branch is impossible when $`a\le3`$, for all $`b,k`$. The pure-two branch at 32 is not covered.

The [first-action proof](a5-fifth-factor-of-two-first-actions.md) already handles $`a\le2`$. Take $`a=3`$. Work with $`G/L=S_3`$, $`T=L/N`$ of 2-part 16 and 3-part 9. In the residual square the index-9 part projects to an edge $`U`$, with universal $`T`$-index-3 slices. Indices 3, 6, 9, 12 and 24 occur. The $`c5^j`$ families, $`c=3,6,12,24`$, $`j\ge1`$, are all absent. For $`c=24`$ use the [one- or two-fiber mass test](a5-fourth-factor-of-two-edge-six.md) after 24, with the larger $`D_{4-r}`$ in the one-fiber normalized pool (still $`W_5<3/4`$). The residual region outside $`U`$ is one quarter or two eighths, with successive full index-2 cuts. The 3-exponent tail costs $`1/42`$; the excess is
```math
F=\frac16-\frac{5/4-725/836}{32}-\frac1{24}-\frac1{48}
  -\frac1{96}-\frac1{42}=0.0579787537\ldots .
```

## Force 18 and 27

If 18 is absent, $`F-1/18<1/36`$ forces 27 and 36. Index 36 meets $`U`$: it cannot be a singleton in the quarter (slice index 6), or touch either eighth (slice index 6 or 12). Neither 27 nor any $`9\cdot5^j`$ can leave $`U`$, since they are odd. By the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) at a point met by 36, the two full slices from 9 and 27 and the universal $`T`$-slice from 36 exclude $`9\cdot5^j`$. The mass $`1/36`$ of that family exceeds the remaining excess. Thus 18 occurs and is wholly on $`U`$ because its slice index (3 or 6) cannot enter a quarter or eighth.

Suppose 27 is absent. Then $`F-1/27<1/45`$ forces 36 and 45. If 48 occurs, it leaves one eighth or two sixteenths outside $`U`$, depending on whether it is a singleton or edge. The one- and two-fiber tests exclude $`48\cdot5^j`$ at cost $`1/192`$. This forces 54, but does not force 72 or 108. The exact checker below treats this branch separately with mandatory rows 18, 36, 45 and 54, and with 27 omitted.

If 48 is absent as well as 27, $`F-1/27-1/48=0.0001083833\ldots<1/108`$ forces 54, 72, 96 and 108. Index 96 must project to a singleton outside $`U`$: it is not divisible by 9, and an edge would have relative pure index 32, exceeding the 2-part of $`T`$. If there is one quarter, 96 occupies a subcoset of index 4 inside that quarter; a singleton 72 in the quarter would have normalized index 3, incompatible. If there are two eighths, a singleton 72 is already impossible there since its relative index is 12. Thus 72 meets $`U`$ in either case. The part of index 108 must likewise meet $`U`$ (a singleton outside would have relative index 18, and an edge entirely outside would need both eighths with relative index 36). It can touch the quarter in one endpoint, so retain only the lower bound $`3/108`$ for its mass inside $`U`$.

The [45-domain argument](a5-fourth-factor-of-two-pure-three-force-24.md) otherwise still works: 18, 54 stay wholly in $`U`$; 36 and 72 must touch $`U`$; all four have universal slices there, because the nonuniversal option for 54 would occupy the entire available projected domain of both endpoints and meet 18. Index 36 also stays wholly in $`U`$: in two eighths its edge slice index 12 is impossible; in the one quarter the same proposed edge slice would have normalized index 3, so it would meet 96 as in the index-72 singleton case. The projected 5-free mass is at least
```math
6/18+6/36+6/54+3/72+3/108=49/72>2/3.
```
This is impossible. Thus 27 is forced, and its odd anchor with 9 and 18 excludes $`9\cdot5^j`$.

## Force 36, 48 and finish

If 36 is absent, $`F-1/36-1/36`$ forces 48 and 72. The first debit is the missing $`9\cdot5^j`$ family, the second the missing part of index 36. Index 72 then meets $`U`$, with universal slice index 12 or 24 there. The [two- and three-coset obstruction](a5-fourth-factor-of-two-singleton-six.md) with 18 and 72 and the anchors 9 and 27 excludes $`18\cdot5^j`$, costing $`1/72`$, a contradiction. Thus 36 occurs. The same tests with 18 and 36 exclude $`18\cdot5^j`$ whether or not 48 occurs, because all $`18\cdot5^j`$ parts are confined to $`U`$ already after 24. Now $`F-1/36-1/72<1/48`$ forces 48. Its residual geometry excludes $`48\cdot5^j`$ as above, leaving excess
```math
F-\frac1{36}-\frac1{72}-\frac1{192}
=0.0111037537\ldots<1/72.
```
In particular 54 and 72 occur.

The [exact checker](check_pure_three_32_27.js) reuses the [recursive local packing proof](a5-quotient-at-most-four-factors-of-two.md). The outer quotient order imposes $`v_2(t)\le4`$, $`v_3(t)\le2`$ on the projected index in a $`T`$-fiber; the global pool for $`d/3=2^u3^v5^w`$ obeys $`u\le5+2(v+w)`$ and $`v\le u+w+2`$. 1/27`$, leaves the # Exclude the pure-three branch through quotient 3-part 27 at 2-part 32

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal reduction for a normal $`A_5^k`$ kernel and quotient order $`32\cdot3^a5^b`$, the pure-three branch is impossible when $`a\le3`$, for all $`b,k`$. The pure-two branch at 32 is not covered.

The [first-action proof](a5-fifth-factor-of-two-first-actions.md) already handles $`a\le2`$. Take $`a=3`$. Work with $`G/L=S_3`$, $`T=L/N`$ of 2-part 16 and 3-part 9. In the residual square the index-9 part projects to an edge $`U`$, with universal $`T`$-index-3 slices. Indices 3, 6, 9, 12 and 24 occur. The $`c5^j`$ families, $`c=3,6,12,24`$, $`j\ge1`$, are all absent. For $`c=24`$ use the [one- or two-fiber mass test](a5-fourth-factor-of-two-edge-six.md) after 24, with the larger $`D_{4-r}`$ in the one-fiber normalized pool (still $`W_5<3/4`$). The residual region outside $`U`$ is one quarter or two eighths, with successive full index-2 cuts. The 3-exponent tail costs $`1/42`$; the excess is
```math
F=\frac16-\frac{5/4-725/836}{32}-\frac1{24}-\frac1{48}
  -\frac1{96}-\frac1{42}=0.0579787537\ldots .
```

## Force 18 and 27

If 18 is absent, $`F-1/18<1/36`$ forces 27 and 36. Index 36 meets $`U`$: it cannot be a singleton in the quarter (slice index 6), or touch either eighth (slice index 6 or 12). Neither 27 nor any $`9\cdot5^j`$ can leave $`U`$, since they are odd. By the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) at a point met by 36, the two full slices from 9 and 27 and the universal $`T`$-slice from 36 exclude $`9\cdot5^j`$. The mass $`1/36`$ of that family exceeds the remaining excess. Thus 18 occurs and is wholly on $`U`$ because its slice index (3 or 6) cannot enter a quarter or eighth.

Suppose 27 is absent. Then $`F-1/27<1/45`$ forces 36 and 45. If 48 occurs, it leaves one eighth or two sixteenths outside $`U`$, depending on whether it is a singleton or edge. The one- and two-fiber tests exclude $`48\cdot5^j`$ at cost $`1/192`$. This forces 54, but does not force 72 or 108. The exact checker below treats this branch separately with mandatory rows 18, 36, 45 and 54, and with 27 omitted.

If 48 is absent as well as 27, $`F-1/27-1/48=0.0001083833\ldots<1/108`$ forces 54, 72, 96 and 108. Index 96 must project to a singleton outside $`U`$: it is not divisible by 9, and an edge would have relative pure index 32, exceeding the 2-part of $`T`$. If there is one quarter, 96 occupies a subcoset of index 4 inside that quarter; a singleton 72 in the quarter would have normalized index 3, incompatible. If there are two eighths, a singleton 72 is already impossible there since its relative index is 12. Thus 72 meets $`U`$ in either case. The part of index 108 must likewise meet $`U`$ (a singleton outside would have relative index 18, and an edge entirely outside would need both eighths with relative index 36). It can touch the quarter in one endpoint, so retain only the lower bound $`3/108`$ for its mass inside $`U`$.

The [45-domain argument](a5-fourth-factor-of-two-pure-three-force-24.md) otherwise still works: 18, 54 stay wholly in $`U`$; 36 and 72 must touch $`U`$; all four have universal slices there, because the nonuniversal option for 54 would occupy the entire available projected domain of both endpoints and meet 18. Index 36 also stays wholly in $`U`$: in two eighths its edge slice index 12 is impossible; in the one quarter the same proposed edge slice would have normalized index 3, so it would meet 96 as in the index-72 singleton case. The projected 5-free mass is at least
```math
6/18+6/36+6/54+3/72+3/108=49/72>2/3.
```
This is impossible. Thus 27 is forced, and its odd anchor with 9 and 18 excludes $`9\cdot5^j`$.

## Force 36, 48 and finish

If 36 is absent, $`F-1/36-1/36`$ forces 48 and 72. The first debit is the missing $`9\cdot5^j`$ family, the second the missing part of index 36. Index 72 then meets $`U`$, with universal slice index 12 or 24 there. The [two- and three-coset obstruction](a5-fourth-factor-of-two-singleton-six.md) with 18 and 72 and the anchors 9 and 27 excludes $`18\cdot5^j`$, costing $`1/72`$, a contradiction. Thus 36 occurs. The same tests with 18 and 36 exclude $`18\cdot5^j`$ whether or not 48 occurs, because all $`18\cdot5^j`$ parts are confined to $`U`$ already after 24. Now $`F-1/36-1/72<1/48`$ forces 48. Its residual geometry excludes $`48\cdot5^j`$ as above, leaving excess
```math
F-\frac1{36}-\frac1{72}-\frac1{192}
=0.0111037537\ldots<1/72.
```
In particular 54 and 72 occur.

The [exact checker](check_pure_three_32_27.js) reuses the [recursive local packing proof](a5-quotient-at-most-four-factors-of-two.md). The outer quotient order imposes $`v_2(t)\le4`$, $`v_3(t)\le2`$ on the projected index in a $`T`$-fiber; the global pool for $`d/3=2^u3^v5^w`$ obeys $`u\le5+2(v+w)`$ and $`v\le u+w+2`$. 9\cdot5^j`$ and # Exclude the pure-three branch through quotient 3-part 27 at 2-part 32

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal reduction for a normal $`A_5^k`$ kernel and quotient order $`32\cdot3^a5^b`$, the pure-three branch is impossible when $`a\le3`$, for all $`b,k`$. The pure-two branch at 32 is not covered.

The [first-action proof](a5-fifth-factor-of-two-first-actions.md) already handles $`a\le2`$. Take $`a=3`$. Work with $`G/L=S_3`$, $`T=L/N`$ of 2-part 16 and 3-part 9. In the residual square the index-9 part projects to an edge $`U`$, with universal $`T`$-index-3 slices. Indices 3, 6, 9, 12 and 24 occur. The $`c5^j`$ families, $`c=3,6,12,24`$, $`j\ge1`$, are all absent. For $`c=24`$ use the [one- or two-fiber mass test](a5-fourth-factor-of-two-edge-six.md) after 24, with the larger $`D_{4-r}`$ in the one-fiber normalized pool (still $`W_5<3/4`$). The residual region outside $`U`$ is one quarter or two eighths, with successive full index-2 cuts. The 3-exponent tail costs $`1/42`$; the excess is
```math
F=\frac16-\frac{5/4-725/836}{32}-\frac1{24}-\frac1{48}
  -\frac1{96}-\frac1{42}=0.0579787537\ldots .
```

## Force 18 and 27

If 18 is absent, $`F-1/18<1/36`$ forces 27 and 36. Index 36 meets $`U`$: it cannot be a singleton in the quarter (slice index 6), or touch either eighth (slice index 6 or 12). Neither 27 nor any $`9\cdot5^j`$ can leave $`U`$, since they are odd. By the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) at a point met by 36, the two full slices from 9 and 27 and the universal $`T`$-slice from 36 exclude $`9\cdot5^j`$. The mass $`1/36`$ of that family exceeds the remaining excess. Thus 18 occurs and is wholly on $`U`$ because its slice index (3 or 6) cannot enter a quarter or eighth.

Suppose 27 is absent. Then $`F-1/27<1/45`$ forces 36 and 45. If 48 occurs, it leaves one eighth or two sixteenths outside $`U`$, depending on whether it is a singleton or edge. The one- and two-fiber tests exclude $`48\cdot5^j`$ at cost $`1/192`$. This forces 54, but does not force 72 or 108. The exact checker below treats this branch separately with mandatory rows 18, 36, 45 and 54, and with 27 omitted.

If 48 is absent as well as 27, $`F-1/27-1/48=0.0001083833\ldots<1/108`$ forces 54, 72, 96 and 108. Index 96 must project to a singleton outside $`U`$: it is not divisible by 9, and an edge would have relative pure index 32, exceeding the 2-part of $`T`$. If there is one quarter, 96 occupies a subcoset of index 4 inside that quarter; a singleton 72 in the quarter would have normalized index 3, incompatible. If there are two eighths, a singleton 72 is already impossible there since its relative index is 12. Thus 72 meets $`U`$ in either case. The part of index 108 must likewise meet $`U`$ (a singleton outside would have relative index 18, and an edge entirely outside would need both eighths with relative index 36). It can touch the quarter in one endpoint, so retain only the lower bound $`3/108`$ for its mass inside $`U`$.

The [45-domain argument](a5-fourth-factor-of-two-pure-three-force-24.md) otherwise still works: 18, 54 stay wholly in $`U`$; 36 and 72 must touch $`U`$; all four have universal slices there, because the nonuniversal option for 54 would occupy the entire available projected domain of both endpoints and meet 18. Index 36 also stays wholly in $`U`$: in two eighths its edge slice index 12 is impossible; in the one quarter the same proposed edge slice would have normalized index 3, so it would meet 96 as in the index-72 singleton case. The projected 5-free mass is at least
```math
6/18+6/36+6/54+3/72+3/108=49/72>2/3.
```
This is impossible. Thus 27 is forced, and its odd anchor with 9 and 18 excludes $`9\cdot5^j`$.

## Force 36, 48 and finish

If 36 is absent, $`F-1/36-1/36`$ forces 48 and 72. The first debit is the missing $`9\cdot5^j`$ family, the second the missing part of index 36. Index 72 then meets $`U`$, with universal slice index 12 or 24 there. The [two- and three-coset obstruction](a5-fourth-factor-of-two-singleton-six.md) with 18 and 72 and the anchors 9 and 27 excludes $`18\cdot5^j`$, costing $`1/72`$, a contradiction. Thus 36 occurs. The same tests with 18 and 36 exclude $`18\cdot5^j`$ whether or not 48 occurs, because all $`18\cdot5^j`$ parts are confined to $`U`$ already after 24. Now $`F-1/36-1/72<1/48`$ forces 48. Its residual geometry excludes $`48\cdot5^j`$ as above, leaving excess
```math
F-\frac1{36}-\frac1{72}-\frac1{192}
=0.0111037537\ldots<1/72.
```
In particular 54 and 72 occur.

The [exact checker](check_pure_three_32_27.js) reuses the [recursive local packing proof](a5-quotient-at-most-four-factors-of-two.md). The outer quotient order imposes $`v_2(t)\le4`$, $`v_3(t)\le2`$ on the projected index in a $`T`$-fiber; the global pool for $`d/3=2^u3^v5^w`$ obeys $`u\le5+2(v+w)`$ and $`v\le u+w+2`$. 18\cdot5^j`$ families in the pool, and requires 18,36,45,54. In the one-eighth geometry only the two $`U`$ endpoints and one adjacent outside point remain; in the two-sixteenth geometry the whole square remains. Outside $`U`$ divide the appropriate full slice index (8 or 16) from $`t`$. Use the normal and nonnormal index-3 action alternatives at both $`U`$ points, followed by the same two-level coprimality, density and universal-index-2/3 recursions. All arithmetic is exact. The finite rows run through 450; the starting excess gives full credit to all allowed rows beyond that cutoff.

| Index 27 | Geometry | Normal | Nonnormal |
|---|---|---:|---:|
| Absent | One eighth | 18 nodes | 31 nodes |
| Absent | Two sixteenths | 18 nodes | 31 nodes |
| Present | One eighth | 86 nodes | 445 nodes |
| Present | Two sixteenths | 140 nodes | 698 nodes |

All branches close. The full conjecture, the pure-two branch at 2-part 32, and the pure-three branch there at $`a\ge4`$ are not resolved. No reservation or PR.
