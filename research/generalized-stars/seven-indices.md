# Two further index constructions in uniformity seven

For the last two terms of [the seven-uniform formula](seven.md), assume $`\prod_{i=1}^6 d_i\lt n`$. Use the [conditional support reduction](reduction.md).
Each special coordinate displays the indicated indices and a private
symbol. All choices are independent except for the sharing indicated.
Each free coordinate has $`n`$ choices. Additional splits are allowed.

## Four special coordinates

Suppose $`d_1,d_2,d_3,d_5\gt 1`$. Put
```math
 M=d_2d_3,\qquad U=d_1 M,\qquad W=U d_4d_5,\qquad
 V=\min(U,d_3d_4d_5).
```
The term is $`n^3 W M^2 V`$. If $`WV\gt nM`$, then $`n^2 M^2 V\lt W^2 V^3\le W^5`$.
The suffix term $`n(Wd_6)^6`$ of [formula (1)](small.md) suffices.

Otherwise use three coordinates of type $`X`$ and one of type $`Z`$, all
sharing an index with $`W/M`$ values. Give each $`X`$ a private symbol with
$`M`$ choices and $`Z`$ one with $`V`$ choices. The alphabets have sizes $`W`$
and $`WV/M`$, both at most $`n`$. With three free coordinates there are
exactly $`n^3 W M^2 V`$ tuples.

* If the first coordinate is special, another special occurs at position
  four or later. Test it from split one with bound $`U`$.
* If the first is free and any $`X`$ occurs at position six or later,
  test that $`X`$ from split one using its whole alphabet of size $`W`$.
* Otherwise all three $`X`$ occur in positions two through five. If
  position two is special, test an $`X`$ at position four or later
  from split two with bound $`M`$. If position two is free, positions
  three through five are all $`X`$. Test $`Z`$ from split three with
  bound $`V\le d_3d_4d_5`$.

## Five special coordinates

Suppose $`d_2,d_3,d_4,d_5\gt 1`$. Now put $`M=d_3d_4`$ and
```math
 A=d_2 M\min(d_1,d_5),\qquad B=M d_5.
```
The term is $`n^3 A B M^2`$. If $`A\lt B`$, the suffix term
$`n^3(Bd_6)^4`$ suffices.

Otherwise use three coordinates of type $`X`$ and two of type $`Y`$, all
sharing an index with $`\lfloor n/A\rfloor`$ values. The three $`X`$ also
share a second index with $`B/M`$ values. Give each $`X`$ a private symbol
with $`M`$ choices and each $`Y`$ one with $`A`$ choices. The alphabets fit
since $`B\le A`$. Including two free coordinates gives
```math
 n^2\lfloor n/A\rfloor(B/M)M^3 A^2 \ge \tfrac12 n^3 A B M^2.
```

* If position one is special, some special coordinate occurs at
  position five or later. Its support given the first coordinate is
  at most $`A\le d_1d_2 M`$. Test it from split one if $`d_1\gt 1`$.
  When $`d_1=1`$ use split two, since then $`A=d_2 M`$.
* If position one is free and position two is special, some special
  coordinate occurs at position six or later. Test it from split two
  since the first index is known and $`A\le d_2 M d_5`$.
* Otherwise position three is special. If it is an $`X`$, another $`X`$
  occurs at position five or later. Both indices are known, so the
  support is at most $`M`$. If it is a $`Y`$, some $`X`$ occurs at position
  six or later and the support is at most $`B`$. Test from split three
  in either case.

## Strict gains

Take $`n=x^h`$ and $`d_i=x^{e_i}`$ for any integer $`x\ge2`$. The columns
give exponents of $`x`$. The comparison uses the maximum of the polynomial,
common-index and grouped-sum terms for rank seven.

| Special coordinates | $`h`$ | $`(e_1,e_2,e_3,e_4,e_5,e_6)`$ | Comparison maximum | New term |
| --- | ---: | --- | ---: | ---: |
| Four | 31 | $`(1,2,18,0,3,0)`$ | 177 | 178 |
| Five | 52 | $`(0,4,13,18,1,0)`$ | 284 | 285 |
| Five | 53 | $`(1,3,28,8,1,0)`$ | 307 | 308 |

In the third example the four-special term is also below $`x^{308}`$.
Using $`A=d_2M`$ in place of the displayed minimum would yield only
$`x^{307}`$.

Each construction can also be strictly necessary with **all six degrees growing**.
The next table compares both terms against the same earlier formulas.

| $`h`$ | $`(e_1,e_2,e_3,e_4,e_5,e_6)`$ | Comparison maximum | Four special | Five special |
| ---: | --- | ---: | ---: | ---: |
| 198 | $`(6,10,133,1,14,1)`$ | 1191 | **1192** | 1160 |
| 245 | $`(7,7,148,34,1,1)`$ | 1471 | 1404 | **1472** |

Every term evaluates to a power of $`x`$, so comparison at base two suffices
for all these examples. Run `python3 seven_indices.py` in this directory.
The [checker](seven_indices.py) evaluates all five examples and two fallback
cases. It also checks conditional supports directly from the shared and
private symbols for all $`7!`$ orders in sixteen instances, including every
choice of additional split levels for each construction.
