from pathlib import Path
p=Path('small.md')
s=p.read_text()
s=s.replace(' For r equal to four one may use just the charges for the displayed shorter list, as explained below.', '')
s=s.replace(' For four, the additional term in the short list uses $`p=2`$, $`k_2=1`$ and $`k_j=0`$ for the later positions. For five enumerate all choices, forming the maxima by exact comparisons.', ' Enumerate all choices in both uniformities, forming the maxima by exact comparisons.')
s+=r'''
## Simplifying the formula in uniformity four

Products $`D_{1r}\ge n`$ are covered by the prefix term at the last active index. Otherwise every product is below n. For any r a choice with $`k_r>0`$ is bounded by
```math
 n^{s_r}D_{s_r,r}^{r-s_r}
 \le n^i D_{i,r}^{r-i},
```
where i is the first active index at or after $`s_r`$. This follows by using just the constraint at r. Similarly $`k_p=0`$ gives at most the prefix term for the last active index before p. If $`k_r=0`$ and $`p\ge r-1`$ the term is at most $`n^{r-p} D_{1r}^p`$, bounded by the suffix term for the first active index.

In four this leaves $`p=2`$, $`k_2=1`$, $`k_4=0`$, which requires $`a>1`$. For $`k_3=0`$ we obtain $`n^2a^2b`$, already covered if $`b=1`$. For $`k_3=1`$ we have $`b>1`$ and obtain $`n^2abc\min\{a,b\}`$. When $`c=1`$ this is at most $`n^2 a^2 b`$, and otherwise it is bounded by the geometric mean of $`n^3 c`$ and $`n(abc)^3`$. This proves the short list since all its entries occur in (1).
'''
s=s.replace('other positions.', 'other positions.')
p.write_text(s)
